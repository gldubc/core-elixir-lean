import CoreElixir.Syntax
/-!
# Guard analysis (Section 3 and Appendix "Guard Analysis"): definitions

An environment of the analysis is the list of the types of the capture variables of the current
pattern, from left to right. The environment Γ of the case expression is not needed: guards only
use capture variables, and the analysis does not depend on Γ (Lemma "Analysis and
environments").
-/
namespace CoreElixir

/-- Equivalence of types, t ≃ s. -/
def Equiv (O : Type) (t s : Ty) : Prop := Sub O t s ∧ Sub O s t

/-- ⋁_{k∈K} k, for a set K of indices -/
def indices {n : Nat} (K : List (Fin n)) : Ty := .bigOr (K.map fun k => .cst (.int (k.val : Int)))

/-- ⋁ᵢ tᵢ -/
def unionAll {n : Nat} (ts : Fin n → Ty) : Ty := .bigOr ((List.finRange n).map ts)

/-! ### Projections of tuple types -/

/-- Products whose union is the complement of the union of the products `l`. -/
def compl {n : Nat} : List (Fin n → Ty) → List (Fin n → Ty)
  | [] => [fun _ => .top]
  | r :: l => (compl l).flatMap fun s =>
      (List.finRange n).map fun i => upd s i (.and (s i) (.neg (r i)))

/-- A finite union of products equivalent to t ∧ {𝟙,…,𝟙} (`n` components, n > 0). -/
def prods (n : Nat) : Ty → List (Fin n → Ty)
  | .tup (n := m) ts => if h : n = m then [fun i => ts (i.cast h)] else []
  | .otup (n := m) ts => if m ≤ n then
      [fun i => if h : i.val < m then ts ⟨i.val, h⟩ else .top] else []
  | .tupTop => [fun _ => .top]
  | .dyn => [fun _ => .dyn]
  | .or t s => prods n t ++ prods n s
  | .neg t => compl (prods n t)
  | _ => []

open Classical in
/-- πᵢ(t) for a static t: ⋁ of the i-th components of the non-empty products. -/
noncomputable def projS (O : Type) {n : Nat} (i : Fin n) (t : Ty) : Ty :=
  .bigOr (((prods n t).filter fun r => decide (∀ j, ∃ d : D O, mem true (r j) d)).map (· i))

/-- πᵢ(t) = πᵢ(t⇓) ∨ (? ∧ πᵢ(t⇑)) -/
noncomputable def projTy (O : Type) {n : Nat} (i : Fin n) (t : Ty) : Ty :=
  .or (projS O i t.down) (.and .dyn (projS O i t.up))

/-! ### Accepted types ⟅p⟆_Γ, environments t/p and updates Γ[x ↦ τ]_p -/

/-- Number of the first variable of the component `i`. -/
def off {n : Nat} (ps : Fin n → Pat) (i : Fin n) : Nat :=
  (((List.finRange n).take i.val).map fun j => (ps j).vars).sum

/-- ⟅p⟆_Θ; a variable that Θ does not map counts as 𝟙. -/
def acc : Pat → List Ty → Ty
  | .cst c, _ => .cst c
  | .var, Θ => Θ[0]?.getD .top
  | .tup ps, Θ => .tup fun i => acc (ps i) (Θ.drop (off ps i))
  | .and p q, Θ => .and (acc p Θ) (acc q (Θ.drop p.vars))

/-- t/p when t ≤ ⟅p⟆_∅ -/
noncomputable def envOf (O : Type) : Pat → Ty → List Ty
  | .cst _, _ => []
  | .var, t => [t]
  | .tup (n := n) ps, t => (List.finRange n).flatMap fun i => envOf O (ps i) (projTy O i t)
  | .and p q, t => envOf O p t ++ envOf O q t

/-- t/p, which stands for (t ∧ ⟅p⟆_∅)/p -/
noncomputable def tyEnv (O : Type) (t : Ty) (p : Pat) : List Ty := envOf O p (.and t (acc p []))

/-- Γ[x ↦ t]_p -/
noncomputable def updEnv (O : Type) (p : Pat) (Θ : List Ty) (x : Nat) (t : Ty) : List Ty :=
  tyEnv O (acc p (Θ.set x (.and (Θ[x]?.getD .top) t))) p

/-! ### Typing of atoms

The premises Γ ⊢s a : t of the analysis: the rules without ω, on atoms (`aType_iff` in
`Typing.lean`). -/
inductive AType (O : Type) (Θ : List Ty) : GAtom → Ty → Prop
  | cst : AType O Θ (.cst c) (.cst c)
  | var : Θ[i]? = some t → AType O Θ (.var i) t
  | tup {n : Nat} {as : Fin n → GAtom} {ts : Fin n → Ty} : (∀ i, AType O Θ (as i) (ts i)) →
      AType O Θ (.tup as) (.tup ts)
  | proj {n : Nat} {ts : Fin (n + 1) → Ty} (K : List (Fin (n + 1))) : AType O Θ i (indices K) →
      AType O Θ a (.otup ts) → AType O Θ (.proj i a) (.bigOr (K.map ts))
  | size : AType O Θ a .tupTop → AType O Θ (.size a) .int
  | sub : AType O Θ a t → Sub O t s → AType O Θ a s

/-! ### The strict order on types -/

/-- Bounds: the rank tokens (int 0, atom 1, function 2, tuple 3), atoms, and arities. -/
inductive Bound where
  | tok (r : Nat)
  | atom (s : String)
  | arity (n : Nat)

def Bound.comp : Bound → Nat
  | .tok r => r
  | .atom _ => 1
  | .arity _ => 3

/-- Bounds are compared by component, then in it; a rank token is not comparable in its own. -/
def Bound.lt : Bound → Bound → Prop
  | .atom a, .atom b => a < b
  | .arity m, .arity n => m < n
  | b, b' => b.comp < b'.comp

section
variable (O : Type) (t : Ty)
def HasAtom (s : String) : Prop := mem (O := O) true t (.cst (.atom s))
def HasTup (n : Nat) : Prop := ∃ ds : Fin n → D O, mem true t (.tup ds)
def FinAtoms : Prop := ∃ l : List String, ∀ s, HasAtom O t s → s ∈ l
def BddTup : Prop := ∃ N, ∀ n, HasTup O t n → n ≤ N

/-- The defined bounds of the components: C_max(t) for `mx = true`, C_min(t) otherwise. -/
inductive Cand (mx : Bool) : Bound → Prop
  | int : mem (O := O) true t (.cst (.int n)) → Cand mx (.tok 0)
  | atom : FinAtoms O t → HasAtom O t s →
      (∀ s', HasAtom O t s' → if mx then ¬ s < s' else ¬ s' < s) → Cand mx (.atom s)
  | atomTok : ¬ FinAtoms O t → Cand mx (.tok 1)
  | fn {R} : mem (O := O) true t (.fn n R) → Cand mx (.tok 2)
  | tup : BddTup O t → HasTup O t n →
      (∀ n', HasTup O t n' → if mx then n' ≤ n else n ≤ n') → Cand mx (.arity n)
  | tupTok : ¬ BddTup O t → Cand mx (.tok 3)

/-- Component of a point. -/
def comp : D O → Nat
  | .cst (.int _) => 0
  | .cst (.atom _) => 1
  | .fn _ _ => 2
  | .tup _ => 3

/-- max(t) = b: `b` is the bound of the greatest component that `t` meets. -/
def MaxB (b : Bound) : Prop := Cand O t true b ∧ ∀ d : D O, mem true t d → comp O d ≤ b.comp
/-- min(t) = b -/
def MinB (b : Bound) : Prop := Cand O t false b ∧ ∀ d : D O, mem true t d → b.comp ≤ comp O d
end

/-- t <type s, i.e. max(t) < min(s). It does not hold if t or s is empty. -/
def TyLt (O : Type) (t s : Ty) : Prop := ∃ b b', MaxB O t b ∧ MinB O s b' ∧ b.lt b'

/-! ### Results -/

/-- `ok Φ b S` is {(Φ, b); S}, where `S` lists the success environments; it is the failure
result {(Φ, b); false} if `S` is empty. The families (Δᵢ, Cᵢ) in the rules are not empty. -/
inductive GRes where
  | omega
  | ok (Φ : List Ty) (b : Bool) (S : List (List Ty × Bool))

/-- The failure results 𝓕. -/
def GRes.Fails : GRes → Prop
  | .omega => True
  | .ok _ _ S => S = []
/-- succ(R) -/
def GRes.succ : GRes → List (List Ty × Bool)
  | .omega => []
  | .ok _ _ S => S
/-- b·R -/
def GRes.flag (b : Bool) : GRes → GRes
  | .omega => .omega
  | .ok Φ b' S => .ok Φ (b && b') (S.map fun x => (x.1, b && x.2))

/-- Φ ≃ Γ -/
def EnvEq (O : Type) (Φ Γ : List Ty) : Prop :=
  Φ.length = Γ.length ∧ ∀ (i : Nat) (t s : Ty), Φ[i]? = some t → Γ[i]? = some s → Equiv O t s

open Classical in
/-- safe_Γ(R) -/
noncomputable def GRes.safe (O : Type) (Γ : List Ty) : GRes → Bool
  | .omega => false
  | .ok Φ b _ => b && decide (EnvEq O Φ Γ)

/-! ### Tests used by the rules -/

/-- 𝟙 as a test -/
def topT : Test := .or .int (.neg .int)
/-- tupleⁱ -/
def tupN (i : Nat) : Test := .tup (n := i) fun _ => topT
/-- tuple^{>i} -/
def tupGt (i : Nat) : Test := .otup (n := i + 1) fun _ => topT
/-- {𝟙, …, 𝟙, τ, ..}, with `i` components 𝟙 -/
def tupAt (i : Nat) (τ : Test) : Test := .otup (n := i + 1) fun j => if j.val = i then τ else topT

/-- The tests that are constants c, tuples of constants included. -/
inductive IsConst : Test → Prop
  | cst : IsConst (.cst c)
  | tup {n : Nat} {τs : Fin n → Test} : (∀ i, IsConst (τs i)) → IsConst (.tup τs)

/-! ### The rules -/

/-- Guard analysis, Γ ; p ⊢ g ↦ R. The rules are in the order of Table "Guard Analysis Rules
Numbering". -/
inductive GA (O : Type) (p : Pat) : List Ty → Guard → GRes → Prop
  -- main rules (1-11)
  | true_ : AType O Γ a τ.ty → GA O p Γ (.isOf a τ) (.ok Γ true [(Γ, true)])
  | false_ : AType O Γ a s → Equiv O (.and s τ.ty) .bot → GA O p Γ (.isOf a τ) (.ok Γ true [])
  | var : Γ[x]? = some t → ¬ Sub O t τ.ty → ¬ Equiv O (.and t τ.ty) .bot →
      GA O p Γ (.isOf (.var x) τ) (.ok Γ true [(updEnv O p Γ x τ.ty, true)])
  | size (i : Nat) : GA O p Γ (.isOf a .tupTop) (.ok Φ₀ b₀ [(Φ, b)]) →
      GA O p Φ (.isOf a (tupN i)) (.ok Φ₁ b₁ S) →
      GA O p Γ (.isOf (.size a) (.cst (.int i))) (.ok Φ b S)
  | proj (i : Nat) : AType O Γ a' (.cst (.int i)) →
      GA O p Γ (.isOf a (tupGt i)) (.ok Φ₀ b₀ [(Φ, b)]) →
      GA O p Φ (.isOf a (tupAt i τ)) (.ok Φ₁ b₁ S) →
      GA O p Γ (.isOf (.proj a' a) τ) (.ok Φ b S)
  | eq1 : IsConst c → AType O Γ a₁ c.ty → GA O p Γ (.isOf a₂ c) R → GA O p Γ (.cmp .eq a₁ a₂) R
  | eq2 : IsConst c → AType O Γ a₂ c.ty → GA O p Γ (.isOf a₁ c) R → GA O p Γ (.cmp .eq a₁ a₂) R
  | neq1 : IsConst c → AType O Γ a₁ c.ty → GA O p Γ (.isOf a₂ (.neg c)) R →
      GA O p Γ (.cmp .neq a₁ a₂) R
  | neq2 : IsConst c → AType O Γ a₂ c.ty → GA O p Γ (.isOf a₁ (.neg c)) R →
      GA O p Γ (.cmp .neq a₁ a₂) R
  | lt : AType O Γ a₀ t₀ → AType O Γ a₁ t₁ → t₀.Static → t₁.Static → TyLt O t₀ t₁ →
      GA O p Γ (.cmp .lt a₀ a₁) (.ok Γ true [(Γ, true)])
  | ltMaybe : AType O Γ a₀ t₀ → AType O Γ a₁ t₁ → t₀.Static → t₁.Static →
      ¬ TyLt O t₀ t₁ → ¬ TyLt O t₁ t₀ → GA O p Γ (.cmp .lt a₀ a₁) (.ok Γ true [(Γ, false)])
  -- Boolean rules (12-13)
  | and {S : List (List Ty × Bool)} {R : Fin S.length → GRes} : S ≠ [] → GA O p Γ g₁ (.ok Φ b S) →
      (∀ i, GA O p (S.get i).1 g₂ (R i)) →
      GA O p Γ (.and g₁ g₂) (.ok Φ
        (b && (List.finRange S.length).all fun i => (R i).safe O (S.get i).1)
        ((List.finRange S.length).flatMap fun i =>
          (R i).succ.map fun x => (x.1, (S.get i).2 && x.2)))
  | or {S : List (List Ty × Bool)} : S ≠ [] → GA O p Γ g₁ (.ok Φ b S) →
      Γ' = tyEnv O (.diff (acc p Φ) (.bigOr ((S.filter (·.2)).map fun x => (acc p x.1).up))) p →
      GA O p Γ' g₂ R →
      GA O p Γ (.or g₁ g₂)
        (.ok Φ (b && R.safe O Γ') (S ++ R.succ.map fun x => (x.1, x.2 && b)))
  -- approximation rules (14-18)
  | projA : GA O p Γ (.isOf a' .int) (.ok Φ₀ b₀ [(Φ, b)]) →
      GA O p Φ (.isOf a .tupTop) (.ok Φ₁ b₁ [(Δ, c)]) →
      GA O p Γ (.isOf (.proj a' a) τ) (.ok Δ false [(Δ, false)])
  | eqA : o = .eq ∨ o = .neq → GA O p Γ (.isOf a₀ topT) (.ok Φ₀ b₀ [(Φ, b)]) →
      GA O p Φ (.isOf a₁ topT) (.ok Φ₁ b₁ [(Δ, c)]) →
      GA O p Γ (.cmp o a₀ a₁) (.ok Δ (b && c) [(Δ, false)])
  | sizeA : GA O p Γ (.isOf a .tupTop) (.ok Φ₀ b₀ [(Δ, c)]) → ¬ Sub O (.and τ.ty .int) .bot →
      GA O p Γ (.isOf (.size a) τ) (.ok Δ c [(Δ, false)])
  | ltA : GA O p Γ (.isOf a₀ topT) (.ok Φ₀ b₀ [(Φ, b)]) →
      GA O p Φ (.isOf a₁ topT) (.ok Φ₁ b₁ [(Δ, c)]) →
      GA O p Γ (.cmp .lt a₀ a₁) (.ok Δ (b && c) [(Δ, false)])
  | approx : GA O p Γ g (.ok Γ false [(Γ, false)])
  -- false and failure rules (19-28)
  | sizeOm : GA O p Γ (.isOf a .tupTop) F → F.Fails → GA O p Γ (.isOf (.size a) τ) .omega
  | eqOmL : o = .eq ∨ o = .neq → GA O p Γ (.isOf a₀ topT) F → F.Fails →
      GA O p Γ (.cmp o a₀ a₁) .omega
  | eqOmR : o = .eq ∨ o = .neq → GA O p Γ (.isOf a₁ topT) F → F.Fails →
      GA O p Γ (.cmp o a₀ a₁) .omega
  | projOmT : GA O p Γ (.isOf a .tupTop) F → F.Fails → GA O p Γ (.isOf (.proj a' a) τ) .omega
  | projOmI : GA O p Γ (.isOf a' .int) F → F.Fails → GA O p Γ (.isOf (.proj a' a) τ) .omega
  | boundOm (i : Nat) : AType O Γ a' (.cst (.int i)) → GA O p Γ (.isOf a (tupGt i)) F →
      F.Fails → GA O p Γ (.isOf (.proj a' a) τ) .omega
  | ltOmL : GA O p Γ (.isOf a₀ topT) F → F.Fails → GA O p Γ (.cmp .lt a₀ a₁) .omega
  | ltOmR : GA O p Γ (.isOf a₁ topT) F → F.Fails → GA O p Γ (.cmp .lt a₀ a₁) .omega
  | orF : GA O p Γ g₁ (.ok Φ b []) → GA O p Φ g₂ R → GA O p Γ (.or g₁ g₂) (R.flag b)
  | orOm : GA O p Γ g₁ .omega → GA O p Γ (.or g₁ g₂) .omega
  | andF : GA O p Γ g₁ F → F.Fails → GA O p Γ (.and g₁ g₂) F
  | ltFalse : AType O Γ a₀ t₀ → AType O Γ a₁ t₁ → t₀.Static → t₁.Static → TyLt O t₁ t₀ →
      GA O p Γ (.cmp .lt a₀ a₁) (.ok Γ true [])

/-- Γ ; t ⊢ pg ⇝ 𝓐, rules [accept] and [fail]. -/
inductive Accepted (O : Type) (t : Ty) (p : Pat) (g : Guard) : List (Ty × Bool) → Prop
  | accept : S ≠ [] → GA O p (tyEnv O t p) g (.ok Φ b S) →
      Accepted O t p g (S.map fun x => (.and t.up (acc p x.1), x.2))
  | fail : GA O p (tyEnv O t p) g F → F.Fails → Accepted O t p g [(.bot, true)]

/-- ⋁_{(s,true)∈𝓐} s, the surely accepted type -/
def sureTy (A : List (Ty × Bool)) : Ty := .bigOr ((A.filter (·.2)).map (·.1))
/-- ⋁_{(s,b)∈𝓐} s, the possibly accepted type -/
def possTy (A : List (Ty × Bool)) : Ty := .bigOr (A.map (·.1))

/-- The type t_k under which rule [seq] analyzes the pair number `k`. -/
def resid {n : Nat} (t : Ty) (A : Fin n → List (Ty × Bool)) : Nat → Ty
  | 0 => t
  | k + 1 => if h : k < n then .diff (resid t A k) (sureTy (A ⟨k, h⟩)) else resid t A k

/-- Γ ; t ⊢ (pᵢgᵢ)ᵢ ⇝ (𝓐ᵢ)ᵢ, rule [seq]. -/
def SeqAcc (O : Type) {n : Nat} (t : Ty) (p : Fin n → Pat) (g : Fin n → Guard)
    (A : Fin n → List (Ty × Bool)) : Prop := ∀ i, Accepted O (resid t A i.val) (p i) (g i) (A i)

end CoreElixir
