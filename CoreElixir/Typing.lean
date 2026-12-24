import CoreElixir.GuardAnalysis
/-!
# The three type systems (Figures 3, 4 and 5)

* `Weak O A Γ e t`: the weak system plus axioms `A` on closed abstractions.
  `WeakJ` (no axiom) is the paper's `Γ ⊢w e ▷ t`.
* `Typing O dyn om Γ e t`: one inductive for the static and gradual systems. The rules
  marked ? or ⋆ need `dyn = true`; the rules marked ω need `om = true`.
-/
namespace CoreElixir

/-- First-match region (t ∧ τᵢ) ∖ ⋁_{j<i} τⱼ. -/
def region {n : Nat} (t : Ty) (τ : Fin n → Test) (i : Fin n) : Ty :=
  .diff (.and t (τ i).ty) (.bigOr (((List.finRange n).filter (· < i)).map fun j => (τ j).ty))
/-- ⋁ᵢ τᵢ -/
def tests {n : Nat} (τ : Fin n → Test) : Ty := .bigOr ((List.finRange n).map fun i => (τ i).ty)

/-- ⋀ᵢ (tᵢ⇑ → sᵢ) -/
def arrsUp {n : Nat} (I : List (Arrow n)) : Ty := .arrs (I.map fun x => (fun i => (x.1 i).up, x.2))

inductive Weak (O : Type) (A : Tm → Ty → Prop) : List Ty → Tm → Ty → Prop
  | cst : Weak O A Γ (.cst c) (.and (.cst c) .dyn)
  /-- Rule (cst°) for the constant `{}`. -/
  | unit {es : Fin 0 → Tm} {ts : Fin 0 → Ty} : Weak O A Γ (.tup es) (.and (.tup ts) .dyn)
  | var : Γ[i]? = some t → Weak O A Γ (.var i) (.and t .dyn)
  | tup {n : Nat} {es : Fin n → Tm} {ts : Fin n → Ty} :
      (∀ i, Weak O A Γ (es i) (ts i)) → Weak O A Γ (.tup es) (.tup ts)
  | lam {n : Nat} {I : List (Arrow n)} : (∀ x ∈ I, Weak O A (List.ofFn x.1 ++ Γ) e x.2) →
      Weak O A Γ (.lam I e) (arrsUp I)
  | lamDyn {n : Nat} {I : List (Arrow n)} : Weak O A Γ (.lam I e) (.and (.funN n) .dyn)
  /-- Strong arrows are unary. -/
  | lamStar {I : List (Arrow 1)} : Weak O A Γ (.lam I e) (.arr1 t s) → Weak O A (.dyn :: Γ) e (.and s .dyn) →
      Weak O A Γ (.lam I e) (.sarr t s)
  | app {n : Nat} {as : Fin n → Tm} {ts : Fin n → Ty} : Weak O A Γ f (.arr ts s) →
      (∀ i, Weak O A Γ (as i) (ts i)) → (∀ i, (ts i).Static) → Weak O A Γ (.app f as) s
  | appDyn {n : Nat} {as : Fin n → Tm} : Weak O A Γ f .top → (∀ i, Weak O A Γ (as i) .top) →
      Weak O A Γ (.app f as) .dyn
  | appStar {as : Fin 1 → Tm} : Weak O A Γ f (.sarr t s) → (∀ i, Weak O A Γ (as i) .top) →
      Weak O A Γ (.app f as) (.and s .dyn)
  | proj {n : Nat} {ts : Fin (n + 1) → Ty} (K : List (Fin (n + 1))) :
      Weak O A Γ e (.otup ts) → Weak O A Γ i (indices K) →
      Weak O A Γ (.proj i e) (.bigOr (K.map ts))
  | projInt {n : Nat} {ts : Fin (n + 1) → Ty} : Weak O A Γ e (.tup ts) → Weak O A Γ i .top →
      Weak O A Γ (.proj i e) (unionAll ts)
  | projTop : Weak O A Γ e .top → Weak O A Γ i .top → Weak O A Γ (.proj i e) .dyn
  | case {n : Nat} {τ : Fin n → Test} {es : Fin n → Tm} : Weak O A Γ e t →
      (∀ i, ¬ Sub O (region t τ i) .bot → Weak O A Γ (es i) s) →
      Weak O A Γ (.case e τ es) (.and s .dyn)
  | add : Weak O A Γ a .top → Weak O A Γ b .top → Weak O A Γ (.add a b) (.and .int .dyn)
  | size : Weak O A Γ e .top → Weak O A Γ (.size e) (.and .int .dyn)
  /-- Rule (case°) of Section 3; `B i` lists the pairs (t_ij, b_ij). -/
  | gcase {n : Nat} {p : Fin n → Pat} {g : Fin n → Guard} {es : Fin n → Tm}
      {B : Fin n → List (Ty × Bool)} : Weak O A Γ e t → SeqAcc O t p g B →
      (∀ i, ∀ x ∈ B i, ¬ Sub O x.1 .bot → Weak O A (tyEnv O x.1 (p i) ++ Γ) (es i) s) →
      Weak O A Γ (.gcase e p g es) (.and s .dyn)
  | sub : Weak O A Γ e t → Sub O t s → Weak O A Γ e s
  | and : Weak O A Γ e t → Weak O A Γ e s → Weak O A Γ e (.and t s)
  | ax : A e t → Weak O A Γ e t

/-- The weak system of the paper. -/
abbrev WeakJ (O : Type) := Weak O fun _ _ => False

/-- Separated interfaces: no list of arguments is both in the dynamic part of a domain,
(tᵢ¹⇑ × … × tᵢⁿ⇑) ∖ (tᵢ¹⇓ × … × tᵢⁿ⇓), and in the static part of a domain, tⱼ¹⇓ × … × tⱼⁿ⇓. For n = 1
this is (tᵢ⇑ ∖ tᵢ⇓) ∧ tⱼ⇓ ≤ 𝟘 (`separated_unary`). -/
def Separated (O : Type) {n : Nat} (I : List (Arrow n)) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, ¬ ∃ ds : Fin n → D O, ((∀ i, mem true (x.1 i) (ds i)) ∧
    ¬ ∀ i, mem false (x.1 i) (ds i)) ∧ ∀ i, mem false (y.1 i) (ds i)

inductive Typing (O : Type) (dyn om : Bool) : List Ty → Tm → Ty → Prop
  | cst : Typing O dyn om Γ (.cst c) (.cst c)
  | var : Γ[i]? = some t → Typing O dyn om Γ (.var i) t
  | tup {n : Nat} {es : Fin n → Tm} {ts : Fin n → Ty} :
      (∀ i, Typing O dyn om Γ (es i) (ts i)) → Typing O dyn om Γ (.tup es) (.tup ts)
  | lam {n : Nat} {I : List (Arrow n)} : I ≠ [] →
      (∀ x ∈ I, Typing O dyn om (List.ofFn x.1 ++ Γ) e x.2) → Separated O I →
      Typing O dyn om Γ (.lam I e) (.arrs I)
  | app {n : Nat} {as : Fin n → Tm} {ts : Fin n → Ty} : Typing O dyn om Γ f (.arr ts s) →
      (∀ i, Typing O dyn om Γ (as i) (ts i)) → (∀ i, (ts i).Static) →
      Typing O dyn om Γ (.app f as) s
  | case {n : Nat} {τ : Fin n → Test} {es : Fin n → Tm} : Typing O dyn om Γ e t →
      (∀ i, ¬ Sub O (region t τ i) .bot → Typing O dyn om Γ (es i) s) → Sub O t (tests τ) →
      Typing O dyn om Γ (.case e τ es) s
  | proj {n : Nat} {ts : Fin (n + 1) → Ty} (K : List (Fin (n + 1))) :
      Typing O dyn om Γ i (indices K) → Typing O dyn om Γ e (.otup ts) →
      Typing O dyn om Γ (.proj i e) (.bigOr (K.map ts))
  | add : Typing O dyn om Γ a .int → Typing O dyn om Γ b .int → Typing O dyn om Γ (.add a b) .int
  | size : Typing O dyn om Γ e .tupTop → Typing O dyn om Γ (.size e) .int
  /-- Rule (case) of Section 3 -/
  | gcase {n : Nat} {p : Fin n → Pat} {g : Fin n → Guard} {es : Fin n → Tm}
      {B : Fin n → List (Ty × Bool)} : Typing O dyn om Γ e t → SeqAcc O t p g B →
      (∀ i, ∀ x ∈ B i, ¬ Sub O x.1 .bot → Typing O dyn om (tyEnv O x.1 (p i) ++ Γ) (es i) s) →
      Sub O t (unionAll fun i => sureTy (B i)) → Typing O dyn om Γ (.gcase e p g es) s
  | sub : Typing O dyn om Γ e t → Sub O t s → Typing O dyn om Γ e s
  -- ω-rules
  /-- Rule (case_ω) of Section 3 -/
  | gcaseOm {n : Nat} {p : Fin n → Pat} {g : Fin n → Guard} {es : Fin n → Tm}
      {B : Fin n → List (Ty × Bool)} : om = true → Typing O dyn om Γ e t → SeqAcc O t p g B →
      (∀ i, ∀ x ∈ B i, ¬ Sub O x.1 .bot → Typing O dyn om (tyEnv O x.1 (p i) ++ Γ) (es i) s) →
      Sub O t (unionAll fun i => possTy (B i)) → Typing O dyn om Γ (.gcase e p g es) s
  | projOm {n : Nat} {ts : Fin (n + 1) → Ty} : om = true → Typing O dyn om Γ i .int →
      Typing O dyn om Γ e (.tup ts) → Typing O dyn om Γ (.proj i e) (unionAll ts)
  | projTopOm : om = true → Typing O dyn om Γ i .int → Typing O dyn om Γ e .tupTop →
      Typing O dyn om Γ (.proj i e) .top
  -- ?- and ⋆-rules
  | lamDyn {n : Nat} {I : List (Arrow n)} : dyn = true → I ≠ [] →
      (∀ x ∈ I, Typing O dyn om (List.ofFn x.1 ++ Γ) e x.2) →
      Typing O dyn om Γ (.lam I e) (arrsUp I)
  | lamStar {I : List (Arrow 1)} : dyn = true → Typing O dyn om Γ (.lam I e) (.arr1 t s) →
      WeakJ O (.dyn :: Γ) e (.and s .dyn) → Typing O dyn om Γ (.lam I e) (.sarr t s)
  | appDyn {n : Nat} {as : Fin n → Tm} {ss : Fin n → Ty} : dyn = true → Typing O dyn om Γ f t →
      (∀ i, Typing O dyn om Γ (as i) (ss i)) → Consist O t (.arr ss .top) →
      Typing O dyn om Γ (.app f as) .dyn
  | appStar {as : Fin 1 → Tm} : dyn = true → Typing O dyn om Γ f (.sarr t s) →
      (∀ i, Typing O dyn om Γ (as i) u) → Consist O u t →
      Typing O dyn om Γ (.app f as) (.and s .dyn)
  | projDyn : dyn = true → Typing O dyn om Γ e t → Typing O dyn om Γ i s →
      Consist O t .tupTop → Consist O s .int → Typing O dyn om Γ (.proj i e) .dyn
  | projStar {n : Nat} {ts : Fin (n + 1) → Ty} : dyn = true → Typing O dyn om Γ e (.tup ts) →
      Typing O dyn om Γ i s → Consist O s .int →
      Typing O dyn om Γ (.proj i e) (.and (unionAll ts) .dyn)
  | caseStar {n : Nat} {τ : Fin n → Test} {es : Fin n → Tm} : dyn = true →
      Typing O dyn om Γ e t →
      (∀ i, ¬ Sub O (region t τ i) .bot → Typing O dyn om Γ (es i) s) → Consist O t (tests τ) →
      Typing O dyn om Γ (.case e τ es) (.and s .dyn)
  | addStar : dyn = true → Typing O dyn om Γ a t → Typing O dyn om Γ b s →
      Consist O t .int → Consist O s .int → Typing O dyn om Γ (.add a b) (.and .int .dyn)
  | sizeStar : dyn = true → Typing O dyn om Γ e t → Consist O t .tupTop →
      Typing O dyn om Γ (.size e) (.and .int .dyn)
  /-- Rule (case⋆) of Section 3 -/
  | gcaseStar {n : Nat} {p : Fin n → Pat} {g : Fin n → Guard} {es : Fin n → Tm}
      {B : Fin n → List (Ty × Bool)} : dyn = true → Typing O dyn om Γ e t → SeqAcc O t p g B →
      (∀ i, ∀ x ∈ B i, ¬ Sub O x.1 .bot → Typing O dyn om (tyEnv O x.1 (p i) ++ Γ) (es i) s) →
      Consist O t (unionAll fun i => possTy (B i)) →
      Typing O dyn om Γ (.gcase e p g es) (.and .dyn s)

/-- Γ ⊢s e : t without ω-rules. -/
abbrev StaticJ (O : Type) := Typing O false false
/-- Γ ⊢s e : t with ω-rules. -/
abbrev StaticOmJ (O : Type) := Typing O false true
/-- Γ ⊢g e : t. -/
abbrev GradualJ (O : Type) := Typing O true true

/-! ### The enriched weak system (Definition "Enriched weak system")

`B` is the judgment on the body of the abstraction, with the n parameters first in the
environment. -/
section Enriched
variable (O : Type) (B : List Ty → Ty → Prop) {n : Nat} (I : List (Arrow n))

open Classical in
/-- The arrows of I°: the interface if the premises of (λ°) hold, none otherwise. -/
noncomputable def Io : List (Arrow n) := if ∀ x ∈ I, B (List.ofFn x.1) x.2 then I else []

/-- (I° ∧ ⋀_{S∈K} S)⇑, where `K` lists strong arrows. -/
def Lk (K : List (Ty × Ty)) (d : D O) : Prop :=
  mem true (arrsUp (Io B I)) d ∧ ∀ k ∈ K, mem true (.sarr k.1 k.2) d

/-- `Str c d`: (c → d)⋆ is a strong arrow of the abstraction, which has one parameter. -/
inductive Str : Ty → Ty → Prop
  | mk (K : List (Ty × Ty)) : n = 1 → (∀ k ∈ K, Str k.1 k.2) → c.Static → d.Static →
      (∀ r, Lk O B I K r → mem true (.arr1 c d) r) → B [.dyn] (.and d .dyn) → Str c d

/-- Static arrow atoms. -/
def Atom (a : Ty) : Prop :=
  (∃ (m : Nat) (c : Fin m → Ty) (d : Ty), (∀ i, (c i).Static) ∧ d.Static ∧ a = .arr c d) ∨
    ∃ c d : Ty, c.Static ∧ d.Static ∧ a = .sarr c d

def Admissible (a : Ty) : Prop :=
  Atom a ∧ ∀ K : List (Ty × Ty), (∀ k ∈ K, Str O B I k.1 k.2) → ¬ ∀ r, Lk O B I K r → mem true a r

/-- Conclusion of (λ°¬): I° ∧ ⋀¬aₕ with every aₕ admissible. -/
def Side (t : Ty) : Prop :=
  ∃ N : List Ty, (∀ a ∈ N, Admissible O B I a) ∧ t = .and (arrsUp (Io B I)) (.bigAnd (N.map .neg))
end Enriched

def finMax : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => max (f 0) (finMax n fun i => f i.succ)
theorem le_finMax : ∀ {n : Nat} (f : Fin n → Nat) (i : Fin n), f i ≤ finMax n f
  | n + 1, f, i => by
    simp only [finMax]
    refine Fin.cases ?_ (fun i => ?_) i
    · omega
    · have := le_finMax (fun i => f i.succ) i; omega

def depth : Tm → Nat
  | .var _ | .cst _ => 0
  | .lam _ e => depth e + 1
  | .app f as => max (depth f) (finMax _ fun i => depth (as i)) + 1
  | .proj f a | .add f a => max (depth f) (depth a) + 1
  | .tup es => finMax _ (fun i => depth (es i)) + 1
  | .case e _ es | .gcase e _ _ es => max (depth e) (finMax _ fun i => depth (es i)) + 1
  | .size e => depth e + 1

/-- Level `N` of the enriched system: rule (λ°¬) for closed abstractions of depth < N, whose
side conditions refer to the level of that depth. -/
def WeakN (O : Type) (N : Nat) : List Ty → Tm → Ty → Prop :=
  Weak O fun v t => ∃ (n : Nat) (I : List (Arrow n)) (e : Tm), v = .lam I e ∧ Closed v ∧
    ∃ _ : depth v < N, Side O (fun Γ s => WeakN O (depth v) Γ e s) I t
termination_by N

/-- Γ ⊢w¬ e ▷ t -/
def WeakE (O : Type) : List Ty → Tm → Ty → Prop :=
  Weak O fun v t => ∃ (n : Nat) (I : List (Arrow n)) (e : Tm), v = .lam I e ∧ Closed v ∧
    Side O (fun Γ s => WeakN O (depth v) Γ e s) I t

end CoreElixir
