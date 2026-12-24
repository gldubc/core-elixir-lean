import CoreElixir.Types
/-!
# Expressions and reduction (Figures 1 and 2, those of Section 3 on patterns and guards, and
functions of any arity, Section 4)

Raw de Bruijn terms. Reduction of closed programs substitutes closed values only, so
substitution under a binder never shifts the substituted value.
-/
namespace CoreElixir

/-- Test types (those of Appendix D: base types, constants, tuples, connectives). -/
inductive Test where
  | int | bool | atom | func | tupTop
  | funN (n : Nat)
  | cst (c : Cst)
  | tup {n : Nat} (τs : Fin n → Test)
  | otup {n : Nat} (τs : Fin n → Test)
  | or (τ σ : Test)
  | neg (τ : Test)

def Test.ty : Test → Ty
  | .int => .int | .bool => .bool | .atom => .atom | .func => .func | .tupTop => .tupTop
  | .cst c => .cst c | .funN n => .funN n
  | .tup τs => .tup fun i => (τs i).ty
  | .otup τs => .otup fun i => (τs i).ty
  | .or τ σ => .or τ.ty σ.ty
  | .neg τ => .neg τ.ty

/-- Patterns. The variables are numbered from left to right, so patterns are linear.
`and p q` is the auxiliary pattern p & q, which is used to refine the matched expression. -/
inductive Pat where
  | cst (c : Cst)
  | var
  | tup {n : Nat} (ps : Fin n → Pat)
  | and (p q : Pat)

/-- Number of capture variables. -/
def Pat.vars : Pat → Nat
  | .cst _ => 0
  | .var => 1
  | .tup (n := n) ps => ((List.finRange n).map fun i => (ps i).vars).sum
  | .and p q => p.vars + q.vars

/-- Guard atoms; `var i` is the capture variable number `i` of the pattern. -/
inductive GAtom where
  | cst (c : Cst)
  | var (i : Nat)
  | tup {n : Nat} (as : Fin n → GAtom)
  | proj (i a : GAtom)
  | size (a : GAtom)

inductive Cmp where
  | eq | neq | lt

/-- Guards. Their variables are the capture variables of their pattern (Section 3). -/
inductive Guard where
  | isOf (a : GAtom) (τ : Test)
  | cmp (o : Cmp) (a b : GAtom)
  | and (g h : Guard)
  | or (g h : Guard)

/-- The variables are below `k`. -/
def GAtom.Scoped (k : Nat) : GAtom → Prop
  | .cst _ => True
  | .var i => i < k
  | .tup as => ∀ i, (as i).Scoped k
  | .proj i a => i.Scoped k ∧ a.Scoped k
  | .size a => a.Scoped k
def Guard.Scoped (k : Nat) : Guard → Prop
  | .isOf a _ => a.Scoped k
  | .cmp _ a b => a.Scoped k ∧ b.Scoped k
  | .and g h | .or g h => g.Scoped k ∧ h.Scoped k

inductive Tm where
  | var (i : Nat)
  | cst (c : Cst)
  /-- λ^I x₁ … x_n. e; in e, the index i < n is the parameter number i. -/
  | lam {n : Nat} (I : List (Arrow n)) (e : Tm)
  /-- f(a₁, …, a_n) -/
  | app {n : Nat} (f : Tm) (as : Fin n → Tm)
  | tup {n : Nat} (es : Fin n → Tm)
  /-- `proj i e` is π_i e -/
  | proj (i e : Tm)
  | case {n : Nat} (e : Tm) (τ : Fin n → Test) (es : Fin n → Tm)
  | add (a b : Tm)
  | size (e : Tm)
  /-- case e (pᵢ gᵢ → eᵢ)ᵢ; in eᵢ, the indices below `(p i).vars` are the variables of pᵢ. -/
  | gcase {n : Nat} (e : Tm) (p : Fin n → Pat) (g : Fin n → Guard) (es : Fin n → Tm)

/-- `ClosedAt k e`: the free indices of `e` are below `k`. -/
def ClosedAt (k : Nat) : Tm → Prop
  | .var i => i < k
  | .cst _ => True
  | .lam (n := n) _ e => ClosedAt (n + k) e
  | .app f as => ClosedAt k f ∧ ∀ i, ClosedAt k (as i)
  | .proj f a | .add f a => ClosedAt k f ∧ ClosedAt k a
  | .tup es => ∀ i, ClosedAt k (es i)
  | .case e _ es => ClosedAt k e ∧ ∀ i, ClosedAt k (es i)
  | .size e => ClosedAt k e
  | .gcase e p g es => ClosedAt k e ∧ ∀ i, (g i).Scoped (p i).vars ∧ ClosedAt ((p i).vars + k) (es i)
abbrev Closed (e : Tm) : Prop := ClosedAt 0 e

/-- Substitution of the closed value `v` for index `k`. -/
def subst (k : Nat) (v : Tm) : Tm → Tm
  | .var i => if i < k then .var i else if i = k then v else .var (i - 1)
  | .cst c => .cst c
  | .lam (n := n) I e => .lam I (subst (n + k) v e)
  | .app f as => .app (subst k v f) fun i => subst k v (as i)
  | .proj i e => .proj (subst k v i) (subst k v e)
  | .add a b => .add (subst k v a) (subst k v b)
  | .tup es => .tup fun i => subst k v (es i)
  | .case e τ es => .case (subst k v e) τ fun i => subst k v (es i)
  | .size e => .size (subst k v e)
  | .gcase e p g es => .gcase (subst k v e) p g fun i => subst ((p i).vars + k) v (es i)

/-- Substitution of closed values for the indices `k`, `k + 1`, … -/
def substs (k : Nat) : List Tm → Tm → Tm
  | [], e => e
  | v :: σ, e => subst k v (substs (k + 1) σ e)

inductive IsVal : Tm → Prop
  | cst : IsVal (.cst c)
  | lam : IsVal (.lam I e)
  | tup {n : Nat} {vs : Fin n → Tm} : (∀ i, IsVal (vs i)) → IsVal (.tup vs)

/-- v ∈ τ (Appendix D). -/
def Test.Has : Test → Tm → Prop
  | .int, v => ∃ n, v = .cst (.int n)
  | .bool, v => ∃ c, v = .cst c ∧ c.isBool
  | .atom, v => ∃ s, v = .cst (.atom s)
  | .func, v => ∃ (n : Nat) (I : List (Arrow n)) (e : Tm), v = .lam I e
  | .funN n, v => ∃ (I : List (Arrow n)) (e : Tm), v = .lam I e
  | .tupTop, v => ∃ (n : Nat) (vs : Fin n → Tm), v = .tup vs
  | .cst c, v => v = .cst c
  | .tup (n := n) τs, v => ∃ vs : Fin n → Tm, v = .tup vs ∧ ∀ i, (τs i).Has (vs i)
  | .otup (n := m) τs, v => ∃ (n : Nat) (vs : Fin n → Tm) (h : m ≤ n),
      v = .tup vs ∧ ∀ i : Fin m, (τs i).Has (vs (i.castLE h))
  | .or τ σ, v => τ.Has v ∨ σ.Has v
  | .neg τ, v => ¬ τ.Has v

/-- Erasure of the interfaces. Two values are equal, for a program, if they are syntactically
equal up to interfaces; α-renaming is the identity on de Bruijn terms. -/
def strip : Tm → Tm
  | .var i => .var i
  | .cst c => .cst c
  | .lam (n := n) _ e => .lam (n := n) [] (strip e)
  | .app f as => .app (strip f) fun i => strip (as i)
  | .tup es => .tup fun i => strip (es i)
  | .proj i e => .proj (strip i) (strip e)
  | .case e τ es => .case (strip e) τ fun i => strip (es i)
  | .add a b => .add (strip a) (strip b)
  | .size e => .size (strip e)
  | .gcase e p g es => .gcase (strip e) p g fun i => strip (es i)

def VEq (v w : Tm) : Prop := strip v = strip w

/-- The order ≺ on abstractions. The paper fixes any strict total order; it is opaque here, so
that no proof can depend on it. `GuardCompilation.lean` assumes explicitly that it is asymmetric and
total (`FunOrder`). -/
opaque funOrd : Tm → Tm → Prop

/-- Integers, atoms, functions, tuples (the other expressions are not values). -/
def rank : Tm → Nat
  | .cst (.int _) => 0
  | .cst (.atom _) => 1
  | .lam _ _ => 2
  | .tup _ => 3
  | _ => 4

/-- The order on values, v <term v'. -/
inductive TermLt : Tm → Tm → Prop
  | rank : rank v < rank w → TermLt v w
  | int : m < n → TermLt (.cst (.int m)) (.cst (.int n))
  | atom : a < b → TermLt (.cst (.atom a)) (.cst (.atom b))
  | fn : funOrd (strip (.lam I e)) (strip (.lam J f)) → TermLt (.lam I e) (.lam J f)
  | tupLen {m n : Nat} {vs : Fin m → Tm} {ws : Fin n → Tm} : m < n → TermLt (.tup vs) (.tup ws)
  | tup {n : Nat} {vs ws : Fin n → Tm} (i : Fin n) : TermLt (vs i) (ws i) →
      (∀ j, j < i → VEq (vs j) (ws j)) → TermLt (.tup vs) (.tup ws)

def Cmp.Holds : Cmp → Tm → Tm → Prop
  | .eq, v, w => VEq v w
  | .neq, v, w => ¬ VEq v w
  | .lt, v, w => TermLt v w

/-- v/p = σ, where σ lists the captured values from left to right; v/p fails when there is no
such σ. -/
def Pat.Match : Pat → Tm → List Tm → Prop
  | .cst c, v, σ => v = .cst c ∧ σ = []
  | .var, v, σ => σ = [v]
  | .tup (n := n) ps, v, σ => ∃ (vs : Fin n → Tm) (σs : Fin n → List Tm), v = .tup vs ∧
      (∀ i, (ps i).Match (vs i) (σs i)) ∧ σ = (List.finRange n).flatMap σs
  | .and p q, v, σ => ∃ σ₁ σ₂, p.Match v σ₁ ∧ q.Match v σ₂ ∧ σ = σ₁ ++ σ₂

/-- `GEval` and `AEval` evaluate guards and atoms directly. `Guards.lean` defines the guard
reductions of the paper and proves that they agree. An atom that errors has no value; a guard
with neither result fails. -/
inductive AEval (σ : List Tm) : GAtom → Tm → Prop
  | cst : AEval σ (.cst c) (.cst c)
  | var : σ[i]? = some v → AEval σ (.var i) v
  | tup {n : Nat} {as : Fin n → GAtom} {vs : Fin n → Tm} :
      (∀ i, AEval σ (as i) (vs i)) → AEval σ (.tup as) (.tup vs)
  | proj {n : Nat} {vs : Fin n → Tm} (j : Fin n) : AEval σ i (.cst (.int (j.val : Int))) →
      AEval σ a (.tup vs) → AEval σ (.proj i a) (vs j)
  | size {n : Nat} {vs : Fin n → Tm} : AEval σ a (.tup vs) → AEval σ (.size a) (.cst (.int n))

/-- `and` and `or` evaluate their right-hand side only if they need it. -/
inductive GEval (σ : List Tm) : Guard → Bool → Prop
  | isOf : AEval σ a v → (b = true ↔ τ.Has v) → GEval σ (.isOf a τ) b
  | cmp : AEval σ a v → AEval σ a' w → (b = true ↔ o.Holds v w) → GEval σ (.cmp o a a') b
  | andT : GEval σ g true → GEval σ h b → GEval σ (.and g h) b
  | andF : GEval σ g false → GEval σ (.and g h) false
  | orT : GEval σ g true → GEval σ (.or g h) true
  | orF : GEval σ g false → GEval σ h b → GEval σ (.or g h) b

/-- v/(pg) = σ -/
def Accepts (v : Tm) (p : Pat) (g : Guard) (σ : List Tm) : Prop := p.Match v σ ∧ GEval σ g true

def upd {α : Type _} {n : Nat} (f : Fin n → α) (i : Fin n) (a : α) : Fin n → α :=
  fun j => if j = i then a else f j

/-- Evaluation contexts are given as congruence rules. -/
inductive Step : Tm → Tm → Prop
  | beta {n : Nat} {I : List (Arrow n)} {vs : Fin n → Tm} : (∀ i, IsVal (vs i)) →
      Step (.app (.lam I e) vs) (substs 0 (List.ofFn vs) e)
  | projTup {n : Nat} {vs : Fin n → Tm} (j : Fin n) : IsVal (.tup vs) →
      Step (.proj (.cst (.int (j.val : Int))) (.tup vs)) (vs j)
  | match_ {n : Nat} {τ : Fin n → Test} {es : Fin n → Tm} (j : Fin n) : IsVal v →
      (τ j).Has v → (∀ i, i < j → ¬ (τ i).Has v) → Step (.case v τ es) (es j)
  | plus : Step (.add (.cst (.int a)) (.cst (.int b))) (.cst (.int (a + b)))
  | appL {n : Nat} {as : Fin n → Tm} : Step f f' → Step (.app f as) (.app f' as)
  | appR {n : Nat} {as : Fin n → Tm} (i : Fin n) : IsVal f → (∀ j, j < i → IsVal (as j)) →
      Step (as i) a' → Step (.app f as) (.app f (upd as i a'))
  | projL : Step i i' → Step (.proj i e) (.proj i' e)
  | projR : IsVal i → Step e e' → Step (.proj i e) (.proj i e')
  | tup {n : Nat} {es : Fin n → Tm} (i : Fin n) : (∀ j, j < i → IsVal (es j)) →
      Step (es i) e' → Step (.tup es) (.tup (upd es i e'))
  | case {n : Nat} {τ : Fin n → Test} {es : Fin n → Tm} :
      Step e e' → Step (.case e τ es) (.case e' τ es)
  | addL : Step a a' → Step (.add a b) (.add a' b)
  | addR : IsVal a → Step b b' → Step (.add a b) (.add a b')
  | sizeTup {n : Nat} {vs : Fin n → Tm} : IsVal (.tup vs) →
      Step (.size (.tup vs)) (.cst (.int n))
  | size : Step e e' → Step (.size e) (.size e')
  | gmatch {n : Nat} {p : Fin n → Pat} {g : Fin n → Guard} {es : Fin n → Tm} (j : Fin n) :
      IsVal v → Accepts v (p j) (g j) σ → (∀ i, i < j → ∀ σ', ¬ Accepts v (p i) (g i) σ') →
      Step (.gcase v p g es) (substs 0 σ (es j))
  | gcase {n : Nat} {p : Fin n → Pat} {g : Fin n → Guard} {es : Fin n → Tm} :
      Step e e' → Step (.gcase e p g es) (.gcase e' p g es)

inductive Fail where
  | badFunction | outOfRange | notTuple | caseClause | badArith | badSize

inductive Err : Tm → Fail → Prop
  /-- f is not an abstraction with as many parameters as arguments. -/
  | app {n : Nat} {vs : Fin n → Tm} : IsVal f → (∀ i, IsVal (vs i)) →
      (∀ (I : List (Arrow n)) (e : Tm), f ≠ .lam I e) → Err (.app f vs) .badFunction
  | range {n : Nat} {vs : Fin n → Tm} : IsVal i → IsVal (.tup vs) →
      (∀ j : Fin n, i ≠ .cst (.int (j.val : Int))) → Err (.proj i (.tup vs)) .outOfRange
  | notTuple : IsVal i → IsVal v → (∀ (n : Nat) (vs : Fin n → Tm), v ≠ .tup vs) →
      Err (.proj i v) .notTuple
  | match_ {n : Nat} {τ : Fin n → Test} {es : Fin n → Tm} : IsVal v →
      (∀ i, ¬ (τ i).Has v) → Err (.case v τ es) .caseClause
  | plus : IsVal a → IsVal b → ¬ (∃ m n, a = .cst (.int m) ∧ b = .cst (.int n)) →
      Err (.add a b) .badArith
  | appL {n : Nat} {as : Fin n → Tm} : Err f ω → Err (.app f as) ω
  | appR {n : Nat} {as : Fin n → Tm} (i : Fin n) : IsVal f → (∀ j, j < i → IsVal (as j)) →
      Err (as i) ω → Err (.app f as) ω
  | projL : Err i ω → Err (.proj i e) ω
  | projR : IsVal i → Err e ω → Err (.proj i e) ω
  | tup {n : Nat} {es : Fin n → Tm} (i : Fin n) : (∀ j, j < i → IsVal (es j)) →
      Err (es i) ω → Err (.tup es) ω
  | case {n : Nat} {τ : Fin n → Test} {es : Fin n → Tm} : Err e ω → Err (.case e τ es) ω
  | addL : Err a ω → Err (.add a b) ω
  | addR : IsVal a → Err b ω → Err (.add a b) ω
  | sizeV : IsVal v → (∀ (n : Nat) (vs : Fin n → Tm), v ≠ .tup vs) → Err (.size v) .badSize
  | size : Err e ω → Err (.size e) ω
  | gmatch {n : Nat} {p : Fin n → Pat} {g : Fin n → Guard} {es : Fin n → Tm} : IsVal v →
      (∀ i σ, ¬ Accepts v (p i) (g i) σ) → Err (.gcase v p g es) .caseClause
  | gcase {n : Nat} {p : Fin n → Pat} {g : Fin n → Guard} {es : Fin n → Tm} :
      Err e ω → Err (.gcase e p g es) ω

inductive Steps : Tm → Tm → Prop
  | refl : Steps e e
  | head : Step e e' → Steps e' e'' → Steps e e''

def Diverges (e : Tm) : Prop := ∃ f : Nat → Tm, f 0 = e ∧ ∀ n, Step (f n) (f (n + 1))

/-! ### Closedness, substitution, progress -/

theorem ClosedAt.mono : ∀ {e : Tm} {k j : Nat}, k ≤ j → ClosedAt k e → ClosedAt j e
  | .var _, _, _, h, c => Nat.lt_of_lt_of_le c h
  | .cst _, _, _, _, _ => trivial
  | .lam _ e, _, _, h, c => ClosedAt.mono (e := e) (Nat.add_le_add_left h _) c
  | .app _ _, _, _, h, c => ⟨c.1.mono h, fun i => (c.2 i).mono h⟩
  | .proj _ _, _, _, h, c | .add _ _, _, _, h, c => ⟨c.1.mono h, c.2.mono h⟩
  | .tup _, _, _, h, c => fun i => (c i).mono h
  | .case _ _ _, _, _, h, c => ⟨c.1.mono h, fun i => (c.2 i).mono h⟩
  | .size e, _, _, h, c => ClosedAt.mono (e := e) h c
  | .gcase _ _ _ _, _, _, h, c =>
    ⟨c.1.mono h, fun i => ⟨(c.2 i).1, (c.2 i).2.mono (Nat.add_le_add_left h _)⟩⟩

theorem subst_closed {v : Tm} : ∀ {e : Tm} {k : Nat}, ClosedAt k e → subst k v e = e
  | .var i, k, c => by simp only [ClosedAt] at c; simp [subst, c]
  | .cst _, _, _ => rfl
  | .lam _ e, _, c => by simp only [subst]; rw [subst_closed (e := e) c]
  | .app f as, _, c => by
    simp only [subst]; rw [subst_closed c.1]; congr 1; funext i; exact subst_closed (c.2 i)
  | .proj f a, _, c | .add f a, _, c => by
    simp only [subst]; rw [subst_closed c.1, subst_closed c.2]
  | .tup es, _, c => by simp only [subst]; congr 1; funext i; exact subst_closed (c i)
  | .case e τ es, _, c => by
    simp only [subst]; rw [subst_closed c.1]; congr 1; funext i; exact subst_closed (c.2 i)
  | .size e, _, c => by simp only [subst]; rw [subst_closed (e := e) c]
  | .gcase e p g es, _, c => by
    simp only [subst]; rw [subst_closed c.1]; congr 1; funext i; exact subst_closed (c.2 i).2

theorem closed_subst {v : Tm} (hv : Closed v) :
    ∀ {e : Tm} {k : Nat}, ClosedAt (k + 1) e → ClosedAt k (subst k v e)
  | .var i, k, c => by
    simp only [ClosedAt] at c; simp only [subst]
    split
    · assumption
    · split
      · exact hv.mono (Nat.zero_le _)
      · omega
  | .cst _, _, _ => trivial
  | .lam _ e, _, c => closed_subst hv (e := e) c
  | .app _ _, _, c => ⟨closed_subst hv c.1, fun i => closed_subst hv (c.2 i)⟩
  | .proj _ _, _, c | .add _ _, _, c => ⟨closed_subst hv c.1, closed_subst hv c.2⟩
  | .tup _, _, c => fun i => closed_subst hv (c i)
  | .case _ _ _, _, c => ⟨closed_subst hv c.1, fun i => closed_subst hv (c.2 i)⟩
  | .size e, _, c => closed_subst hv (e := e) c
  | .gcase _ _ _ _, _, c => ⟨closed_subst hv c.1, fun i => ⟨(c.2 i).1, closed_subst hv (c.2 i).2⟩⟩

theorem closed_substs : ∀ {σ : List Tm} {e : Tm} {k : Nat}, (∀ v ∈ σ, Closed v) →
    ClosedAt (σ.length + k) e → ClosedAt k (substs k σ e)
  | [], _, _, _, c => by simpa [substs] using c
  | v :: σ, _, k, h, c => closed_subst (h v (by simp))
      (closed_substs (fun w hw => h w (by simp [hw])) (by
        rw [List.length_cons] at c; rwa [show σ.length + (k + 1) = σ.length + 1 + k by omega]))

theorem Pat.Match.length : ∀ {p : Pat} {v σ}, p.Match v σ → σ.length = p.vars
  | .cst _, _, _, h => by simp [h.2, Pat.vars]
  | .var, _, _, h => by simp only [Pat.Match] at h; simp [h, Pat.vars]
  | .tup ps, _, _, h => by
    obtain ⟨vs, σs, _, h, rfl⟩ := h
    simp only [List.length_flatMap, Pat.vars, fun i => (h i).length]
  | .and p q, _, _, h => by
    obtain ⟨σ₁, σ₂, h1, h2, rfl⟩ := h
    simp only [List.length_append, Pat.vars, h1.length, h2.length]

/-- Captured values are parts of the matched value. -/
theorem Pat.Match.all {P : Tm → Prop} (hP : ∀ {n : Nat} {vs : Fin n → Tm}, P (.tup vs) → ∀ i, P (vs i)) :
    ∀ {p : Pat} {v σ}, p.Match v σ → P v → ∀ w ∈ σ, P w
  | .cst _, _, _, h, _ => by simp [h.2]
  | .var, _, _, h, c => by simp only [Pat.Match] at h; simpa [h] using c
  | .tup ps, _, _, h, c => by
    obtain ⟨vs, σs, rfl, h, rfl⟩ := h
    intro w hw
    obtain ⟨i, _, hw⟩ := List.mem_flatMap.1 hw
    exact (h i).all hP (hP c i) w hw
  | .and p q, _, _, h, c => by
    obtain ⟨σ₁, σ₂, h1, h2, rfl⟩ := h
    intro w hw
    exact (List.mem_append.1 hw).elim (h1.all hP c w) (h2.all hP c w)

theorem Pat.Match.closed {p : Pat} {v σ} (h : p.Match v σ) (c : Closed v) : ∀ w ∈ σ, Closed w :=
  h.all (P := Closed) (fun c i => c i) c
theorem Pat.Match.vals {p : Pat} {v σ} (h : p.Match v σ) (c : IsVal v) : ∀ w ∈ σ, IsVal w :=
  h.all (P := IsVal) (fun c i => by cases c with | tup c => exact c i) c

theorem Step.closed (h : Step e e') : Closed e → Closed e' := by
  induction h with
  | beta _ =>
    intro c; exact closed_substs (fun v hv => by obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hv; exact c.2 i)
      (by rw [List.length_ofFn]; exact c.1)
  | projTup j _ => intro c; exact c.2 j
  | match_ j _ _ _ => intro c; exact c.2 j
  | plus => intro _; trivial
  | appL _ ih | projL _ ih | addL _ ih => intro c; exact ⟨ih c.1, c.2⟩
  | projR _ _ ih | addR _ _ ih => intro c; exact ⟨c.1, ih c.2⟩
  | appR i _ _ _ ih =>
    intro c; refine ⟨c.1, fun j => ?_⟩
    simp only [upd]; split
    · exact ih (c.2 i)
    · exact c.2 j
  | tup i _ _ ih =>
    intro c j; simp only [upd]; split
    · exact ih (c i)
    · exact c j
  | case _ ih | gcase _ ih => intro c; exact ⟨ih c.1, c.2⟩
  | sizeTup _ => intro _; trivial
  | size _ ih => intro c; exact ih c
  | gmatch j _ h _ =>
    intro c; exact closed_substs (h.1.closed c.1) (by rw [h.1.length]; exact (c.2 j).2)

theorem first_fin {n : Nat} {P : Fin n → Prop} (h : ∃ i, P i) :
    ∃ i, P i ∧ ∀ j, j < i → ¬ P j := by
  obtain ⟨⟨i, hi⟩, h⟩ := h
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases k : ∃ j : Fin n, j.val < i ∧ P j
    · obtain ⟨j, hj, hP⟩ := k; exact ih j.val hj j.isLt hP
    · exact ⟨_, h, fun j hj hP => k ⟨j, hj, hP⟩⟩

/-- Lemma "Progress" of the gradual system. -/
theorem progress : ∀ {e : Tm}, Closed e → IsVal e ∨ (∃ e', Step e e') ∨ ∃ ω, Err e ω
  | .var i, c => absurd c (Nat.not_lt_zero i)
  | .cst _, _ => .inl .cst
  | .lam _ _, _ => .inl .lam
  | .app (n := n) f as, c => by
    rcases progress c.1 with vf | ⟨_, h⟩ | ⟨_, h⟩
    · by_cases k : ∃ i, ¬ IsVal (as i)
      · obtain ⟨i, hi, hj⟩ := first_fin k
        have hj' : ∀ j, j < i → IsVal (as j) := fun j h => Classical.byContradiction (hj j h)
        rcases progress (c.2 i) with v | ⟨_, h⟩ | ⟨_, h⟩
        · exact absurd v hi
        · exact .inr (.inl ⟨_, .appR i vf hj' h⟩)
        · exact .inr (.inr ⟨_, .appR i vf hj' h⟩)
      · have va : ∀ i, IsVal (as i) := fun i => Classical.byContradiction fun h => k ⟨i, h⟩
        by_cases k : ∃ (I : List (Arrow n)) (e : Tm), f = .lam I e
        · obtain ⟨I, e, rfl⟩ := k; exact .inr (.inl ⟨_, .beta va⟩)
        · exact .inr (.inr ⟨_, .app vf va fun I e h => k ⟨I, e, h⟩⟩)
    · exact .inr (.inl ⟨_, .appL h⟩)
    · exact .inr (.inr ⟨_, .appL h⟩)
  | .proj i e, c => by
    rcases progress c.1 with vi | ⟨_, h⟩ | ⟨_, h⟩
    · rcases progress c.2 with ve | ⟨_, h⟩ | ⟨_, h⟩
      · by_cases k : ∃ (n : Nat) (vs : Fin n → Tm), e = .tup vs
        · obtain ⟨n, vs, rfl⟩ := k
          by_cases r : ∃ j : Fin n, i = .cst (.int (j.val : Int))
          · obtain ⟨j, rfl⟩ := r; exact .inr (.inl ⟨_, .projTup j ve⟩)
          · exact .inr (.inr ⟨_, .range vi ve fun j h => r ⟨j, h⟩⟩)
        · exact .inr (.inr ⟨_, .notTuple vi ve fun n vs h => k ⟨n, vs, h⟩⟩)
      · exact .inr (.inl ⟨_, .projR vi h⟩)
      · exact .inr (.inr ⟨_, .projR vi h⟩)
    · exact .inr (.inl ⟨_, .projL h⟩)
    · exact .inr (.inr ⟨_, .projL h⟩)
  | .add a b, c => by
    rcases progress c.1 with va | ⟨_, h⟩ | ⟨_, h⟩
    · rcases progress c.2 with vb | ⟨_, h⟩ | ⟨_, h⟩
      · by_cases k : ∃ m n, a = .cst (.int m) ∧ b = .cst (.int n)
        · obtain ⟨m, n, rfl, rfl⟩ := k; exact .inr (.inl ⟨_, .plus⟩)
        · exact .inr (.inr ⟨_, .plus va vb k⟩)
      · exact .inr (.inl ⟨_, .addR va h⟩)
      · exact .inr (.inr ⟨_, .addR va h⟩)
    · exact .inr (.inl ⟨_, .addL h⟩)
    · exact .inr (.inr ⟨_, .addL h⟩)
  | .tup es, c => by
    by_cases k : ∃ i, ¬ IsVal (es i)
    · obtain ⟨i, hi, hj⟩ := first_fin k
      have hj' : ∀ j, j < i → IsVal (es j) := fun j h => Classical.byContradiction (hj j h)
      rcases progress (c i) with v | ⟨_, h⟩ | ⟨_, h⟩
      · exact absurd v hi
      · exact .inr (.inl ⟨_, .tup i hj' h⟩)
      · exact .inr (.inr ⟨_, .tup i hj' h⟩)
    · exact .inl (.tup fun i => Classical.byContradiction fun h => k ⟨i, h⟩)
  | .case e τ es, c => by
    rcases progress c.1 with v | ⟨_, h⟩ | ⟨_, h⟩
    · by_cases k : ∃ i, (τ i).Has e
      · obtain ⟨i, hi, hj⟩ := first_fin k; exact .inr (.inl ⟨_, .match_ i v hi hj⟩)
      · exact .inr (.inr ⟨_, .match_ v fun i h => k ⟨i, h⟩⟩)
    · exact .inr (.inl ⟨_, .case h⟩)
    · exact .inr (.inr ⟨_, .case h⟩)
  | .size e, c => by
    rcases progress (e := e) c with v | ⟨_, h⟩ | ⟨_, h⟩
    · by_cases k : ∃ (n : Nat) (vs : Fin n → Tm), e = .tup vs
      · obtain ⟨n, vs, rfl⟩ := k; exact .inr (.inl ⟨_, .sizeTup v⟩)
      · exact .inr (.inr ⟨_, .sizeV v fun n vs h => k ⟨n, vs, h⟩⟩)
    · exact .inr (.inl ⟨_, .size h⟩)
    · exact .inr (.inr ⟨_, .size h⟩)
  | .gcase e p g es, c => by
    rcases progress c.1 with v | ⟨_, h⟩ | ⟨_, h⟩
    · by_cases k : ∃ i σ, Accepts e (p i) (g i) σ
      · obtain ⟨i, ⟨σ, hi⟩, hj⟩ := first_fin k
        exact .inr (.inl ⟨_, .gmatch i v hi fun j hij σ' h => hj j hij ⟨σ', h⟩⟩)
      · exact .inr (.inr ⟨_, .gmatch v fun i σ h => k ⟨i, σ, h⟩⟩)
    · exact .inr (.inl ⟨_, .gcase h⟩)
    · exact .inr (.inr ⟨_, .gcase h⟩)

end CoreElixir
