import CoreElixir.Guards
import CoreElixir.Interfaces
/-!
# Compilation of the guards of FW-Elixir (Section 6 and Appendix "Guard Compilation")

FW-Elixir guards have negation, more comparisons, and bare selectors. `EGuard.T` and `EGuard.N` are
the two translations into the guards of Core Elixir, and `guard_compilation` is Lemma "Guard
compilation".
-/
namespace CoreElixir

/-! ### The order on values is total

The compilation of `not (D₁ < D₂)` depends on it. The order ≺ on functions is any strict total order,
as in the paper; transitivity is not needed. -/

/-- A value that is a function, up to its interfaces. -/
def IsFun (f : Tm) : Prop := ∃ (n : Nat) (I : List (Arrow n)) (e : Tm), f = strip (.lam I e)

structure FunOrder : Prop where
  asymm : ∀ {f g}, IsFun f → IsFun g → funOrd f g → ¬ funOrd g f
  total : ∀ {f g}, IsFun f → IsFun g → funOrd f g ∨ f = g ∨ funOrd g f

theorem vEq_symm {v w : Tm} (h : VEq v w) : VEq w v := Eq.symm h
theorem VEq.rank {v w : Tm} (h : VEq v w) : rank v = rank w := by
  rw [← rank_strip v, ← rank_strip w, h]
theorem vEq_tup {n : Nat} {vs ws : Fin n → Tm} :
    VEq (.tup vs) (.tup ws) ↔ ∀ i, VEq (vs i) (ws i) := by
  simp only [VEq, strip, Tm.tup.injEq, heq_eq_eq, true_and]
  exact ⟨fun h i => congrFun h i, fun h => funext h⟩
theorem vEq_len {m n : Nat} {vs : Fin m → Tm} {ws : Fin n → Tm} (h : VEq (.tup vs) (.tup ws)) :
    m = n := by 
  simp only [VEq, strip, Tm.tup.injEq] at h; exact h.1

theorem TermLt.rank_le {v w : Tm} (h : TermLt v w) : CoreElixir.rank v ≤ CoreElixir.rank w := by
  cases h with
  | rank h => exact Nat.le_of_lt h
  | _ => exact Nat.le_refl _

theorem TermLt.irrefl (O : FunOrder) {v w : Tm} (h : TermLt v w) : ¬ VEq v w := by
  induction h with
  | rank h => intro e; have := e.rank; omega
  | int h => intro e; simp only [VEq, CoreElixir.strip, Tm.cst.injEq, Cst.int.injEq] at e; omega
  | atom h =>
    intro e; simp only [VEq, CoreElixir.strip, Tm.cst.injEq, Cst.atom.injEq] at e
    subst e; exact Std.lt_irrefl h
  | fn h => intro e; rw [e] at h; exact O.asymm ⟨_, _, _, rfl⟩ ⟨_, _, _, rfl⟩ h h
  | tupLen h => intro e; have := vEq_len e; omega
  | tup i _ _ ih => exact fun e => ih (vEq_tup.1 e i)

theorem TermLt.asymm (O : FunOrder) {v w : Tm} (h : TermLt v w) : ¬ TermLt w v := by
  induction h with
  | rank h => intro k; have := k.rank_le; omega
  | int h =>
    intro k
    cases k with
    | rank k => exact Nat.lt_irrefl _ k
    | int k => omega
  | atom h =>
    intro k
    cases k with
    | rank k => exact Nat.lt_irrefl _ k
    | atom k => exact Std.lt_irrefl (Std.lt_trans h k)
  | fn h =>
    intro k
    cases k with
    | rank k => exact Nat.lt_irrefl _ k
    | fn k => exact O.asymm ⟨_, _, _, rfl⟩ ⟨_, _, _, rfl⟩ h k
  | tupLen h =>
    intro k
    cases k with
    | rank k => exact Nat.lt_irrefl _ k
    | tupLen k => omega
    | tup => omega
  | tup i h e ih =>
    intro k
    cases k with
    | rank k => exact Nat.lt_irrefl _ k
    | tupLen k => omega
    | tup j k e' =>
      rcases Nat.lt_trichotomy i.val j.val with l | l | l
      · exact h.irrefl O (vEq_symm (e' i l))
      · obtain rfl := Fin.ext l; exact ih k
      · exact k.irrefl O (vEq_symm (e j l))

theorem termLt_total (O : FunOrder) {v : Tm} (hv : IsVal v) :
    ∀ {w : Tm}, IsVal w → TermLt v w ∨ VEq v w ∨ TermLt w v := by
  have ranks : ∀ {v w : Tm}, (rank v = rank w → TermLt v w ∨ VEq v w ∨ TermLt w v) →
      TermLt v w ∨ VEq v w ∨ TermLt w v := fun {v w} h => by
    rcases Nat.lt_trichotomy (rank v) (rank w) with l | l | l
    · exact .inl (.rank l)
    · exact h l
    · exact .inr (.inr (.rank l))
  induction hv with
  | @cst c =>
    intro w hw
    refine ranks fun r => ?_
    cases hw with
    | @cst c' =>
      cases c with
      | int m => cases c' with
        | atom => cases r
        | int n =>
          rcases Int.lt_trichotomy m n with l | l | l
          · exact .inl (.int l)
          · subst l; exact .inr (.inl rfl)
          · exact .inr (.inr (.int l))
      | atom a => cases c' with
        | int => cases r
        | atom b =>
          by_cases l : a < b
          · exact .inl (.atom l)
          · by_cases l' : b < a
            · exact .inr (.inr (.atom l'))
            · obtain rfl := Std.le_antisymm (Std.not_lt.1 l') (Std.not_lt.1 l)
              exact .inr (.inl rfl)
    | lam => cases c <;> cases r
    | tup => cases c <;> cases r
  | @lam n I e =>
    intro w hw
    refine ranks fun r => ?_
    cases hw with
    | @cst c => cases c <;> cases r
    | tup => cases r
    | @lam m J f =>
      rcases O.total ⟨_, I, e, rfl⟩ ⟨_, J, f, rfl⟩ with l | l | l
      · exact .inl (.fn l)
      · exact .inr (.inl l)
      · exact .inr (.inr (.fn l))
  | @tup n vs _ ih =>
    intro w hw
    refine ranks fun r => ?_
    cases hw with
    | @cst c => cases c <;> cases r
    | lam => cases r
    | @tup m ws hw =>
      rcases Nat.lt_trichotomy n m with l | l | l
      · exact .inl (.tupLen l)
      · subst l
        by_cases k : ∃ i, ¬ VEq (vs i) (ws i)
        · obtain ⟨i, hi, hj⟩ := first_fin k
          have hj : ∀ j, j < i → VEq (vs j) (ws j) := fun j l => Classical.byContradiction (hj j l)
          rcases ih i (hw i) with l | l | l
          · exact .inl (.tup i l hj)
          · exact absurd l hi
          · exact .inr (.inr (.tup i l fun j l => vEq_symm (hj j l)))
        · exact .inr (.inl (vEq_tup.2 fun i => Classical.byContradiction fun h => k ⟨i, h⟩))
      · exact .inr (.inr (.tupLen l))

/-- "v₁ < v₂ is false if and only if v₂ < v₁ or v₁ = v₂" -/
theorem not_termLt (O : FunOrder) {v w : Tm} (hv : IsVal v) (hw : IsVal w) :
    ¬ TermLt v w ↔ TermLt w v ∨ VEq v w :=
  ⟨fun h => ((termLt_total O hv hw).resolve_left h).symm,
    fun h k => h.elim (k.asymm O) (k.irrefl O)⟩

/-! ### Guards of FW-Elixir -/

/-- Selectors D. Singletons are constants and tuples of singletons, which are tuples of selectors. -/
inductive Sel where
  | cst (c : Cst)
  | var (i : Nat)
  /-- elem(D₁, D₂): the component number D₂ of D₁ -/
  | elem (d i : Sel)
  | tupleSize (d : Sel)
  | tup {n : Nat} (ds : Fin n → Sel)

/-- Checks C -/
inductive Check where
  | isInteger | isAtom | isTuple | isFunction
  | isFunctionN (n : Nat)

inductive EOp where
  | eq | neq | lt | gt | le | ge

inductive EGuard where
  | sel (d : Sel)
  | check (c : Check) (d : Sel)
  | not (g : EGuard)
  | and (g h : EGuard)
  | or (g h : EGuard)
  | cmp (o : EOp) (d d' : Sel)

/-- The type tested by a check. -/
def Check.test : Check → Test
  | .isInteger => .int | .isAtom => .atom | .isTuple => .tupTop | .isFunction => .func
  | .isFunctionN n => .funN n

def Sel.Scoped (k : Nat) : Sel → Prop
  | .cst _ => True
  | .var i => i < k
  | .elem d i => d.Scoped k ∧ i.Scoped k
  | .tupleSize d => d.Scoped k
  | .tup ds => ∀ i, (ds i).Scoped k
def EGuard.Scoped (k : Nat) : EGuard → Prop
  | .sel d | .check _ d => d.Scoped k
  | .not g => g.Scoped k
  | .and g h | .or g h => g.Scoped k ∧ h.Scoped k
  | .cmp _ d d' => d.Scoped k ∧ d'.Scoped k

/-! ### Evaluation in Elixir

`σ` gives the values of the variables. A selector or a guard that errors has no value. -/

inductive SEval (σ : List Tm) : Sel → Tm → Prop
  | cst : SEval σ (.cst c) (.cst c)
  | var : σ[i]? = some v → SEval σ (.var i) v
  | elem {n : Nat} {vs : Fin n → Tm} (j : Fin n) : SEval σ d (.tup vs) →
      SEval σ i (.cst (.int (j.val : Int))) → SEval σ (.elem d i) (vs j)
  | tupleSize {n : Nat} {vs : Fin n → Tm} : SEval σ d (.tup vs) →
      SEval σ (.tupleSize d) (.cst (.int n))
  | tup {n : Nat} {ds : Fin n → Sel} {vs : Fin n → Tm} : (∀ i, SEval σ (ds i) (vs i)) →
      SEval σ (.tup ds) (.tup vs)

def EOp.Holds : EOp → Tm → Tm → Prop
  | .eq, v, w => VEq v w
  | .neq, v, w => ¬ VEq v w
  | .lt, v, w => TermLt v w
  | .gt, v, w => TermLt w v
  | .le, v, w => TermLt v w ∨ VEq v w
  | .ge, v, w => TermLt w v ∨ VEq v w

/-- `EEval σ G v`: Gσ evaluates to v. The left operand of `and` and `or` and the operand of `not` must
be Booleans; the right operand is returned as it is. `ofB` maps Booleans to the atoms. -/
inductive EEval (σ : List Tm) : EGuard → Tm → Prop
  | sel : SEval σ d v → EEval σ (.sel d) v
  | check : SEval σ d v → (b = true ↔ c.test.Has v) → EEval σ (.check c d) (ofB b)
  | not : EEval σ g (ofB b) → EEval σ (.not g) (ofB !b)
  | andT : EEval σ g gtrue → EEval σ h v → EEval σ (.and g h) v
  | andF : EEval σ g gfalse → EEval σ (.and g h) gfalse
  | orT : EEval σ g gtrue → EEval σ (.or g h) gtrue
  | orF : EEval σ g gfalse → EEval σ h v → EEval σ (.or g h) v
  | cmp : SEval σ d v → SEval σ d' w → (b = true ↔ o.Holds v w) → EEval σ (.cmp o d d') (ofB b)

/-! ### The compilation (Figures "Guard Compilation" and "Negated Guard Compilation") -/

/-- T_D; the figure omits the cases of constants and variables, which are the identity. -/
def Sel.T : Sel → GAtom
  | .cst c => .cst c
  | .var i => .var i
  | .elem d i => .proj i.T d.T
  | .tupleSize d => .size d.T
  | .tup ds => .tup fun i => (ds i).T

/-- The guard `size 0 ? int`, which always fails -/
def gErr : Guard := .isOf (.size (.cst (.int 0))) .int
/-- (a ? b) or ((a ? ¬bool) and err), for the Boolean b -/
def selB (a : GAtom) (b : Bool) : Guard :=
  .or (.isOf a (.cst (.atom (if b then "true" else "false")))) (.and (.isOf a (.neg .bool)) gErr)

def ltG (a b : GAtom) : Guard := .cmp .lt a b
def eqG (a b : GAtom) : Guard := .cmp .eq a b

mutual
/-- T_G -/
def EGuard.T : EGuard → Guard
  | .sel d => selB d.T true
  | .check c d => .isOf d.T c.test
  | .and g h => .and g.T h.T
  | .or g h => .or g.T h.T
  | .not g => g.N
  | .cmp .eq d d' => eqG d.T d'.T
  | .cmp .neq d d' => .cmp .neq d.T d'.T
  | .cmp .lt d d' => ltG d.T d'.T
  | .cmp .gt d d' => ltG d'.T d.T
  | .cmp .le d d' => .or (ltG d.T d'.T) (eqG d.T d'.T)
  | .cmp .ge d d' => .or (ltG d'.T d.T) (eqG d.T d'.T)
/-- N_G -/
def EGuard.N : EGuard → Guard
  | .sel d => selB d.T false
  | .check c d => .isOf d.T (.neg c.test)
  | .and g h => .or g.N h.N
  | .or g h => .and g.N h.N
  | .not g => g.T
  | .cmp .eq d d' => .cmp .neq d.T d'.T
  | .cmp .neq d d' => eqG d.T d'.T
  | .cmp .lt d d' => .or (ltG d'.T d.T) (eqG d.T d'.T)
  | .cmp .gt d d' => .or (ltG d.T d'.T) (eqG d.T d'.T)
  | .cmp .le d d' => ltG d'.T d.T
  | .cmp .ge d d' => ltG d.T d'.T
end

theorem Sel.scoped {k : Nat} : ∀ {d : Sel}, d.Scoped k → d.T.Scoped k
  | .cst _, _ => trivial
  | .var _, h => h
  | .elem _ _, h => ⟨Sel.scoped h.2, Sel.scoped h.1⟩
  | .tupleSize d, h => Sel.scoped (d := d) h
  | .tup _, h => fun i => Sel.scoped (h i)

theorem EGuard.scoped {k : Nat} : ∀ {g : EGuard}, g.Scoped k → g.T.Scoped k ∧ g.N.Scoped k
  | .sel d, h => by
    have := Sel.scoped (d := d) h
    simp [EGuard.T, EGuard.N, selB, gErr, Guard.Scoped, GAtom.Scoped, this]
  | .check _ d, h => by
    have := Sel.scoped (d := d) h; simp [EGuard.T, EGuard.N, Guard.Scoped, this]
  | .not g, h => by
    have := EGuard.scoped (g := g) h; simp only [EGuard.T, EGuard.N]; exact this.symm
  | .and _ _, h | .or _ _, h => by
    have h1 := EGuard.scoped h.1; have h2 := EGuard.scoped h.2
    simp [EGuard.T, EGuard.N, Guard.Scoped, h1, h2]
  | .cmp o _ _, h => by
    have h1 := Sel.scoped h.1; have h2 := Sel.scoped h.2
    cases o <;> simp [EGuard.T, EGuard.N, ltG, eqG, Guard.Scoped, h1, h2]

/-! ### Correctness -/

/-- "The atom T_D(D)σ errors if and only if Dσ does, and otherwise both evaluate to the same
value." -/
theorem sel_iff {σ : List Tm} : ∀ {d : Sel} {v : Tm}, AEval σ d.T v ↔ SEval σ d v
  | .cst _, _ => ⟨fun h => by cases h; exact .cst, fun h => by cases h; exact .cst⟩
  | .var _, _ => ⟨fun h => by cases h with | var h => exact .var h,
      fun h => by cases h with | var h => exact .var h⟩
  | .elem d i, v => by
    constructor
    · intro h; simp only [Sel.T] at h
      cases h with | proj j h1 h2 => exact .elem j (sel_iff.1 h2) (sel_iff.1 h1)
    · intro h; cases h with | elem j h1 h2 => exact .proj j (sel_iff.2 h2) (sel_iff.2 h1)
  | .tupleSize d, v => by
    constructor
    · intro h; simp only [Sel.T] at h; cases h with | size h => exact .tupleSize (sel_iff.1 h)
    · intro h; cases h with | tupleSize h => exact .size (sel_iff.2 h)
  | .tup ds, v => by
    constructor
    · intro h; simp only [Sel.T] at h; cases h with | tup h => exact .tup fun i => sel_iff.1 (h i)
    · intro h; cases h with | tup h => exact .tup fun i => sel_iff.2 (h i)

theorem ofB_inj {b b' : Bool} (h : ofB b = ofB b') : b = b' := by
  cases b <;> cases b' <;> first | rfl | simp [ofB, gtrue, gfalse] at h

theorem aeval_val {σ : List Tm} (hσ : ∀ v ∈ σ, IsVal v) {a v} (h : AEval σ a v) : IsVal v := by
  induction h with
  | cst | size => exact .cst
  | var h => exact hσ _ (List.mem_of_getElem? h)
  | tup _ ih => exact .tup ih
  | proj j _ _ _ ih => cases ih with | tup h => exact h j

theorem isOf_iff {σ : List Tm} {a τ} {b : Bool} :
    GEval σ (.isOf a τ) b ↔ ∃ v, AEval σ a v ∧ (b = true ↔ τ.Has v) :=
  ⟨fun h => by cases h with | isOf h k => exact ⟨_, h, k⟩, fun ⟨_, h, k⟩ => .isOf h k⟩
theorem cmp_iff {σ : List Tm} {o a a'} {b : Bool} :
    GEval σ (.cmp o a a') b ↔ ∃ v w, AEval σ a v ∧ AEval σ a' w ∧ (b = true ↔ o.Holds v w) :=
  ⟨fun h => by cases h with | cmp h h' k => exact ⟨_, _, h, h', k⟩, fun ⟨_, _, h, h', k⟩ => .cmp h h' k⟩

/-- (a' < a) or (a = a'), and its variants -/
theorem lt_or_eq {σ : List Tm} {a₁ a₂ b₁ b₂ : GAtom} {b : Bool} {P : Prop} {v w v' w' : Tm}
    (h1 : AEval σ a₁ v) (h2 : AEval σ a₂ w) (h3 : AEval σ b₁ v') (h4 : AEval σ b₂ w')
    (hP : P ↔ TermLt v w ∨ VEq v' w') :
    GEval σ (.or (ltG a₁ a₂) (eqG b₁ b₂)) b ↔ (b = true ↔ P) := by
  have lt : ∀ {c : Bool}, GEval σ (ltG a₁ a₂) c ↔ (c = true ↔ TermLt v w) := by
    intro c
    refine cmp_iff.trans ⟨fun ⟨_, _, k1, k2, k⟩ => ?_, fun k => ⟨_, _, h1, h2, k⟩⟩
    rw [h1.det k1, h2.det k2]; exact k
  have eq : ∀ {c : Bool}, GEval σ (eqG b₁ b₂) c ↔ (c = true ↔ VEq v' w') := by
    intro c
    refine cmp_iff.trans ⟨fun ⟨_, _, k1, k2, k⟩ => ?_, fun k => ⟨_, _, h3, h4, k⟩⟩
    rw [h3.det k1, h4.det k2]; exact k
  rw [hP]
  constructor
  · intro h
    cases h with
    | orT h => simp [lt.1 h |>.1 rfl]
    | orF h k =>
      have : ¬ TermLt v w := fun c => by have := (lt.1 h).2 c; cases this
      simp [this, eq.1 k]
  · intro h
    by_cases c : TermLt v w
    · obtain rfl := h.2 (.inl c); exact .orT (lt.2 (by simp [c]))
    · exact .orF (lt.2 (by simp [c])) (eq.2 (by simpa [c] using h))

/-- The translations of a bare selector: it must be a Boolean, and it is compared with `c`. -/
theorem selB_iff {σ : List Tm} {a : GAtom} {b c : Bool} :
    GEval σ (selB a c) b ↔ AEval σ a (ofB (b == c)) := by
  have err : ∀ {b}, ¬ GEval σ gErr b := fun h => by
    obtain ⟨_, h, _⟩ := isOf_iff.1 h
    cases h with | size h => cases h
  constructor
  · intro h
    cases h with
    | orT h =>
      obtain ⟨v, h, k⟩ := isOf_iff.1 h
      have := k.1 rfl; simp only [Test.Has] at this; subst this
      cases c <;> exact h
    | orF h k =>
      cases k with
      | andT _ k => exact (err k).elim
      | andF k =>
        obtain ⟨v, h, e⟩ := isOf_iff.1 h
        obtain ⟨w, h', e'⟩ := isOf_iff.1 k
        obtain rfl := h.det h'
        simp only [Test.Has, Bool.false_eq_true, false_iff, Classical.not_not] at e e'
        obtain ⟨d, rfl, hd⟩ := e'
        cases d with
        | int => exact hd.elim
        | atom s =>
          rcases hd with rfl | rfl <;> cases c <;>
            first | exact h' | exact absurd (show _ = _ from rfl) e | simp at e
  · intro h
    by_cases e : b = true
    · subst e
      refine .orT (isOf_iff.2 ⟨_, h, ?_⟩)
      cases c <;> simp [Test.Has, ofB, gtrue, gfalse]
    · obtain rfl : b = false := by simpa using e
      refine .orF (isOf_iff.2 ⟨_, h, ?_⟩) (.andF (isOf_iff.2 ⟨_, h, ?_⟩)) <;>
        cases c <;> simp [Test.Has, ofB, gtrue, gfalse, Cst.isBool]

/-- The translations compute the Boolean results of a guard, and nothing else. -/
theorem compile_iff (O : FunOrder) {σ : List Tm} (hσ : ∀ v ∈ σ, IsVal v) : ∀ (g : EGuard) (b : Bool),
    (GEval σ g.T b ↔ EEval σ g (ofB b)) ∧ (GEval σ g.N b ↔ EEval σ g (ofB !b))
  | .sel d, b => by
    have : ∀ {v}, EEval σ (.sel d) v ↔ SEval σ d v :=
      ⟨fun h => by cases h with | sel h => exact h, .sel⟩
    simp only [EGuard.T, EGuard.N, selB_iff, sel_iff, this]
    cases b <;> exact ⟨Iff.rfl, Iff.rfl⟩
  | .check c d, b => by
    have : ∀ {b}, EEval σ (.check c d) (ofB b) ↔ ∃ v, SEval σ d v ∧ (b = true ↔ c.test.Has v) := by
      intro b
      refine ⟨fun h => ?_, fun ⟨_, h, k⟩ => .check h k⟩
      generalize e : ofB b = r at h
      cases h with | check h k => obtain rfl := ofB_inj e; exact ⟨_, h, k⟩
    simp only [EGuard.T, EGuard.N, isOf_iff, sel_iff, this, true_and]
    refine exists_congr fun v => and_congr Iff.rfl ?_
    simp only [Test.Has]; cases b <;> simp
  | .not g, b => by
    have : ∀ {b}, EEval σ (.not g) (ofB b) ↔ EEval σ g (ofB !b) := by
      intro b
      refine ⟨fun h => ?_, fun h => by simpa using EEval.not h⟩
      generalize e : ofB b = r at h
      cases h with | not h => obtain rfl := ofB_inj e; simpa using h
    simp only [EGuard.T, EGuard.N, this, Bool.not_not]
    exact ⟨(compile_iff O hσ g b).2, (compile_iff O hσ g b).1⟩
  | .and g h, b => by
    have gt := (compile_iff O hσ g true); have gf := (compile_iff O hσ g false)
    have hb := compile_iff O hσ h b
    simp only [EGuard.T, EGuard.N]
    constructor
    · constructor
      · intro k; cases k with
        | andT k k' => exact .andT (gt.1.1 k) (hb.1.1 k')
        | andF k => exact .andF (gf.1.1 k)
      · intro k; generalize e : ofB b = r at k
        cases k with
        | andT k k' => subst e; exact .andT (gt.1.2 k) (hb.1.2 k')
        | andF k => obtain rfl := ofB_inj (b' := false) e; exact .andF (gf.1.2 k)
    · constructor
      · intro k; cases k with
        | orT k => exact .andF (gt.2.1 k)
        | orF k k' => exact .andT (gf.2.1 k) (hb.2.1 k')
      · intro k; generalize e : ofB (!b) = r at k
        cases k with
        | andT k k' => subst e; exact .orF (gf.2.2 k) (hb.2.2 k')
        | andF k =>
          obtain rfl : b = true := by simpa using ofB_inj (b' := false) e
          exact .orT (gt.2.2 k)
  | .or g h, b => by
    have gt := (compile_iff O hσ g true); have gf := (compile_iff O hσ g false)
    have hb := compile_iff O hσ h b
    simp only [EGuard.T, EGuard.N]
    constructor
    · constructor
      · intro k; cases k with
        | orT k => exact .orT (gt.1.1 k)
        | orF k k' => exact .orF (gf.1.1 k) (hb.1.1 k')
      · intro k; generalize e : ofB b = r at k
        cases k with
        | orT k => obtain rfl := ofB_inj (b' := true) e; exact .orT (gt.1.2 k)
        | orF k k' => subst e; exact .orF (gf.1.2 k) (hb.1.2 k')
    · constructor
      · intro k; cases k with
        | andT k k' => exact .orF (gt.2.1 k) (hb.2.1 k')
        | andF k => exact .orT (gf.2.1 k)
      · intro k; generalize e : ofB (!b) = r at k
        cases k with
        | orT k =>
          obtain rfl : b = false := by simpa using ofB_inj (b' := true) e
          exact .andF (gf.2.2 k)
        | orF k k' => subst e; exact .andT (gt.2.2 k) (hb.2.2 k')
  | .cmp o d d', b => by
    have ev : ∀ {b}, EEval σ (.cmp o d d') (ofB b) ↔
        ∃ v w, AEval σ d.T v ∧ AEval σ d'.T w ∧ (b = true ↔ o.Holds v w) := by
      intro b
      simp only [sel_iff]
      refine ⟨fun h => ?_, fun ⟨_, _, h, h', k⟩ => .cmp h h' k⟩
      generalize e : ofB b = r at h
      cases h with | cmp h h' k => obtain rfl := ofB_inj e; exact ⟨_, _, h, h', k⟩
    -- both translations evaluate the two selectors
    by_cases c : (∃ v, AEval σ d.T v) ∧ ∃ w, AEval σ d'.T w
    · obtain ⟨⟨v, h⟩, w, h'⟩ := c
      have ev : ∀ {b}, EEval σ (.cmp o d d') (ofB b) ↔ (b = true ↔ o.Holds v w) := by
        intro b
        refine ev.trans ⟨fun ⟨_, _, k, k', e⟩ => ?_, fun e => ⟨_, _, h, h', e⟩⟩
        rw [h.det k, h'.det k']; exact e
      have cm : ∀ {o a a' v w} {b : Bool}, AEval σ a v → AEval σ a' w →
          (GEval σ (.cmp o a a') b ↔ (b = true ↔ o.Holds v w)) := by
        intro o a a' v w b h h'
        refine cmp_iff.trans ⟨fun ⟨_, _, k, k', e⟩ => ?_, fun e => ⟨_, _, h, h', e⟩⟩
        rw [h.det k, h'.det k']; exact e
      have hv := aeval_val hσ h; have hw := aeval_val hσ h'
      have neg : ∀ {P : Prop}, (b = true ↔ ¬ P) ↔ ((!b) = true ↔ P) := by
        intro P; cases b <;> simp
      have sym : VEq v w ↔ VEq w v := ⟨Eq.symm, Eq.symm⟩
      rw [ev, ev]
      cases o with
      | eq => exact ⟨cm h h', (cm h h').trans neg⟩
      | neq =>
        refine ⟨cm h h', (cm h h').trans ?_⟩
        rw [← neg]; simp only [Cmp.Holds, EOp.Holds, Classical.not_not]
      | lt =>
        refine ⟨cm h h', ?_⟩
        rw [← neg]; exact lt_or_eq h' h h h' (not_termLt O hv hw)
      | gt =>
        refine ⟨cm h' h, ?_⟩
        rw [← neg]; exact lt_or_eq h h' h h' ((not_termLt O hw hv).trans (or_congr Iff.rfl sym.symm))
      | le =>
        refine ⟨lt_or_eq h h' h h' Iff.rfl, (cm h' h).trans ?_⟩
        rw [← neg]; simp only [Cmp.Holds, EOp.Holds]
        rw [sym, ← not_termLt O hw hv, Classical.not_not]
      | ge =>
        refine ⟨lt_or_eq h' h h h' Iff.rfl, (cm h h').trans ?_⟩
        rw [← neg]; simp only [Cmp.Holds, EOp.Holds]
        rw [← not_termLt O hv hw, Classical.not_not]
    · have no : ∀ {b}, ¬ EEval σ (.cmp o d d') (ofB b) := fun h => by
        obtain ⟨v, w, h, h', _⟩ := ev.1 h; exact c ⟨⟨v, h⟩, w, h'⟩
      have n1 : ∀ {o b}, ¬ GEval σ (.cmp o d.T d'.T) b := fun h => by
        obtain ⟨v, w, h, h', _⟩ := cmp_iff.1 h; exact c ⟨⟨v, h⟩, w, h'⟩
      have n2 : ∀ {o b}, ¬ GEval σ (.cmp o d'.T d.T) b := fun h => by
        obtain ⟨v, w, h, h', _⟩ := cmp_iff.1 h; exact c ⟨⟨w, h'⟩, v, h⟩
      have o1 : ∀ {b h}, ¬ GEval σ (.or (.cmp .lt d.T d'.T) h) b := fun h => by
        cases h with | orT h | orF h _ => exact n1 h
      have o2 : ∀ {b h}, ¬ GEval σ (.or (.cmp .lt d'.T d.T) h) b := fun h => by
        cases h with | orT h | orF h _ => exact n2 h
      cases o <;> simp only [EGuard.T, EGuard.N, ltG, eqG, no, n1, n2, o1, o2, and_self]

/-- "It errors or evaluates to a value that is not a Boolean" -/
def EGuard.Fails (σ : List Tm) (g : EGuard) : Prop := ∀ v, EEval σ g v → v ≠ gtrue ∧ v ≠ gfalse

/-- **Lemma "Guard compilation"**, for the guard reductions of the paper. -/
theorem guard_compilation (O : FunOrder) {σ : List Tm} (hσ : ∀ v ∈ σ, IsVal v) {g : EGuard}
    (c : g.Scoped σ.length) :
    (EEval σ g gtrue →
      GSteps (g.T.inst σ) (.val gtrue) ∧ GSteps (g.N.inst σ) (.val gfalse)) ∧
    (EEval σ g gfalse →
      GSteps (g.T.inst σ) (.val gfalse) ∧ GSteps (g.N.inst σ) (.val gtrue)) ∧
    (g.Fails σ → GSteps (g.T.inst σ) .fail ∧ GSteps (g.N.inst σ) .fail) := by
  obtain ⟨cT, cN⟩ := g.scoped c
  have t := compile_iff O hσ g true
  have f := compile_iff O hσ g false
  refine ⟨fun h => ⟨(guard_true_iff hσ cT).1 (t.1.2 h), (guard_false_iff hσ cN).1 (f.2.2 h)⟩,
    fun h => ⟨(guard_false_iff hσ cT).1 (f.1.2 h), (guard_true_iff hσ cN).1 (t.2.2 h)⟩,
    fun h => ⟨(guard_fail_iff hσ cT).1 fun ⟨b, k⟩ => ?_, (guard_fail_iff hσ cN).1 fun ⟨b, k⟩ => ?_⟩⟩
  · have := h _ ((compile_iff O hσ g b).1.1 k)
    cases b
    · exact this.2 rfl
    · exact this.1 rfl
  · have := h _ ((compile_iff O hσ g b).2.1 k)
    cases b
    · exact this.1 rfl
    · exact this.2 rfl

/-- "In particular, Gσ succeeds if and only if T_G(G)σ reduces to true." -/
theorem guard_compilation_succeeds (O : FunOrder) {σ : List Tm} (hσ : ∀ v ∈ σ, IsVal v) {g : EGuard}
    (c : g.Scoped σ.length) : EEval σ g gtrue ↔ GSteps (g.T.inst σ) (.val gtrue) :=
  (compile_iff O hσ g true).1.symm.trans (guard_true_iff hσ (g.scoped c).1)

end CoreElixir
