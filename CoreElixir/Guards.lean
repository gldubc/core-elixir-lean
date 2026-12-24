import CoreElixir.Determinism
/-!
# Guard reductions (Figures "Pattern Matching and Guard Reductions" and "Guard Reductions")

In the paper, expressions reduce by guards (rule Case), guards by atoms (rule Context_a), and
atoms are expressions. `Syntax.lean` breaks this circle with a direct evaluation of guards
(`GEval`). This file defines the reductions of the paper on the instances gσ of guards, and
proves that they give the same results (`guard_true_iff`, `guard_false_iff`,
`guard_fail_iff`), hence that `Accepts` is the paper's v/(pg) (`accepts_iff`).
-/
namespace CoreElixir

/-- aσ -/
def GAtom.inst (σ : List Tm) : GAtom → Tm
  | .cst c => .cst c
  | .var i => σ[i]?.getD (.var i)
  | .tup as => .tup fun i => (as i).inst σ
  | .proj i a => .proj (i.inst σ) (a.inst σ)
  | .size a => .size (a.inst σ)

/-- Guards during evaluation: atoms are expressions, and a guard can be a value or `fail`. -/
inductive RG where
  | val (v : Tm)
  | fail
  | isOf (a : Tm) (τ : Test)
  | cmp (o : Cmp) (a b : Tm)
  | and (g h : RG)
  | or (g h : RG)

/-- gσ -/
def Guard.inst (σ : List Tm) : Guard → RG
  | .isOf a τ => .isOf (a.inst σ) τ
  | .cmp o a b => .cmp o (a.inst σ) (b.inst σ)
  | .and g h => .and (g.inst σ) (h.inst σ)
  | .or g h => .or (g.inst σ) (h.inst σ)

abbrev gtrue : Tm := .cst (.atom "true")
abbrev gfalse : Tm := .cst (.atom "false")
def ofB (b : Bool) : Tm := if b then gtrue else gfalse

/-- `GErr g`: g = G[a] where a →* fails in one step. -/
inductive GErr : RG → Prop
  | isOf : Err a ω → GErr (.isOf a τ)
  | cmpL : Err a ω → GErr (.cmp o a b)
  | cmpR : IsVal v → Err b ω → GErr (.cmp o v b)
  | and : GErr g → GErr (.and g h)
  | or : GErr g → GErr (.or g h)

/-- g →_G g' -/
inductive GStep : RG → RG → Prop
  | andT : GStep (.and (.val gtrue) h) h
  | andF : v ≠ gtrue → GStep (.and (.val v) h) (.val gfalse)
  | orT : GStep (.or (.val gtrue) h) (.val gtrue)
  | orF : GStep (.or (.val gfalse) h) h
  | orV : v ≠ gtrue → v ≠ gfalse → GStep (.or (.val v) h) (.val gfalse)
  /-- Eq, NotEq, Lt -/
  | cmpT : IsVal v → IsVal w → o.Holds v w → GStep (.cmp o v w) (.val gtrue)
  | cmpF : IsVal v → IsVal w → ¬ o.Holds v w → GStep (.cmp o v w) (.val gfalse)
  | isOfT : IsVal v → τ.Has v → GStep (.isOf v τ) (.val gtrue)
  | isOfF : IsVal v → ¬ τ.Has v → GStep (.isOf v τ) (.val gfalse)
  /-- Context_g -/
  | andC : GStep g g' → GStep (.and g h) (.and g' h)
  | orC : GStep g g' → GStep (.or g h) (.or g' h)
  /-- Context_a; the rule for deeper contexts follows by Context_g. -/
  | isOfC : Step a a' → GStep (.isOf a τ) (.isOf a' τ)
  | cmpL : Step a a' → GStep (.cmp o a b) (.cmp o a' b)
  | cmpR : IsVal v → Step b b' → GStep (.cmp o v b) (.cmp o v b')
  /-- Context_ω, in any context -/
  | err : GErr g → GStep g .fail
  /-- Context_fail -/
  | andFail : GStep (.and .fail h) .fail
  | orFail : GStep (.or .fail h) .fail

inductive GSteps : RG → RG → Prop
  | refl : GSteps g g
  | head : GStep g g' → GSteps g' g'' → GSteps g g''

theorem GSteps.trans (h : GSteps g g') : GSteps g' g'' → GSteps g g'' := by
  induction h with
  | refl => exact id
  | head s _ ih => exact fun k => .head s (ih k)
theorem Steps.trans (h : Steps a b) : Steps b c → Steps a c := by
  induction h with
  | refl => exact id
  | head s _ ih => exact fun k => .head s (ih k)

/-- Contexts lift sequences of reductions. -/
theorem Steps.map {f : Tm → Tm} (hf : ∀ {a b}, Step a b → Step (f a) (f b)) (h : Steps a b) :
    Steps (f a) (f b) := by
  induction h with
  | refl => exact .refl
  | head s _ ih => exact .head (hf s) ih
theorem Steps.mapG {f : Tm → RG} (hf : ∀ {a b}, Step a b → GStep (f a) (f b)) (h : Steps a b) :
    GSteps (f a) (f b) := by
  induction h with
  | refl => exact .refl
  | head s _ ih => exact .head (hf s) ih
theorem GSteps.map {f : RG → RG} (hf : ∀ {a b}, GStep a b → GStep (f a) (f b)) (h : GSteps a b) :
    GSteps (f a) (f b) := by
  induction h with
  | refl => exact .refl
  | head s _ ih => exact .head (hf s) ih

/-! ### Atoms -/

/-- The components of a tuple reduce from left to right. -/
theorem Steps.tup {n : Nat} {es vs : Fin n → Tm} : ∀ (k : Nat), k ≤ n →
    (∀ i : Fin n, i.val < k → Steps (es i) (vs i) ∧ IsVal (vs i)) →
    Steps (.tup es) (.tup fun i => if i.val < k then vs i else es i)
  | 0, _, _ => by simp only [Nat.not_lt_zero, ite_false]; exact .refl
  | k + 1, hk, h => by
    refine (Steps.tup k (by omega) fun i hi => h i (by omega)).trans ?_
    have key : ∀ {a b}, Steps a b →
        Steps (.tup fun i : Fin n => if i.val < k then vs i else if i.val = k then a else es i)
          (.tup fun i : Fin n => if i.val < k then vs i else if i.val = k then b else es i) := by
      refine Steps.map (f := fun a => .tup fun i : Fin n =>
        if i.val < k then vs i else if i.val = k then a else es i) fun {a b} s => ?_
      have := Step.tup (es := fun i : Fin n => if i.val < k then vs i else
        if i.val = k then a else es i) ⟨k, hk⟩
        (fun j hj => by
          have hj : j.val < k := hj
          simp only [hj, ite_true]; exact (h j (by omega)).2)
        (e' := b) (by simpa using s)
      refine cast (congrArg _ (congrArg Tm.tup (funext fun i => ?_))) this
      simp only [upd, Fin.ext_iff]
      by_cases e : i.val = k
      · simp [e]
      · simp [e]
    have e1 : (fun i : Fin n => if i.val < k then vs i else es i) =
        fun i : Fin n => if i.val < k then vs i else if i.val = k then es ⟨k, hk⟩ else es i := by
      funext i; by_cases e : i.val = k
      · have : i = ⟨k, hk⟩ := Fin.ext e
        subst this; simp
      · simp [e]
    have e2 : (fun i : Fin n => if i.val < k + 1 then vs i else es i) =
        fun i : Fin n => if i.val < k then vs i else if i.val = k then vs ⟨k, hk⟩ else es i := by
      funext i; by_cases e : i.val = k
      · have : i = ⟨k, hk⟩ := Fin.ext e
        subst this; simp
      · by_cases l : i.val < k
        · simp [l, Nat.lt_succ_of_lt l]
        · simp [e, l, show ¬ i.val < k + 1 by omega]
    rw [e1, e2]; exact key (h ⟨k, hk⟩ (Nat.lt_succ_self k)).1

variable {σ : List Tm}

/-- An atom with a value reduces to it. -/
theorem AEval.steps (hσ : ∀ v ∈ σ, IsVal v) (h : AEval σ a v) :
    Steps (a.inst σ) v ∧ IsVal v := by
  induction h with
  | cst => exact ⟨.refl, .cst⟩
  | var h => simp only [GAtom.inst, h, Option.getD_some]; exact ⟨.refl, hσ _ (List.mem_of_getElem? h)⟩
  | @tup n as vs _ ih =>
    refine ⟨?_, .tup fun i => (ih i).2⟩
    have := Steps.tup (es := fun i => (as i).inst σ) (vs := vs) n (Nat.le_refl n) fun i _ => ih i
    simpa [GAtom.inst] using this
  | proj j _ _ ih1 ih2 =>
    refine ⟨((ih1.1.map .projL).trans (ih2.1.map (.projR .cst))).trans
      (.head (.projTup j ih2.2) .refl), ?_⟩
    cases ih2.2 with | tup h => exact h j
  | size _ ih => exact ⟨(ih.1.map .size).trans (.head (.sizeTup ih.2) .refl), .cst⟩

/-- An atom without a value reduces to a failure. -/
theorem AEval.total (hσ : ∀ v ∈ σ, IsVal v) : ∀ (a : GAtom), a.Scoped σ.length →
    (∃ v, AEval σ a v) ∨ ∃ e ω, Steps (a.inst σ) e ∧ Err e ω
  | .cst c, _ => .inl ⟨_, .cst⟩
  | .var i, h => .inl ⟨_, .var (List.getElem?_eq_getElem h)⟩
  | .tup (n := n) as, h => by
    have ih := fun i => AEval.total hσ (as i) (h i)
    by_cases k : ∃ i, ¬ ∃ v, AEval σ (as i) v
    · obtain ⟨i, hi, hj⟩ := first_fin k
      obtain ⟨e, ω, s, he⟩ := (ih i).resolve_left hi
      have hj : ∀ j, j < i → ∃ v, AEval σ (as j) v := fun j l => Classical.not_not.1 (hj j l)
      classical
      let vs : Fin n → Tm := fun j => if l : j < i then Classical.choose (hj j l) else e
      have hvs : ∀ j, j < i → Steps ((as j).inst σ) (vs j) ∧ IsVal (vs j) := fun j l => by
        simp only [vs, l, dite_true]; exact (Classical.choose_spec (hj j l)).steps hσ
      have s1 := Steps.tup (es := fun j => (as j).inst σ) (vs := vs) i.val (Nat.le_of_lt i.isLt) hvs
      have before : ∀ {f : Fin n → Tm}, (∀ j, j < i → f j = vs j) → ∀ j, j < i → IsVal (f j) :=
        fun hf j l => by rw [hf j l]; exact (hvs j l).2
      have s2 : ∀ {a b}, Steps a b →
          Steps (.tup (upd (fun j => if j.val < i.val then vs j else (as j).inst σ) i a))
            (.tup (upd (fun j => if j.val < i.val then vs j else (as j).inst σ) i b)) := by
        refine Steps.map (f := fun a => .tup (upd _ i a)) fun {a b} s => ?_
        have := Step.tup (es := upd (fun j => if j.val < i.val then vs j else (as j).inst σ) i a) i
          (before fun j l => by
            simp only [upd, Fin.ne_of_lt l, ite_false]
            exact ite_eq_left l) (e' := b) (by simpa [upd] using s)
        refine cast (congrArg _ (congrArg Tm.tup (funext fun j => ?_))) this
        simp only [upd]; split <;> rfl
      have e1 : (fun j : Fin n => if j.val < i.val then vs j else (as j).inst σ) =
          upd (fun j => if j.val < i.val then vs j else (as j).inst σ) i ((as i).inst σ) := by
        funext j; simp only [upd]
        by_cases e : j = i
        · subst e; simp
        · simp [e]
      rw [e1] at s1
      refine .inr ⟨_, ω, s1.trans (s2 s), .tup i (before fun j l => ?_) (by simpa [upd] using he)⟩
      simp only [upd, Fin.ne_of_lt l, ite_false]
      exact ite_eq_left l
    · have k : ∀ i, ∃ v, AEval σ (as i) v := fun i => Classical.byContradiction fun h => k ⟨i, h⟩
      exact .inl ⟨_, .tup fun i => Classical.choose_spec (k i)⟩
  | .proj i a, h => by
    rcases AEval.total hσ i h.1 with ⟨v, hv⟩ | ⟨e, ω, s, he⟩
    · obtain ⟨sv, vv⟩ := hv.steps hσ
      rcases AEval.total hσ a h.2 with ⟨w, hw⟩ | ⟨e, ω, s, he⟩
      · obtain ⟨sw, vw⟩ := hw.steps hσ
        have s := (sv.map (Step.projL (e := a.inst σ))).trans (sw.map (.projR vv))
        by_cases k : ∃ (n : Nat) (vs : Fin n → Tm), w = .tup vs
        · obtain ⟨n, vs, rfl⟩ := k
          by_cases r : ∃ j : Fin n, v = .cst (.int (j.val : Int))
          · obtain ⟨j, rfl⟩ := r; exact .inl ⟨_, .proj j hv hw⟩
          · exact .inr ⟨_, _, s, .range vv vw fun j e => r ⟨j, e⟩⟩
        · exact .inr ⟨_, _, s, .notTuple vv vw fun n vs e => k ⟨n, vs, e⟩⟩
      · exact .inr ⟨_, ω, (sv.map (Step.projL (e := a.inst σ))).trans (s.map (.projR vv)),
          .projR vv he⟩
    · exact .inr ⟨.proj e (a.inst σ), ω, s.map (f := fun x => .proj x _) .projL, .projL he⟩
  | .size a, h => by
    rcases AEval.total hσ a h with ⟨v, hv⟩ | ⟨e, ω, s, he⟩
    · obtain ⟨sv, vv⟩ := hv.steps hσ
      by_cases k : ∃ (n : Nat) (vs : Fin n → Tm), v = .tup vs
      · obtain ⟨n, vs, rfl⟩ := k; exact .inl ⟨_, .size hv⟩
      · exact .inr ⟨_, _, sv.map .size, .sizeV vv fun n vs e => k ⟨n, vs, e⟩⟩
    · exact .inr ⟨_, ω, s.map .size, .size he⟩

/-- Evaluation of atoms is the reduction of expressions. -/
theorem atom_iff (hσ : ∀ v ∈ σ, IsVal v) {a v} (h : a.Scoped σ.length) :
    AEval σ a v ↔ Steps (a.inst σ) v ∧ IsVal v := by
  refine ⟨fun k => k.steps hσ, fun k => ?_⟩
  rcases AEval.total hσ a h with ⟨w, hw⟩ | ⟨e, ω, s, he⟩
  · have := Has.unique (r := .value v) (r' := .value w) k (hw.steps hσ)
    simp only [Outcome.value.injEq] at this; rwa [this]
  · exact absurd (Has.unique (r := .value v) (r' := .failure ω) k ⟨e, s, he⟩) (by simp)

/-! ### Guards -/

/-- The result of a guard, by its reductions; `none` is `fail`. It is defined by the outcomes
of the atoms, so it is insensitive to where a failure is raised. -/
inductive Res : RG → Option Tm → Prop
  | val : Res (.val v) (some v)
  | fail : Res .fail none
  | isOf : Steps a v → IsVal v → (b = true ↔ τ.Has v) → Res (.isOf a τ) (some (ofB b))
  | isOfE : Steps a e → Err e ω → Res (.isOf a τ) none
  | cmp : Steps a v → IsVal v → Steps a' w → IsVal w → (b = true ↔ o.Holds v w) →
      Res (.cmp o a a') (some (ofB b))
  | cmpL : Steps a e → Err e ω → Res (.cmp o a a') none
  | cmpR : Steps a v → IsVal v → Steps a' e → Err e ω → Res (.cmp o a a') none
  | andT : Res g (some gtrue) → Res h r → Res (.and g h) r
  | andF : Res g (some v) → v ≠ gtrue → Res (.and g h) (some gfalse)
  | andE : Res g none → Res (.and g h) none
  | orT : Res g (some gtrue) → Res (.or g h) (some gtrue)
  | orF : Res g (some gfalse) → Res h r → Res (.or g h) r
  | orV : Res g (some v) → v ≠ gtrue → v ≠ gfalse → Res (.or g h) (some gfalse)
  | orE : Res g none → Res (.or g h) none

theorem GErr.res (h : GErr g) : Res g none := by
  induction h with
  | isOf h => exact .isOfE .refl h
  | cmpL h => exact .cmpL .refl h
  | cmpR v h => exact .cmpR .refl v .refl h
  | and _ ih => exact .andE ih
  | or _ ih => exact .orE ih

/-- Reductions go backwards along results. -/
theorem GStep.res (s : GStep g g') : ∀ {r}, Res g' r → Res g r := by
  induction s with
  | andT => intro _ k; exact .andT .val k
  | andF h => intro _ k; cases k; exact .andF .val h
  | orT => intro _ k; cases k; exact .orT .val
  | orF => intro _ k; exact .orF .val k
  | orV h h' => intro _ k; cases k; exact .orV .val h h'
  | cmpT v w h => intro _ k; cases k; exact .cmp (b := true) .refl v .refl w (by simpa using h)
  | cmpF v w h => intro _ k; cases k; exact .cmp (b := false) .refl v .refl w (by simpa using h)
  | isOfT v h => intro _ k; cases k; exact .isOf (b := true) .refl v (by simpa using h)
  | isOfF v h => intro _ k; cases k; exact .isOf (b := false) .refl v (by simpa using h)
  | andC _ ih =>
    intro _ k; cases k with
    | andT k k' => exact .andT (ih k) k'
    | andF k h => exact .andF (ih k) h
    | andE k => exact .andE (ih k)
  | orC _ ih =>
    intro _ k; cases k with
    | orT k => exact .orT (ih k)
    | orF k k' => exact .orF (ih k) k'
    | orV k h h' => exact .orV (ih k) h h'
    | orE k => exact .orE (ih k)
  | isOfC s =>
    intro _ k; cases k with
    | isOf s' v h => exact .isOf (.head s s') v h
    | isOfE s' h => exact .isOfE (.head s s') h
  | cmpL s =>
    intro _ k; cases k with
    | cmp s1 v s2 w h => exact .cmp (.head s s1) v s2 w h
    | cmpL s1 h => exact .cmpL (.head s s1) h
    | cmpR s1 v s2 h => exact .cmpR (.head s s1) v s2 h
  | cmpR v0 s =>
    intro _ k; cases k with
    | cmp s1 v s2 w h => exact .cmp s1 v (.head s s2) w h
    | cmpL s1 h => exact .cmpL s1 h
    | cmpR s1 v s2 h => exact .cmpR s1 v (.head s s2) h
  | err h => intro _ k; cases k; exact h.res
  | andFail => intro _ k; cases k; exact .andE .fail
  | orFail => intro _ k; cases k; exact .orE .fail

theorem GSteps.res (s : GSteps g g') : ∀ {r}, Res g' r → Res g r := by
  induction s with
  | refl => exact id
  | head s _ ih => exact fun k => s.res (ih k)

theorem Has.val_unique (h : Steps a v) (hv : IsVal v) (h' : Steps a w) (hw : IsVal w) : v = w := by
  have := Has.unique (r := .value v) (r' := .value w) ⟨h, hv⟩ ⟨h', hw⟩; simpa using this
theorem Has.val_err (h : Steps a v) (hv : IsVal v) (h' : Steps a e) : ¬ Err e ω := fun k => by
  have := Has.unique (r := .value v) (r' := .failure ω) ⟨h, hv⟩ ⟨e, h', k⟩; simp at this

/-- A guard has at most one result. -/
theorem Res.det (h : Res g r) : ∀ {r'}, Res g r' → r = r' := by
  induction h with
  | val | fail => intro _ k; cases k; rfl
  | isOf s v h =>
    intro _ k; cases k with
    | isOf s' v' h' =>
      obtain rfl := Has.val_unique s v s' v'
      rw [Bool.eq_iff_iff.2 (h.trans h'.symm)]
    | isOfE s' h' => exact (Has.val_err s v s' h').elim
  | isOfE s h =>
    intro _ k; cases k with
    | isOf s' v' _ => exact (Has.val_err s' v' s h).elim
    | isOfE => rfl
  | cmp s1 v s2 w h =>
    intro _ k; cases k with
    | cmp s1' v' s2' w' h' =>
      obtain rfl := Has.val_unique s1 v s1' v'
      obtain rfl := Has.val_unique s2 w s2' w'
      rw [Bool.eq_iff_iff.2 (h.trans h'.symm)]
    | cmpL s' h' => exact (Has.val_err s1 v s' h').elim
    | cmpR _ _ s' h' => exact (Has.val_err s2 w s' h').elim
  | cmpL s h =>
    intro _ k; cases k with
    | cmp s1' v' _ _ _ => exact (Has.val_err s1' v' s h).elim
    | cmpL | cmpR => rfl
  | cmpR _ _ s h =>
    intro _ k; cases k with
    | cmp _ _ s2' w' _ => exact (Has.val_err s2' w' s h).elim
    | cmpL | cmpR => rfl
  | andT _ _ ih1 ih2 =>
    intro _ k; cases k with
    | andT _ k => exact ih2 k
    | andF k n => cases ih1 k; exact (n rfl).elim
    | andE k => cases ih1 k
  | andF _ n ih =>
    intro _ k; cases k with
    | andT k _ => cases ih k; exact (n rfl).elim
    | andF => rfl
    | andE k => cases ih k
  | andE _ ih =>
    intro _ k; cases k with
    | andT k _ | andF k _ => cases ih k
    | andE => rfl
  | orT _ ih =>
    intro _ k; cases k with
    | orT => rfl
    | orF k _ => have := ih k; simp at this
    | orV k n _ => cases ih k; exact (n rfl).elim
    | orE k => cases ih k
  | orF _ _ ih1 ih2 =>
    intro _ k; cases k with
    | orT k => have := ih1 k; simp at this
    | orF _ k => exact ih2 k
    | orV k _ n => cases ih1 k; exact (n rfl).elim
    | orE k => cases ih1 k
  | orV _ n n' ih =>
    intro _ k; cases k with
    | orT k => cases ih k; exact (n rfl).elim
    | orF k _ => cases ih k; exact (n' rfl).elim
    | orV => rfl
    | orE k => cases ih k
  | orE _ ih =>
    intro _ k; cases k with
    | orT k | orF k _ | orV k _ _ => cases ih k
    | orE => rfl

/-- A guard with result `b` reduces to it. -/
theorem GEval.steps (hσ : ∀ v ∈ σ, IsVal v) (h : GEval σ g b) :
    GSteps (g.inst σ) (.val (ofB b)) := by
  induction h with
  | @isOf _ _ b _ h e =>
    obtain ⟨s, v⟩ := h.steps hσ
    refine (s.mapG .isOfC).trans (.head ?_ .refl)
    cases b
    · exact .isOfF v (by simpa using e)
    · exact .isOfT v (by simpa using e)
  | @cmp _ _ _ _ b _ h1 h2 e =>
    obtain ⟨s1, v⟩ := h1.steps hσ
    obtain ⟨s2, w⟩ := h2.steps hσ
    refine ((s1.mapG .cmpL).trans (s2.mapG (.cmpR v))).trans (.head ?_ .refl)
    cases b
    · exact .cmpF v w (by simpa using e)
    · exact .cmpT v w (by simpa using e)
  | andT _ _ ih1 ih2 => exact ((ih1.map .andC).trans (.head .andT .refl)).trans ih2
  | andF _ ih => exact (ih.map .andC).trans (.head (.andF (by simp [ofB])) .refl)
  | orT _ ih => exact (ih.map .orC).trans (.head .orT .refl)
  | orF _ _ ih1 ih2 => exact ((ih1.map .orC).trans (.head .orF .refl)).trans ih2

/-- A guard without result reduces to `fail`. -/
theorem GEval.total (hσ : ∀ v ∈ σ, IsVal v) : ∀ (g : Guard), g.Scoped σ.length →
    (∃ b, GEval σ g b) ∨ GSteps (g.inst σ) .fail
  | .isOf a τ, h => by
    classical
    rcases AEval.total hσ a h with ⟨v, hv⟩ | ⟨e, ω, s, he⟩
    · exact .inl ⟨decide (τ.Has v), .isOf hv (by simp)⟩
    · exact .inr ((s.mapG .isOfC).trans (.head (.err (.isOf he)) .refl))
  | .cmp o a b, h => by
    classical
    rcases AEval.total hσ a h.1 with ⟨v, hv⟩ | ⟨e, ω, s, he⟩
    · obtain ⟨sv, vv⟩ := hv.steps hσ
      rcases AEval.total hσ b h.2 with ⟨w, hw⟩ | ⟨e, ω, s, he⟩
      · exact .inl ⟨decide (o.Holds v w), .cmp hv hw (by simp)⟩
      · exact .inr (((sv.mapG .cmpL).trans (s.mapG (.cmpR vv))).trans
          (.head (.err (.cmpR vv he)) .refl))
    · exact .inr ((s.mapG .cmpL).trans (.head (.err (.cmpL he)) .refl))
  | .and g h, c => by
    rcases GEval.total hσ g c.1 with ⟨b, hb⟩ | s
    · cases b
      · exact .inl ⟨_, .andF hb⟩
      · rcases GEval.total hσ h c.2 with ⟨b, hb'⟩ | s
        · exact .inl ⟨_, .andT hb hb'⟩
        · exact .inr ((((hb.steps hσ).map .andC).trans (.head .andT .refl)).trans s)
    · exact .inr ((s.map .andC).trans (.head .andFail .refl))
  | .or g h, c => by
    rcases GEval.total hσ g c.1 with ⟨b, hb⟩ | s
    · cases b
      · rcases GEval.total hσ h c.2 with ⟨b, hb'⟩ | s
        · exact .inl ⟨_, .orF hb hb'⟩
        · exact .inr ((((hb.steps hσ).map .orC).trans (.head .orF .refl)).trans s)
      · exact .inl ⟨_, .orT hb⟩
    · exact .inr ((s.map .orC).trans (.head .orFail .refl))

theorem GEval.iff (hσ : ∀ v ∈ σ, IsVal v) {g : Guard} (c : g.Scoped σ.length) {b : Bool} :
    GEval σ g b ↔ GSteps (g.inst σ) (.val (ofB b)) := by
  refine ⟨fun h => h.steps hσ, fun h => ?_⟩
  have r := h.res .val
  rcases GEval.total hσ g c with ⟨b', hb⟩ | s
  · have := r.det ((hb.steps hσ).res .val)
    cases b <;> cases b' <;> first | exact hb | simp [ofB] at this
  · cases r.det (s.res .fail)

theorem guard_true_iff (hσ : ∀ v ∈ σ, IsVal v) {g : Guard} (c : g.Scoped σ.length) :
    GEval σ g true ↔ GSteps (g.inst σ) (.val gtrue) := GEval.iff hσ c
theorem guard_false_iff (hσ : ∀ v ∈ σ, IsVal v) {g : Guard} (c : g.Scoped σ.length) :
    GEval σ g false ↔ GSteps (g.inst σ) (.val gfalse) := GEval.iff hσ c
theorem guard_fail_iff (hσ : ∀ v ∈ σ, IsVal v) {g : Guard} (c : g.Scoped σ.length) :
    (¬ ∃ b, GEval σ g b) ↔ GSteps (g.inst σ) .fail := by
  refine ⟨fun h => (GEval.total hσ g c).resolve_left h, fun h ⟨b, hb⟩ => ?_⟩
  cases (h.res .fail).det ((hb.steps hσ).res .val)

/-- "Every guard gσ reduces to exactly one of true, false and fail" (App. "Operational
Semantics"). -/
theorem guard_outcome (hσ : ∀ v ∈ σ, IsVal v) {g : Guard} (c : g.Scoped σ.length) :
    ∃ r, (r = .val gtrue ∨ r = .val gfalse ∨ r = .fail) ∧ GSteps (g.inst σ) r ∧
      ∀ r', (r' = .val gtrue ∨ r' = .val gfalse ∨ r' = .fail) → GSteps (g.inst σ) r' → r' = r := by
  have key : ∀ {r r'}, (r = .val gtrue ∨ r = .val gfalse ∨ r = .fail) →
      (r' = .val gtrue ∨ r' = .val gfalse ∨ r' = .fail) →
      GSteps (g.inst σ) r → GSteps (g.inst σ) r' → r' = r := by
    rintro _ _ (rfl | rfl | rfl) (rfl | rfl | rfl) s s' <;> first
      | rfl
      | (have := (s.res .val).det (s'.res .val); simp at this)
      | (have := (s.res .val).det (s'.res .fail); simp at this)
      | (have := (s.res .fail).det (s'.res .val); simp at this)
  rcases GEval.total hσ g c with ⟨b, hb⟩ | s
  · have h : RG.val (ofB b) = .val gtrue ∨ RG.val (ofB b) = .val gfalse ∨ RG.val (ofB b) = .fail := by
      cases b <;> simp [ofB]
    exact ⟨_, h, hb.steps hσ, fun _ h' s' => key h h' (hb.steps hσ) s'⟩
  · exact ⟨_, .inr (.inr rfl), s, fun _ h' s' => key (.inr (.inr rfl)) h' s s'⟩

/-- `Accepts` is v/(pg) = σ as in the paper: v/p = σ and gσ →* true. -/
theorem accepts_iff {v : Tm} (hv : IsVal v) {p : Pat} {g : Guard} (c : g.Scoped p.vars) :
    Accepts v p g σ ↔ p.Match v σ ∧ GSteps (g.inst σ) (.val gtrue) :=
  and_congr_right fun h => guard_true_iff (h.vals hv) (by rwa [h.length])

/-- `substs` is the simultaneous substitution of the captured values: the variable `i` becomes
the `i`-th value, and the variables bound outside the pattern are renumbered. -/
theorem substs_var : ∀ {σ : List Tm} (k i : Nat), (∀ v ∈ σ, Closed v) →
    substs k σ (.var i) = if i < k then .var i else (σ[i - k]?).getD (.var (i - σ.length))
  | [], k, i, _ => by simp [substs]
  | v :: σ, k, i, h => by
    have ih := substs_var (σ := σ) (k + 1) i fun w hw => h w (by simp [hw])
    simp only [substs, ih]
    by_cases l : i < k
    · simp [show i < k + 1 by omega, l, subst]
    · by_cases e : i = k
      · subst e; simp [subst]
      · rw [ite_eq_right (by omega : ¬ i < k + 1), ite_eq_right l]
        obtain ⟨j, rfl⟩ : ∃ j, i = k + 1 + j := ⟨i - (k + 1), by omega⟩
        rw [show k + 1 + j - (k + 1) = j by omega, show k + 1 + j - k = j + 1 by omega,
          List.getElem?_cons_succ, List.length_cons]
        cases hj : σ[j]? with
        | some w =>
          exact subst_closed ((h w (by simp [List.mem_of_getElem? hj])).mono (Nat.zero_le _))
        | none =>
          have := List.getElem?_eq_none_iff.1 hj
          simp only [Option.getD_none, subst]
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          congr 1

end CoreElixir
