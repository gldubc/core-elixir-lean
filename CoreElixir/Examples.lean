import CoreElixir.Subtyping
import CoreElixir.StaticSafety
import CoreElixir.Guards
import CoreElixir.Faithful
import CoreElixir.Inference
import CoreElixir.GuardCompilation
/-! # Sanity checks: the systems type what they should, and reject old counterexamples -/
namespace CoreElixir.Examples
variable {O : Type}

abbrev int (n : Int) : Tm := .cst (.int n)
abbrev tt : Tm := .cst (.atom "true")
/-- Functions with one parameter. -/
abbrev ar (t s : Ty) : Arrow 1 := (fun _ => t, s)
abbrev app1 (f a : Tm) : Tm := .app (n := 1) f fun _ => a
theorem sub_ar {t s : Ty} : Sub O (.arrs [ar t s]) (.arr1 t s) := fun p d m => by
  obtain ⟨R, rfl, h⟩ := mem_arrs.1 m
  rw [mem_arr1]; exact ⟨R, rfl, fun r hr k => h r hr _ List.mem_cons_self fun i => by
    rw [Fin.fin_one_eq_zero i]; exact k⟩
/-- h = λ^{?→?}w.w -/
def h : Tm := .lam [ar .dyn .dyn] (.var 0)
/-- λ^{int→int}x.x -/
def idInt : Tm := .lam [ar .int .int] (.var 0)
/-- λ^{int→int}x.x+1 -/
def succ : Tm := .lam [ar .int .int] (.add (.var 0) (int 1))

theorem h_app (c : Cst) : GradualJ O [] (app1 h (.cst c)) .dyn := by
  refine .appDyn rfl (t := .arrs [ar Ty.dyn.up .dyn]) (ss := fun _ => .cst c)
    (.lamDyn rfl (by simp) (by simp only [List.mem_singleton, forall_eq]; exact .var rfl))
    (fun _ => .cst) ?_
  intro d m
  rw [mem_arrs] at m; obtain ⟨R, rfl, k⟩ := m
  rw [mem]
  refine ⟨R, rfl, fun r hr _ => ?_⟩
  have := k r hr _ List.mem_cons_self fun i => inp_mono (fun d _ => by rw [mem_mat]; simp) _
    (show inp (fun _ => True) (r.1 i) by cases r.1 i <;> trivial)
  exact out_mono (fun _ _ => mem_top) _ this

/-- Static application: ∅ ⊢s succ 3 : int, without ω-rules. -/
example : StaticJ O [] (app1 succ (int 3)) .int := by
  refine .app (ts := fun _ => .int) (.sub (.lam (by simp) ?_ separated_one) sub_ar)
    (fun _ => .sub .cst fun p d m => ?_) fun _ => trivial
  · simp only [List.mem_singleton, forall_eq]
    exact .add (.var rfl) (.sub .cst fun p d m => by simp only [mem] at m ⊢; exact ⟨_, m⟩)
  · simp only [mem] at m ⊢; exact ⟨_, m⟩

theorem succ_strong : GradualJ O [] succ (.sarr .int .int) := by
  refine .lamStar rfl (.sub (.lamDyn rfl (by simp) ?_) (.trans arrsUp_le .and_left)) (.add ?_ ?_)
  · simp only [List.mem_singleton, forall_eq]
    exact .add (.var rfl) (.sub .cst fun p d m => by simp only [mem] at m ⊢; exact ⟨_, m⟩)
  · exact (Weak.var rfl).top
  · exact Weak.cst.top

/-- Strong application to a dynamic argument: ∅ ⊢g succ (h true) : int ∧ ?. -/
example : GradualJ O [] (app1 succ (app1 h tt)) (.and .int .dyn) :=
  .appStar rfl succ_strong (fun _ => h_app _) fun d m => by simp at m

/-- The former counterexample to gradual soundness:
E = (case h(3) (int → λ^{int→int}x.x)) (h(true)). -/
def E : Tm := app1 (.case (n := 1) (app1 h (int 3)) (fun _ => .int) fun _ => idInt) (app1 h tt)

/-- E is typable, with type ?. -/
theorem E_dyn : GradualJ O [] E .dyn := by
  refine .appDyn rfl (t := .and .top .dyn) (.caseStar rfl (h_app _) (fun _ _ => ?_) ?_)
    (fun _ => h_app _) ?_
  · refine .sub (.lamDyn rfl (by simp) ?_) .top
    simp only [List.mem_singleton, forall_eq]; exact .var rfl
  · intro d m; simp at m
  · intro d m; simp at m

theorem E_steps : Steps E tt :=
  .head (.appL (.case (.beta fun _ => .cst))) <|
  .head (.appL (.match_ 0 .cst ⟨3, rfl⟩ fun i hi => absurd hi (by simp))) <|
  .head (.appR 0 .lam (fun j h => absurd h (Nat.not_lt_zero j)) (.beta fun _ => .cst)) <|
  .head (.beta fun i => by rw [Fin.fin_one_eq_zero i]; exact .cst) .refl

/-- With the static-domain condition on (app), E does not have type int. -/
theorem E_not_int : ¬ GradualJ O [] E .int := by
  intro k
  have key : ∀ {e e'}, Steps e e' → Closed e → WeakE O [] e .int →
      Closed e' ∧ WeakE O [] e' .int := by
    intro e e' s; induction s with
    | refl => exact fun c w => ⟨c, w⟩
    | head s _ ih =>
      intro c w
      exact ih (s.closed c) (weakE_iff.2 (subject_reduction (weakE_iff.1 w) rfl c s))
  have cE : Closed E := by simp [E, h, idInt, ClosedAt]
  obtain ⟨_, w⟩ := key E_steps cE k.toWeak.toE
  obtain ⟨g, hg, hle⟩ := Gen.complete (weakE_iff.1 w) .cst trivial
  obtain ⟨d, hd⟩ := hg.ne
  have := (Gen.test .int true hg hd).2 (hle d hd)
  obtain ⟨n, e⟩ := this; cases e

/-- The interface {int→int; ?→?} is not separated (issue S6). -/
example : ¬ Separated O [ar .int .int, ar .dyn .dyn] := by
  intro k
  exact k (ar .dyn .dyn) (by simp) (ar .int .int) (by simp)
    ⟨fun _ => .cst (.int 0), by simp [mem]⟩

/-- `{}` is not below `?`: this is why the empty tuple needs the rule for constants. -/
example : ¬ Sub O (.tup (n := 0) fun i => i.elim0) .dyn := by
  intro k
  have := k false (.tup (n := 0) fun i => i.elim0) (by rw [mem]; exact ⟨_, rfl, fun i => i.elim0⟩)
  simp at this

/-! ### Why Theorems 2.3 and 2.4 use markings (Appendix "Static safety")

F v is typable without ω-rules, but the value that it reduces to does not have its type in ⊢s. -/

def A : Ty := .arr1 .int .int
def pair (t : Ty) : Ty := .tup (n := 2) fun _ => t
def U : Ty := .or (pair A) (pair (.neg A))
def F : Tm := .lam [ar A (pair A), ar (.neg A) (pair (.neg A))] (.tup (n := 2) fun _ => .var 0)
def idBool : Tm := .lam [ar .bool .bool] (.var 0)

theorem F_typed : StaticJ O [] (app1 F idBool) U := by
  have sA : A.Static := ⟨fun _ => trivial, trivial⟩
  refine .app (ts := fun _ => .top) (.sub (.lam (by simp) ?_ ?_) fun p d m => ?_)
    (fun _ => .sub (t := .arrs [ar .bool .bool]) ?_ .top)
    fun _ => ⟨trivial, trivial⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact .tup fun _ => .var rfl
  · refine separated_static fun x hx => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact fun _ => sA
  · obtain ⟨R, rfl, k⟩ := mem_arrs.1 m
    rw [mem]
    refine ⟨R, rfl, fun q hq _ => ?_⟩
    have k1 := k q hq (ar A (pair A)) (by simp)
    have k2 := k q hq (ar (.neg A) (pair (.neg A))) (by simp)
    by_cases h : inp (mem (!p) A) (q.1 0)
    · exact out_mono (fun _ m => mem_or.2 (.inl m)) _ (k1 fun i => by rw [Fin.fin_one_eq_zero i]; exact h)
    · refine out_mono (fun _ m => mem_or.2 (.inr m)) _ (k2 fun i => ?_)
      rw [Fin.fin_one_eq_zero i]
      revert h
      show _ → inp _ (q.1 0)
      cases q.1 0 with
      | inl _ => exact fun h => absurd trivial h
      | inr d =>
        simp only [inp, mem_neg, Bool.not_not]
        rw [mem_static A sA (!p) p]; exact id
  · refine .lam (by simp) ?_ separated_one
    simp only [List.mem_singleton, forall_eq]; exact .var rfl

theorem F_step : Step (app1 F idBool) (.tup (n := 2) fun _ => idBool) := .beta fun _ => .lam

theorem F_result_not_typed : ¬ StaticJ O [] (.tup (n := 2) fun _ => idBool) U := by
  intro h
  obtain ⟨gs, hgs, hle⟩ := SGen.tup_inv (h.toSE rfl) (by
    rw [show (MTm.tup fun _ => embed idBool) = embed (.tup (n := 2) fun _ => idBool) from rfl,
      erase_embed]; exact .tup fun _ => .lam)
  have hg : ∀ i, gs i = .arrs [ar .bool .bool] := fun i => by
    have := hgs i
    simp only [idBool, embed] at this
    generalize gs i = g at this
    cases this; rfl
  -- 3 ↦ true belongs to bool → bool, not to A; the empty relation belongs to both
  let bad : D O := .fn 1 [(fun _ => .inr (.cst (.int 3)), some (.cst (.atom "true")))]
  let ds : Fin 2 → D O := fun i => if i = 0 then .fn 1 [] else bad
  have hbad : mem true (.arrs [ar .bool .bool]) bad := mem_arrs.2 ⟨_, rfl, fun r hr x hx => by
    simp only [List.mem_singleton] at hr hx; subst hr hx
    intro k; have k := k 0; simp only [inp, mem] at k
    obtain ⟨c, e, b⟩ := k; cases e; exact b.elim⟩
  have nA : ¬ mem true A bad := by
    rw [A, mem_arr1]; rintro ⟨R, e, k⟩
    obtain ⟨_, rfl⟩ := D.fn.inj e
    have := k _ (List.mem_singleton.2 rfl) (by simp only [inp, mem]; exact ⟨3, rfl⟩)
    simp only [out, mem] at this; obtain ⟨n, e⟩ := this; cases e
  have yA : ∀ p, mem (O := O) p A (.fn 1 []) := fun p => by simp [A, mem]
  have := hle true (.tup ds) (by
    rw [mem]; refine ⟨ds, rfl, fun i => ?_⟩
    rw [hg]; simp only [ds]; split
    · exact mem_arrs.2 ⟨[], rfl, by simp⟩
    · exact hbad)
  simp only [U, mem_or, pair, mem] at this
  rcases this with ⟨ds', e, k⟩ | ⟨ds', e, k⟩ <;> cases e
  · exact nA (k 1)
  · exact k 0 (yA _)

/-- With the marking it does: Theorem 2.3 applied to F v. -/
example : (∃ v, Steps (app1 F idBool) v ∧ IsVal v ∧ ValTy O false v U) ∨
    Diverges (app1 F idBool) :=
  static_soundness (by simp [F, idBool, ClosedAt]) F_typed

/-- An out-of-range projection is typable with ω-rules, and fails. -/
theorem proj_om : StaticOmJ O [] (.proj (int 5) (.tup (n := 1) fun _ => tt)) .bool :=
  .sub (.projOm (n := 0) (ts := fun _ => .bool) rfl
    (.sub .cst fun p d m => by simp only [mem] at m ⊢; exact ⟨_, m⟩)
    (.tup fun _ => .sub .cst fun p d m => by
      simp only [mem] at m ⊢; exact ⟨_, m, .inl rfl⟩))
    fun p d m => by obtain ⟨t, ht, m⟩ := mem_bigOr.1 m
                    obtain ⟨_, _, rfl⟩ := List.mem_map.1 ht; exact m
example : Err (.proj (int 5) (.tup (n := 1) fun _ => tt)) .outOfRange :=
  .range .cst (.tup fun _ => .cst) fun j h => by
    simp only [Tm.cst.injEq, Cst.int.injEq] at h; omega
/-- Without ω-rules it has no type. -/
example (t : Ty) : ¬ StaticJ O [] (.proj (int 5) (.tup (n := 1) fun _ => tt)) t := fun h => by
  have := static_failures (h.toSE rfl) rfl (ω := .outOfRange) (by
    rw [erase_embed]
    exact .range .cst (.tup fun _ => .cst) fun j h => by
      simp only [Tm.cst.injEq, Cst.int.injEq] at h; omega)
  cases this.1

/-! ### Outcomes and applications -/

/-- 4 is the only outcome of succ 3. -/
example {r} (k : Has (app1 succ (int 3)) r) : r = .value (int 4) :=
  k.unique (r' := .value (int 4)) ⟨.head (.beta fun _ => .cst) (.head .plus .refl), .cst⟩

/-- `gradual_functions` for a function that is itself computed: (case 3 (int → succ)) returns
succ, and every application of succ to a closed e' : int is described by int. -/
example {e' r} (c' : Closed e') (h' : GradualJ O [] e' .int) (k : Has (app1 succ e') r) :
    Described O .int r := by
  have hs : GradualJ O [] succ (.arr1 .int .int) :=
    .sub succ_strong fun p d m => by
      rw [mem_arr1]; rw [mem] at m
      obtain ⟨R, rfl, k⟩ := m
      exact ⟨R, rfl, fun r hr => (k r hr).1⟩
  refine gradual_functions (e := .case (n := 1) (int 3) (fun _ => .int) fun _ => succ)
    (ts := fun _ => .int) (by simp [succ, ClosedAt]) (fun _ => c') ?_
    (.head (.match_ 0 .cst ⟨_, rfl⟩ fun i h => absurd h (Nat.not_lt_zero i)) .refl) (fun _ => h') k
  refine .case .cst (fun _ _ => hs) fun p d m => ?_
  simp only [mem] at m
  exact mem_bigOr.2 ⟨.int, by simp [Test.ty], by simp only [mem]; exact ⟨_, m⟩⟩

/-! ### Patterns and guards (Section 3) -/

def pairT (a b : Tm) : Tm := .tup (n := 2) fun i => if i = 0 then a else b

/-- (size x = 2) or (x ? int): it fails on an integer, although its second part holds. -/
def gSize : Guard := .or (.cmp .eq (.size (.var 0)) (.cst (.int 2))) (.isOf (.var 0) .int)

example : GSteps (gSize.inst [int 7]) .fail := by
  refine (guard_fail_iff (by simp; exact .cst) (by simp [gSize, Guard.Scoped, GAtom.Scoped])).1 ?_
  rintro ⟨b, h⟩
  have no : ∀ {v}, ¬ AEval [int 7] (.size (.var 0)) v := fun h => by
    cases h with | size h => cases h with | var h => simp at h
  cases h with
  | orT h | orF h _ => cases h with | cmp h _ _ => exact no h

example : GEval [pairT (int 1) (int 2)] gSize true :=
  .orT (.cmp (.size (.var rfl)) .cst (by simp [Cmp.Holds, VEq]))

/-- test2 of the appendix, x when x.1 ? int or x.0 = :int → x.1; x when x.0 ? bool → x.0: on
{true} the first guard errors, and the second clause returns true. -/
def test2 (e : Tm) : Tm := .gcase (n := 2) e (fun _ => .var)
  (fun i => if i = 0 then
      .or (.isOf (.proj (.cst (.int 1)) (.var 0)) .int)
        (.cmp .eq (.proj (.cst (.int 0)) (.var 0)) (.cst (.atom "int")))
    else .isOf (.proj (.cst (.int 0)) (.var 0)) .bool)
  (fun i => if i = 0 then .proj (int 1) (.var 0) else .proj (int 0) (.var 0))

example : Has (test2 (.tup (n := 1) fun _ => tt)) (.value tt) := by
  have v : IsVal (.tup (n := 1) fun _ => tt) := .tup fun _ => .cst
  refine ⟨.head (.gmatch (σ := [.tup (n := 1) fun _ => tt]) 1 v ⟨rfl, ?_⟩ ?_)
    (.head (.projTup (n := 1) 0 v) .refl), .cst⟩
  · refine .isOf (v := tt) (.proj (n := 1) (vs := fun _ => tt) 0 .cst (.var rfl)) ?_
    simp only [true_iff]; exact ⟨_, rfl, .inl rfl⟩
  · intro i hi σ' ⟨hm, h⟩
    obtain rfl : i = 0 := Fin.ext (by have : i.val < 1 := hi; simp; omega)
    simp only [Pat.Match] at hm; subst hm
    have no : ∀ {v}, ¬ AEval [.tup (n := 1) fun _ => tt] (.proj (.cst (.int 1)) (.var 0)) v := by
      intro v h
      generalize ha : GAtom.proj _ _ = a at h
      cases h with
      | proj j h1 h2 =>
        simp only [GAtom.proj.injEq] at ha; obtain ⟨rfl, rfl⟩ := ha
        cases h2 with
        | var h2 =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h2; cases h2
          generalize hc : Tm.cst _ = c at h1
          cases h1; simp only [Tm.cst.injEq, Cst.int.injEq] at hc
          have := j.isLt; omega
      | _ => cases ha
    simp only [ite_true] at h
    cases h with
    | orT h | orF h _ => cases h with | isOf h _ => exact no h

/-- Variables are numbered from left to right: case {1, 2} ({x, y} → y) returns 2. -/
example : Has (.gcase (n := 1) (pairT (int 1) (int 2)) (fun _ => .tup (n := 2) fun _ => .var)
    (fun _ => .isOf (.var 0) .int) fun _ => .var 1) (.value (int 2)) := by
  refine ⟨.head (.gmatch (σ := [int 1, int 2]) 0 (.tup fun i => ?_) ⟨?_, ?_⟩
    fun i h => absurd h (Nat.not_lt_zero i)) .refl, .cst⟩
  · split <;> exact .cst
  · exact ⟨_, fun i => [if i = 0 then int 1 else int 2], rfl, fun _ => rfl, rfl⟩
  · exact .isOf (.var rfl) (by simp only [true_iff]; exact ⟨1, rfl⟩)

/-- Integers are below atoms, and tuples are ordered by size first. -/
example : TermLt (int 5) tt := .rank (by simp [rank])
example : TermLt (.tup (n := 1) fun _ => int 9) (pairT (int 1) (int 2)) := .tupLen (by omega)
/-- Programs do not observe interfaces. -/
example : Cmp.eq.Holds idInt h := rfl

/-- `size` is typed in the static system on tuples only. -/
example : StaticJ O [] (.size (pairT (int 1) tt)) .int :=
  .size (.sub (.tup (ts := fun _ => .top) fun i => by
    split <;> exact .sub .cst .top) fun p d m => by
      simp only [mem] at m ⊢; obtain ⟨ds, rfl, _⟩ := m; exact ⟨_, ds, rfl⟩)
example (t : Ty) : ¬ StaticOmJ O [] (.size (int 1)) t := fun h => by
  have := static_failures (h.toSE rfl) rfl (ω := .badSize)
    (by rw [erase_embed]; exact .sizeV .cst fun n vs h => by cases h)
  simp at this

/-! ### Guard analysis -/

/-- case x (y when y ? int → y + 1; y when y ? atom → 0) -/
def classify : Tm := .lam [ar (.or .int .atom) .int] (.gcase (n := 2) (.var 0) (fun _ => .var)
  (fun i => .isOf (.var 0) (if i = 0 then .int else .atom))
  (fun i => if i = 0 then .add (.var 0) (int 1) else int 0))

/-- The two clauses are exact: rule (var) for the first, and rule (true) for the second, which is
analyzed under the residual type (int ∨ atom) ∖ int. So rule (case) applies, without ω. -/
theorem classify_typed : StaticJ O [] classify (.arrs [ar (.or .int .atom) .int]) := by
  let t : Ty := .or .int .atom
  let A0 : List (Ty × Bool) :=
    [(.and t.up (acc .var (updEnv O .var (tyEnv O t .var) 0 .int)), true)]
  let r : Ty := .diff t (sureTy A0)
  let A1 : List (Ty × Bool) := [(.and r.up (acc .var (tyEnv O r .var)), true)]
  have h0 : ∀ q (d : D O), mem q (acc .var (updEnv O .var (tyEnv O t .var) 0 .int)) d ↔
      mem q t d ∧ mem q .int d := by
    intro q d; simp [updEnv, tyEnv, envOf, acc]
  have hr : ∀ q (d : D O), mem q r d → mem q .atom d := by
    intro q d m
    simp only [r, A0, sureTy, mem_diff, mem_bigOr] at m
    rcases mem_or.1 m.1 with h | h
    · refine (m.2 ⟨_, List.mem_map_of_mem (List.mem_filter.2 ⟨List.mem_singleton.2 rfl, rfl⟩),
        mem_and.2 ⟨?_, ?_⟩⟩).elim
      · rw [Ty.up, mem_mat]; exact mem_or.2 (.inl (by simpa only [mem] using h))
      · exact (h0 _ d).2 ⟨mem_or.2 (.inl (by simpa only [mem] using h)), by simpa only [mem] using h⟩
    · exact h
  refine .lam (by simp) (fun x hx => ?_) ?_
  · obtain rfl := List.mem_singleton.1 hx
    refine .gcase (t := t) (B := fun i => if i = 0 then A0 else A1) (.var rfl) (fun i => ?_)
      (fun i x hx _ => ?_) ?_
    · match i with
      | 0 =>
        refine .accept (S := [_]) (by simp) (.var rfl (fun h => ?_) fun h => ?_)
        · have := h true (.cst (.atom "a")) (by
            show mem true (.and t _) _
            simp [t, mem, acc])
          simp [Test.ty, mem] at this
        · exact mem_bot (h.1 true (.cst (.int 0)) (by
            show mem true (.and (.and t _) .int) _
            simp [t, mem, acc]))
      | 1 =>
        refine .accept (S := [_]) (by simp) (.true_ (.sub (.var rfl) fun q d m => ?_))
        exact hr q d (mem_and.1 m).1
    · match i with
      | 0 =>
        simp only [ite_true, A0, List.mem_singleton] at hx; subst hx
        refine .add (.sub (.var rfl) fun q d m => ?_) (.sub .cst fun q d m => ?_)
        · exact ((h0 q d).1 (mem_and.1 (mem_and.1 m).1).2).2
        · simp only [mem] at m ⊢; exact ⟨_, m⟩
      | 1 =>
        refine .sub .cst fun q d m => ?_
        simp only [mem] at m ⊢; exact ⟨_, m⟩
    · intro q d m
      have hs : ∀ {x : Ty} {d : D O}, mem q x d → mem q (sureTy [(x, true)]) d := fun m => by
        simpa [sureTy] using m
      have up : ∀ {x : Ty}, mem q x d → mem q x.up d := fun {x} m => by
        rw [Ty.up, mem_mat]; cases q
        · exact mem_le _ _ m
        · exact m
      simp only [unionAll, mem_bigOr, List.mem_map]
      by_cases c : mem q (sureTy A0) d
      · exact ⟨_, ⟨0, List.mem_finRange 0, rfl⟩, c⟩
      · have mr : mem q r d := mem_diff.2 ⟨m, fun k => c (by
          have st : ∀ p, mem p (sureTy A0) d ↔ mem p .int d := fun p => by
            simp only [sureTy, A0]
            simp [h0, Ty.up, mem_mat, t]
            simp only [mem]
            exact ⟨fun h => h.2.2, fun h => ⟨.inl h, .inl h, h⟩⟩
          exact (st q).2 (by simpa only [mem] using (st _).1 k))⟩
        refine ⟨_, ⟨1, List.mem_finRange 1, rfl⟩, hs (mem_and.2 ⟨up mr, ?_⟩)⟩
        simpa [acc, tyEnv, envOf] using mr
  · exact separated_one

/-- By the soundness theorem, its application to an atom returns an integer or diverges. -/
example : (∃ v, Steps (app1 classify tt) v ∧ IsVal v ∧ ValTy O false v .int) ∨
    Diverges (app1 classify tt) :=
  static_soundness (by
      refine ⟨⟨Nat.one_pos, fun i => ⟨Nat.one_pos, ?_⟩⟩, fun _ => trivial⟩
      show ClosedAt _ (if i = 0 then _ else _)
      split
      · exact ⟨Nat.succ_pos _, trivial⟩
      · trivial)
    (.app (ts := fun _ => .or .int .atom) (.sub classify_typed sub_ar)
      (fun _ => .sub .cst fun p d m => by simp only [mem] at m ⊢; exact .inr ⟨_, m⟩)
      fun _ => ⟨trivial, trivial⟩)

/-- Projections depend on the whole type: π₀ of {int, int} ∨ {atom, 𝟘} is int. -/
example (q : Bool) (d : D O) : mem q (projTy O (n := 2) 0 (.or (.tup (n := 2) fun _ => .int)
    (.tup (n := 2) fun i => if i = 0 then .atom else .bot))) d ↔ mem q .int d := by
  rw [mem_projTy]
  constructor
  · rintro ⟨ds, rfl, m⟩
    simp only [mem] at m
    rcases m with ⟨ds', e, m⟩ | ⟨ds', e, m⟩ <;> cases e
    · simpa only [mem] using m 0
    · exact (mem_bot (m 1)).elim
  · intro m
    refine ⟨fun _ => d, rfl, ?_⟩
    simp only [mem] at m ⊢
    exact .inl ⟨_, rfl, fun _ => m⟩

/-- 1 <type 2 does not hold, but int <type atom does. -/
example : TyLt O .int .atom := by
  have na : ¬ FinAtoms O .atom := by
    rintro ⟨l, h⟩
    have key : ∀ l : List String, ∃ s : String, s ∉ l := fun l => by
      refine ⟨String.ofList (List.replicate ((l.map String.length).sum + 1) 'a'), fun h => ?_⟩
      have : ∀ (l : List String) s, s ∈ l → s.length ≤ (l.map String.length).sum := by
        intro l; induction l with
        | nil => simp
        | cons a l ih =>
          intro s hs
          rcases List.mem_cons.1 hs with rfl | hs
          · simp
          · have := ih s hs; simp; omega
      have := this l _ h
      simp at this
      omega
    obtain ⟨s, hs⟩ := key l
    exact hs (h s (by simp [HasAtom, mem]))
  refine ⟨_, _, ⟨.int (n := 0) (by simp [mem]), ?_⟩, ⟨.atomTok na, ?_⟩, ?_⟩
  · intro d m; simp only [mem] at m; obtain ⟨n, rfl⟩ := m; exact Nat.le_refl _
  · intro d m; simp only [mem] at m; obtain ⟨n, rfl⟩ := m; exact Nat.le_refl _
  · simp [Bound.lt, Bound.comp]
example : ¬ TyLt O (.cst (.int 1)) (.cst (.int 2)) := fun ⟨b, b', h, h', l⟩ => by
  have h1 := h.1; have h2 := h'.1
  have k1 := h'.2 (.cst (.int 2)) (by simp [mem])
  have k2 : b.comp = 0 := by
    cases h1 <;> simp_all [mem, HasAtom, FinAtoms, HasTup, BddTup, Bound.comp]
  cases b <;> cases b' <;> simp_all [Bound.lt, Bound.comp, comp]

/-! ### Subtyping of functions (Section 4) -/

/-- A weak arrow is not strong, unless its domain is 𝟙. -/
example : ¬ Sub O (.arr1 .int .int) (.sarr .int .int) := fun h => by
  have := h true (.fn 1 [(fun _ => .inr (.cst (.atom "a")), some (.cst (.atom "a")))])
    (by simp [mem, inp])
  simp [mem, out] at this
example : Sub O (.arr1 .top .int) (.sarr .int .int) := by
  intro p d m
  rw [mem_arr1] at m; simp only [mem] at m ⊢
  obtain ⟨R, rfl, h⟩ := m
  have k : ∀ q ∈ R, out (fun d => ∃ n, d = .cst (.int n)) q.2 := fun q hq => h q hq (by
    cases q.1 0 with
    | inl => trivial
    | inr => exact mem_top)
  exact ⟨R, rfl, fun q hq => ⟨fun _ => k q hq, .inr (k q hq)⟩⟩

/-- The two conditions of the corollary on one strong target that the domain does not give. -/
example : Sub O (.and (.arr1 .top .atom) (.sarr .int .bool)) (.sarr .atom .bool) :=
  (one_strong (t := .top) (s := .atom) (a := .atom) (b := .bool) (c := .int) (d := .bool)
    ⟨trivial, trivial⟩ trivial trivial trivial trivial trivial).2
    ⟨fun _ _ _ => mem_or.2 (.inl mem_top), fun _ _ h => (mem_and.1 h).2, .inl .refl⟩

/-- Φ'₂ on (int, int) → int ≤ (int, 𝟘) → bool: true without ℧, false with it. -/
example : PhiTy Empty [(fun _ => .int, .int)]
    (fun i : Fin 2 => (beta Empty, if i = 0 then .int else .bot)) (false, .neg .bool) := by
  have b : beta Empty = true := by classical unfold beta; exact decide_eq_true fun ⟨e⟩ => e.elim
  refine ⟨.inl ⟨1, b, fun _ _ h => h⟩, fun j => .inl ⟨1, ?_, ?_⟩⟩
  · simp only [upd]; split
    · rfl
    · exact b
  · simp only [upd]; split
    · intro p d m; subst j; exact (mem_diff.1 m).1
    · exact fun _ _ h => h
example : ¬ PhiTy Unit [(fun _ => .int, .int)]
    (fun i : Fin 2 => (beta Unit, if i = 0 then .int else .bot)) (false, .neg .bool) := by
  have b : beta Unit = false := by
    classical unfold beta; exact decide_eq_false fun h => h ⟨()⟩
  rintro ⟨⟨_, e, _⟩ | ⟨_, h⟩, _⟩
  · rw [b] at e; cases e
  · refine mem_bot (h true (.cst (.int 0)) (mem_and.2 ⟨?_, ?_⟩))
    · simp [mem, Cst.isBool]
    · exact ⟨0, rfl⟩

/-- ⋀P ≤ (int, 𝟘) → bool on the types themselves: the two models differ (Remark "two models"). -/
example : Sub Empty (.arr (fun _ : Fin 2 => .int) .int)
    (.arr (fun i : Fin 2 => if i = 0 then .int else .bot) .bool) :=
  .trans (s := .funN 2) (fun p d m => by simp only [mem] at m ⊢; obtain ⟨R, e, _⟩ := m; exact ⟨R, e⟩)
    (empty_dom_simple (n := 2) 1 rfl).2

/-! ### Functions with several parameters (Section 4) -/

/-- λ^{(int,int)→int}(x, y).x + y -/
def add2 : Tm := .lam [((fun _ : Fin 2 => Ty.int), Ty.int)] (.add (.var 0) (.var 1))
def args (a b : Tm) : Fin 2 → Tm := fun i => if i = 0 then a else b

theorem sub_one {n : Nat} {ts : Fin n → Ty} {s : Ty} : Sub O (.arrs [(ts, s)]) (.arr ts s) :=
  fun p d m => by
    obtain ⟨R, rfl, h⟩ := mem_arrs.1 m
    rw [mem]; exact ⟨R, rfl, fun r hr => h r hr _ List.mem_cons_self⟩

theorem add2_typed : StaticJ O [] add2 (.arr (fun _ : Fin 2 => .int) .int) :=
  .sub (.lam (by simp) (by
    simp only [List.mem_singleton, forall_eq]; exact .add (.var rfl) (.var rfl)) separated_one)
    sub_one

/-- add2(1, 2) : int, and it returns 3. -/
example : StaticJ O [] (.app add2 (args (int 1) (int 2))) .int :=
  .app add2_typed (fun i => by
    unfold args; split <;>
      exact .sub .cst fun p d m => by simp only [mem] at m ⊢; exact ⟨_, m⟩) fun _ => trivial
example : Has (.app add2 (args (int 1) (int 2))) (.value (int 3)) :=
  ⟨.head (.beta fun i => by unfold args; split <;> exact .cst) (.head .plus .refl), .cst⟩

/-- [App_ω]: a function of two parameters fails on one argument, and this has no static type. -/
theorem add2_arity : Err (app1 add2 (int 1)) .badFunction :=
  .app .lam (fun _ => .cst) fun I e h => by cases h
example (t : Ty) : ¬ StaticOmJ O [] (app1 add2 (int 1)) t := fun h => by
  have := static_failures (h.toSE rfl) rfl (ω := .badFunction) (by rw [erase_embed]; exact add2_arity)
  simp at this

/-- `is_function(f, 1)` fails on add2, and `is_function(f, 2)` succeeds. -/
example : Has (.case (n := 2) add2 (fun i => if i = 0 then .funN 1 else .funN 2)
    fun i => int i.val) (.value (int 1)) :=
  ⟨.head (.match_ 1 .lam ⟨_, _, rfl⟩ fun i hi => by
    obtain rfl : i = 0 := Fin.ext (by have : i.val < 1 := hi; simp; omega)
    rintro ⟨I, e, h⟩; cases h) .refl, .cst⟩

/-- `curry` of the introduction, a function on functions of two or three parameters:
λf. case f (function_2 → λa.λb.f(a, b); function_3 → λa.λb.λc.f(a, b, c)). -/
def curry : Tm := .lam [ar .dyn .top] (.case (n := 2) (.var 0)
  (fun i => if i = 0 then .funN 2 else .funN 3)
  fun i => if i = 0 then
      .lam [ar .dyn .top] (.lam [ar .dyn .top] (.app (n := 2) (.var 2) fun j => .var (1 - j)))
    else .lam [ar .dyn .top] (.lam [ar .dyn .top] (.lam [ar .dyn .top]
      (.app (n := 3) (.var 3) fun j => .var (2 - j)))))

theorem lam_top {Γ e} (h : GradualJ O (.dyn :: Γ) e .top) :
    GradualJ O Γ (.lam [ar .dyn .top] e) .top :=
  .sub (.lamDyn rfl (by simp) (by simp only [List.mem_singleton, forall_eq]; exact h)) .top

/-- It is typable, without strong arrows. -/
example : GradualJ O [] curry (arrsUp [ar .dyn .top]) := by
  refine .lamDyn rfl (by simp) ?_
  simp only [List.mem_singleton, forall_eq]
  refine .sub (.caseStar (s := .top) rfl (.var (t := .dyn) rfl) (fun i _ => ?_)
    fun d m => by simp at m) .top
  split
  · refine lam_top (lam_top (.sub (.appDyn (ss := fun _ => .dyn) rfl (.var (t := .dyn) rfl)
      (fun j => .var ?_) fun d m => by simp at m) .top))
    match j with | 0 | 1 => rfl
  · refine lam_top (lam_top (lam_top (.sub (.appDyn (ss := fun _ => .dyn) rfl
      (.var (t := .dyn) rfl) (fun j => .var ?_) fun d m => by simp at m) .top)))
    match j with | 0 | 1 | 2 => rfl

/-- curry(add2)(1)(2) returns 3. -/
example : Has (app1 (app1 (app1 curry add2) (int 1)) (int 2)) (.value (int 3)) :=
  ⟨.head (.appL (.appL (.beta fun _ => .lam))) <|
   .head (.appL (.appL (.match_ 0 .lam ⟨_, _, rfl⟩ fun i h => absurd h (Nat.not_lt_zero i)))) <|
   .head (.appL (.beta fun _ => .cst)) <|
   .head (.beta fun _ => .cst) <|
   .head (.beta fun i => match i with | 0 | 1 => .cst) <|
   .head .plus .refl, .cst⟩

/-- Separation compares whole argument lists. The second components ? and int would not be
separated alone, but the first components int and atom are disjoint. -/
example : Separated O [((fun i : Fin 2 => if i = 0 then Ty.int else .dyn), Ty.dyn),
    ((fun i : Fin 2 => if i = 0 then Ty.atom else .int), Ty.int)] := by
  have dis : ∀ {p q : Bool} {d : D O}, mem p .int d → mem q .atom d → False := fun h k => by
    simp only [mem] at h k; obtain ⟨_, rfl⟩ := h; obtain ⟨_, e⟩ := k; cases e
  have st : ∀ {p : Bool} {t : Ty} {d : D O}, t.Static → mem p t d → mem true t d :=
    fun {p t d} s m => by rwa [mem_static t s true p]
  intro x hx y hy ⟨ds, ⟨m1, m2⟩, m3⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact m2 m3
  · exact dis (m1 0) (m3 0)
  · exact dis (m3 0) (m1 0)
  · exact m2 m3
/-- With the same first component, they are not. -/
example : ¬ Separated O [((fun i : Fin 2 => if i = 0 then Ty.int else .dyn), Ty.dyn),
    ((fun _ : Fin 2 => Ty.int), Ty.int)] := fun k =>
  k _ List.mem_cons_self _ (List.mem_cons_of_mem _ List.mem_cons_self)
    ⟨fun _ => .cst (.int 0), ⟨fun i => by dsimp only; split <;> simp [mem],
      fun h => by simpa using h 1⟩, fun _ => by simp [mem]⟩

/-! ### Inference (Section 5) -/

/-- λ(x when x ? int or x ? bool → x), without interface -/
def idIB : Tm := .lam (n := 1) [] (body (n := 1) (fun _ => .var) (fun _ => gIB) fun _ => .var 0)

/-- The accepted types of its clause are int and bool. -/
theorem idIB_accepted : ∃ T₁ T₂ b₁ b₂, Accepted O .top .var gIB [(T₁, b₁), (T₂, b₂)] ∧
    (∀ q (d : D O), mem q T₁ d ↔ mem q .int d) ∧ ∀ q (d : D O), mem q T₂ d ↔ mem q .bool d := by
  have dis : ∀ {q q' : Bool} {d : D O}, mem q .bool d → ¬ mem q' .int d := by
    intro q q' d h k
    simp only [mem] at h k; obtain ⟨c, rfl, b⟩ := h; obtain ⟨n, e⟩ := k; cases e; exact b
  refine ⟨_, _, _, _, .accept (S := [(_, _), (_, _)]) (by simp)
    (.or (by simp) (.var (τ := .int) rfl ?_ ?_) rfl (.var (τ := .bool) rfl ?_ ?_)), ?_, ?_⟩
  · intro h; have := h true (.cst (.atom "a")) (by simp [acc])
    simp [Test.ty, mem] at this
  · intro h; exact mem_bot (h.1 true (.cst (.int 0)) (by simp [acc, Test.ty, mem]))
  · intro h; have := h true (.cst (.atom "a")) (by
      simp [acc, updEnv, tyEnv, envOf, Test.ty, Ty.up, mem_mat, mem])
    simp [Test.ty, mem, Cst.isBool] at this
  · intro h; exact mem_bot (h.1 true (.cst (.atom "true")) (by
      simp [acc, updEnv, tyEnv, envOf, Test.ty, Ty.up, mem_mat, mem, Cst.isBool]))
  · intro q d; simp [acc, updEnv, tyEnv, envOf, Test.ty, Ty.up, mem_mat]
  · intro q d
    simp only [acc, updEnv, tyEnv, envOf, Test.ty, Ty.up, mem_mat, mem_and, mem_top, true_and,
      List.set_cons_zero, List.getElem?_cons_zero, Option.getD_some, mem_diff,
      mem_bigOr]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp_all
    · have := dis (q' := true) h; have := dis (q' := !q) h; simp_all [mem_mat]

/-- The example of Section 5: the inferred type is (int → int) ∧ (bool → bool), in ⊢s. -/
theorem idIB_inferred : ∃ e', Infer O false false [] idIB e'
    (.and (.arr1 .int .int) (.arr1 .bool .bool)) := by
  obtain ⟨T₁, T₂, b₁, b₂, a, h1, h2⟩ := idIB_accepted (O := O)
  have prem : ∀ {T t : Ty}, t = .int ∨ t = .bool → (∀ q (d : D O), mem q T d ↔ mem q t d) →
      StaticJ O [T] (body (n := 1) (fun _ => .var) (fun _ => gIB) fun _ => .var 0) t := by
    intro T t ht h
    obtain ⟨A, a, k, up⟩ := gIB_exact (T := T) (by
      rcases ht with rfl | rfl
      · exact .inl fun q d => (h q d).1
      · exact .inr fun q d => (h q d).1)
    refine .gcase (.var rfl) a (fun i x hx _ => .sub (.var rfl) fun q d m => ?_) k
    have := up i x hx q d (mem_and.1 m).1
    rw [Ty.up, mem_mat, h] at this
    have hs : t.Static := by rcases ht with rfl | rfl <;> trivial
    rwa [mem_static t hs q true]
  refine ⟨_, .sub (.infer (t₀ := .top) (B := fun _ => [(T₁, b₁), (T₂, b₂)]) [(T₁, .int), (T₂, .bool)]
    ⟨trivial, trivial⟩ (fun i => by rw [Fin.fin_one_eq_zero i]; exact a) ⟨?_, ?_⟩ (fun _ => rfl) ?_)
    fun q d m => ?_⟩
  · intro x hx; refine ⟨0, ?_⟩; simp at hx ⊢; rcases hx with rfl | rfl <;> simp
  · intro i y hy _; simp at hy ⊢; rcases hy with rfl | rfl <;> simp
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact (prem (.inl rfl) h1).infer
    · exact (prem (.inr rfl) h2).infer
  · obtain ⟨R, rfl, k⟩ := mem_arrows1.1 m
    refine mem_and.2 ⟨mem_arr1.2 ⟨R, rfl, fun r hr i => k r hr (T₁, .int) (by simp) ?_⟩,
      mem_arr1.2 ⟨R, rfl, fun r hr i => k r hr (T₂, .bool) (by simp) ?_⟩⟩
    · exact inp_mono (fun d => (h1 _ d).2) _ i
    · exact inp_mono (fun d => (h2 _ d).2) _ i

/-! ### Guard compilation (Section 6) -/

abbrev x0 : Sel := .var 0
/-- not(tuple_size(x) == 0) is size(x) != 0. -/
example : (EGuard.not (.cmp .eq (.tupleSize x0) (.cst (.int 0)))).T =
    .cmp .neq (.size (.var 0)) (.cst (.int 0)) := rfl
/-- not(is_function(x) or is_tuple(x)) is (x ? ¬function) and (x ? ¬tuple). -/
example : (EGuard.not (.or (.check .isFunction x0) (.check .isTuple x0))).T =
    .and (.isOf (.var 0) (.neg .func)) (.isOf (.var 0) (.neg .tupTop)) := rfl
/-- x >= y is (y < x) or (x = y). -/
example : (EGuard.cmp .ge x0 (.var 1)).T =
    .or (.cmp .lt (.var 1) (.var 0)) (.cmp .eq (.var 0) (.var 1)) := rfl

/-- elem(x, 0) or is_tuple(x) -/
def gBare : EGuard := .or (.sel (.elem x0 (.cst (.int 0)))) (.check .isTuple x0)
/-- It fails on {1}, whose first component is not a Boolean, and so does its compilation. -/
theorem gBare_fails : gBare.Fails [.tup (n := 1) fun _ => int 1] := by
  have no : ∀ {v}, SEval [.tup (n := 1) fun _ => int 1] (.elem x0 (.cst (.int 0))) v → v = int 1 := by
    intro v h
    cases h with
    | elem j h _ => cases h with | var h => simp at h; obtain ⟨rfl, h⟩ := h; cases h; rfl
  intro v h
  cases h with
  | orT h => cases h with | sel h => cases no h
  | orF h => cases h with | sel h => cases no h
example (O : FunOrder) : GSteps (gBare.T.inst [.tup (n := 1) fun _ => int 1]) .fail :=
  ((guard_compilation O (by simp; exact .tup fun _ => .cst)
    (by simp [gBare, EGuard.Scoped, Sel.Scoped])).2.2 gBare_fails).1
/-- Without the guard that fails, the translation would accept {1}. -/
example : GEval [.tup (n := 1) fun _ => int 1]
    (.or (.isOf (.proj (.cst (.int 0)) (.var 0)) (.cst (.atom "true"))) (.isOf (.var 0) .tupTop)) true :=
  .orF (.isOf (.proj (n := 1) (vs := fun _ => int 1) 0 .cst (.var rfl)) (by simp [Test.Has]))
    (.isOf (.var rfl) (by simp only [true_iff]; exact ⟨_, _, rfl⟩))

end CoreElixir.Examples
