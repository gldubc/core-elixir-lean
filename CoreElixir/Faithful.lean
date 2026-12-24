import CoreElixir.Typing
/-!
# Checks that the definitions agree with statements of the paper

Properties that Section 2 and Section 4 state about types, proved for the Lean definitions.
-/
namespace CoreElixir
variable {O : Type}

/-- 𝟙 = int ∨ atom ∨ fun ∨ tuple. -/
theorem top_def : Equiv O .top (.or .int (.or .atom (.or .func .tupTop))) := by
  refine ⟨fun p d _ => ?_, .top⟩
  cases d with
  | cst c => cases c <;> simp [mem]
  | tup ds => simp [mem]
  | fn R => simp [mem]

/-- `true` and `false` are atoms, and bool = true ∨ false. -/
theorem bool_def : Equiv O .bool (.or (.cst (.atom "true")) (.cst (.atom "false"))) := by
  constructor
  · intro p d m
    simp only [mem] at m
    obtain ⟨c, rfl, h⟩ := m
    cases c with
    | int => exact h.elim
    | atom s => rcases h with rfl | rfl <;> simp [mem]
  · intro p d m
    simp only [mem] at m ⊢
    rcases m with rfl | rfl
    · exact ⟨_, rfl, .inl rfl⟩
    · exact ⟨_, rfl, .inr rfl⟩
theorem bool_le_atom : Sub O .bool .atom := by
  intro p d m; simp only [mem] at m ⊢
  obtain ⟨c, rfl, h⟩ := m
  cases c with
  | int => exact h.elim
  | atom s => exact ⟨s, rfl⟩

/-- Subtyping is subtyping of the minimal and of the maximal materializations. -/
theorem sub_iff {t s : Ty} : Sub O t s ↔ Sub O t.down s.down ∧ Sub O t.up s.up := by
  simp only [Sub, mem_mat]
  refine ⟨fun h => ⟨fun _ => h false, fun _ => h true⟩, fun h p => ?_⟩
  cases p
  · exact h.1 true
  · exact h.2 true

/-- t⇓ ≤ t⇑. -/
theorem down_le_up {t : Ty} : Sub O t.down t.up := fun _ d m => by
  rw [mem_mat] at m ⊢; exact mem_le t d m

/-- Equivalence: t ≃ t⇓ ∨ (? ∧ t⇑). -/
theorem equiv_interval {t : Ty} : Equiv O t (.or t.down (.and .dyn t.up)) := by
  constructor <;> intro p d m <;> cases p
  · simpa [mem_mat] using m
  · simp [mem_mat, m]
  · simpa [mem_mat] using m
  · simp only [mem_or, mem_and, mem_mat] at m
    exact m.elim (mem_le t d) (·.2)

/-- Precision t ≼ s: t⇓ ≤ s⇓ and s⇑ ≤ t⇑. -/
def Precise (O : Type) (t s : Ty) : Prop := Sub O t.down s.down ∧ Sub O s.up t.up

theorem consist_iff {t s : Ty} : Consist O t s ↔ Sub O t.down s.up := by
  simp only [Consist, Sub, mem_mat]; exact ⟨fun h _ => h, fun h => h true⟩

/-- t ≲ s iff t and s materialize into types in the subtyping relation. -/
theorem consist_iff_materialize {t s : Ty} :
    Consist O t s ↔ ∃ t' s', Precise O t t' ∧ Precise O s s' ∧ Sub O t' s' := by
  constructor
  · intro h
    refine ⟨t.down, s.up, ⟨?_, ?_⟩, ⟨?_, ?_⟩, consist_iff.1 h⟩ <;> intro p d m <;>
      simp only [mem_mat] at m ⊢
    · exact m
    · exact mem_le t d m
    · exact mem_le s d m
    · exact m
  · rintro ⟨t', s', ⟨h1, _⟩, ⟨_, h2⟩, h⟩ d m
    have a := h1 true d (by rw [mem_mat]; exact m)
    rw [mem_mat] at a
    have b := h2 true d (by rw [mem_mat]; exact mem_le s' d (h false d a))
    rwa [mem_mat] at b

/-- ⟦(t → s)⋆⟧ = ⟦t → s⟧ ∩ P_f(D × ⟦s⟧_Ω). -/
theorem sarr_def {t s : Ty} {p : Bool} {d : D O} : mem p (.sarr t s) d ↔
    mem p (.arr1 t s) d ∧ ∃ R, d = .fn 1 R ∧ ∀ r ∈ R, r.2 = none ∨ out (mem p s) r.2 := by
  rw [mem_arr1]; simp only [mem]
  constructor
  · rintro ⟨R, rfl, h⟩
    exact ⟨⟨R, rfl, fun q hq => (h q hq).1⟩, R, rfl, fun q hq => (h q hq).2⟩
  · rintro ⟨⟨R, rfl, h⟩, R', e, h'⟩
    cases e; exact ⟨R, rfl, fun q hq => ⟨h q hq, h' q hq⟩⟩

/-- In the simple model an arrow of arity n with an empty domain component is function_n. -/
theorem empty_dom_simple {n : Nat} {ts : Fin n → Ty} {s : Ty} (i : Fin n) (hi : ts i = .bot) :
    Equiv Empty (.arr ts s) (.funN n) := by
  constructor <;> intro p d m <;> simp only [mem] at m ⊢
  · obtain ⟨R, rfl, _⟩ := m; exact ⟨R, rfl⟩
  · obtain ⟨R, rfl⟩ := m
    refine ⟨R, rfl, fun q _ k => ?_⟩
    have k := k i
    rw [hi] at k
    match hq : q.1 i, k with
    | .inl e, _ => exact e.elim
    | .inr d, k => exact absurd k (by simp only [inp]; exact mem_bot)

/-- In the model with ℧ it is not, even for (𝟘, …, 𝟘) → 𝟙. -/
theorem empty_dom_mho {n : Nat} : ¬ Sub Unit (.funN n) (.arr (fun _ : Fin n => .bot) .top) := by
  intro h
  have := h true (.fn n [(fun _ => .inl (), none)]) ⟨_, rfl⟩
  rw [mem] at this
  obtain ⟨R, e, k⟩ := this; cases e
  exact k (fun _ => .inl (), none) (by simp) fun _ => trivial

/-- function is the union of the function_n. -/
theorem func_def {p : Bool} {d : D O} : mem p .func d ↔ ∃ n, mem p (.funN n) d := by simp [mem]
/-- function_n strictly contains the arrows of arity 0 as well. -/
theorem arity_zero : ¬ Sub O (.funN 0) (.arr (fun i : Fin 0 => i.elim0) .top) := fun h => by
  have := h true (.fn 0 [(fun _ => .inr (.fn 0 []), none)]) ⟨_, rfl⟩
  rw [mem] at this
  obtain ⟨R, e, k⟩ := this; cases e
  exact k _ (List.mem_singleton.2 rfl) fun i => i.elim0
/-- Arrows of different arities are disjoint. -/
theorem arity_disjoint {m n : Nat} (h : m ≠ n) {ts : Fin m → Ty} {us : Fin n → Ty} {s u : Ty} :
    Sub O (.and (.arr ts s) (.arr us u)) .bot := fun p d k => by
  rw [mem_and, mem, mem] at k
  obtain ⟨⟨R, rfl, _⟩, R', e, _⟩ := k
  cases e; exact (h rfl).elim

/-- For one parameter, `Separated` is the condition (tᵢ⇑ ∖ tᵢ⇓) ∧ tⱼ⇓ ≤ 𝟘 of rule (λ). -/
theorem separated_unary {I : List (Arrow 1)} : Separated O I ↔
    ∀ x ∈ I, ∀ y ∈ I, Sub O (.and (.diff (x.1 0).up (x.1 0).down) (y.1 0).down) .bot := by
  refine forall_congr' fun x => forall_congr' fun _ => forall_congr' fun y => forall_congr' fun _ => ?_
  have one : ∀ {P : Fin 1 → Prop}, (∀ i, P i) ↔ P 0 :=
    ⟨fun h => h 0, fun h i => by rw [Fin.fin_one_eq_zero i]; exact h⟩
  simp only [one, Sub, mem_and, mem_diff, mem_mat]
  constructor
  · intro h p d m; exact (h ⟨fun _ => d, m⟩).elim
  · rintro h ⟨ds, m⟩; exact mem_bot (h true (ds 0) m)

/-- Every static interface is separated, and so is every interface with one arrow. -/
theorem separated_static {n : Nat} {I : List (Arrow n)} (h : ∀ x ∈ I, ∀ i, (x.1 i).Static) :
    Separated O I := by
  rintro x hx y _ ⟨ds, ⟨m1, m2⟩, _⟩
  exact m2 fun i => by rw [mem_static _ (h x hx i) false true]; exact m1 i
theorem separated_one {n : Nat} {x : Arrow n} : Separated O [x] := by
  rintro y hy z hz ⟨ds, ⟨_, m2⟩, m3⟩
  obtain rfl := List.mem_singleton.1 hy; obtain rfl := List.mem_singleton.1 hz
  exact m2 m3

/-! ### Typing of atoms in the guard analysis -/

/-- An atom as an expression. -/
def GAtom.tm : GAtom → Tm
  | .cst c => .cst c
  | .var i => .var i
  | .tup as => .tup fun i => (as i).tm
  | .proj i a => .proj i.tm a.tm
  | .size a => .size a.tm

/-- The premises Γ ⊢s a : t of the guard analysis are static typings without ω-rules. -/
theorem aType_iff {Θ : List Ty} {a : GAtom} {t : Ty} :
    AType O Θ a t ↔ StaticJ O Θ a.tm t := by
  constructor
  · intro h
    induction h with
    | cst => exact .cst
    | var h => exact .var h
    | tup _ ih => exact .tup ih
    | proj K _ _ ih1 ih2 => exact .proj K ih1 ih2
    | size _ ih => exact .size ih
    | sub _ s ih => exact .sub ih s
  · intro h
    generalize he : a.tm = e at h
    induction h generalizing a with
    | sub _ s ih => exact .sub (ih he) s
    | cst => cases a <;> simp only [GAtom.tm, reduceCtorEq, Tm.cst.injEq] at he; subst he; exact .cst
    | var h => cases a <;> simp only [GAtom.tm, reduceCtorEq, Tm.var.injEq] at he; subst he; exact .var h
    | tup _ ih =>
      cases a <;> simp only [GAtom.tm, reduceCtorEq] at he
      cases he; exact .tup fun i => ih i rfl
    | proj K _ _ ih1 ih2 =>
      cases a <;> simp only [GAtom.tm, reduceCtorEq, Tm.proj.injEq] at he
      exact .proj K (ih1 he.1) (ih2 he.2)
    | size _ ih =>
      cases a <;> simp only [GAtom.tm, reduceCtorEq, Tm.size.injEq] at he
      exact .size (ih he)
    | projOm w | projTopOm w | gcaseOm w | lamDyn w | lamStar w | appDyn w | appStar w | projDyn w
    | projStar w | caseStar w | addStar w | sizeStar w | gcaseStar w => cases w
    | _ => cases a <;> simp only [GAtom.tm, reduceCtorEq] at he

end CoreElixir
