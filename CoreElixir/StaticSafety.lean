import CoreElixir.Marked
import CoreElixir.Safety
/-! # Static soundness and ω-soundness (Theorems 2.3 and 2.4) -/
namespace CoreElixir
variable {O : Type} {om : Bool}

/-- Conclusion of rule (λ¬). -/
def negGen {n : Nat} (I : List (Arrow n)) (N : List Ty) : Ty :=
  .and (Ty.arrs I).up (.bigAnd (N.map .neg))

/-- Generators of a value that is typable under the empty environment. -/
inductive SGen (O : Type) (om : Bool) : MTm → Ty → Prop
  | cst : SGen O om (.cst c) (.cst c)
  | lam {n : Nat} {I : List (Arrow n)} : I ≠ [] → (∀ x ∈ I, SE O om (List.ofFn x.1 ++ []) e x.2) → Separated O I →
      SGen O om (.lam false I e) (.arrs I)
  | lamNeg {n : Nat} {I : List (Arrow n)} (N : List Ty) : I ≠ [] →
      (∀ x ∈ I, SE O om (List.ofFn x.1 ++ []) e x.2) → Separated O I →
      (∀ a ∈ N, Atom a ∧ ¬ Sub O (Ty.arrs I).up a) → SGen O om (.lam true I e) (negGen I N)
  | tup {n : Nat} {vs : Fin n → MTm} {gs : Fin n → Ty} : (∀ i, SGen O om (vs i) (gs i)) →
      SGen O om (.tup vs) (.tup gs)

theorem atomic_arrs {p : Bool} {n : Nat} {I : List (Arrow n)} : Atomic (mem (O := O) p (.arrs I)) :=
  ⟨_, _, fun _ => mem_arrs⟩

theorem mem_negGen {n : Nat} {I : List (Arrow n)} {N : List Ty} {p : Bool} {d : D O}
    (hN : ∀ a ∈ N, Atom a ∧ ¬ Sub O (Ty.arrs I).up a) :
    mem p (negGen I N) d ↔ mem true (.arrs I) d ∧ ∀ a ∈ N, ¬ mem true a d := by
  rw [negGen, mem_and, mem_negs, mem_mat]
  refine and_congr_right fun _ => forall_congr' fun a => forall_congr' fun h => ?_
  rw [mem_static a (hN a h).1.static (!p) true]

/-- An atom is excluded iff it does not contain the maximal materialization. -/
theorem not_sub_up {n : Nat} {I : List (Arrow n)} {a : Ty} (ha : a.Static) :
    ¬ Sub O (Ty.arrs I).up a ↔ ¬ ∀ d : D O, mem true (.arrs I) d → mem true a d := by
  refine not_congr ⟨fun h d m => h true d (by rwa [mem_mat]), fun h p d m => ?_⟩
  rw [mem_static a ha p true]; exact h d (by rwa [mem_mat] at m)

theorem SGen.sound {v g} (h : SGen O om v g) : SE O om [] v g := by
  induction h with
  | cst => exact .cst
  | lam n h s => exact .lam n h s
  | lamNeg N n h s a => exact .lamNeg N n h s a
  | tup _ ih => exact .tup ih

theorem SGen.ne {v g} (h : SGen O om v g) : ∃ d : D O, mem false g d := by
  induction h with
  | @cst c => exact ⟨.cst c, by simp [mem]⟩
  | lam => exact ⟨.fn _ [], mem_arrs.2 ⟨[], rfl, by simp⟩⟩
  | lamNeg N _ _ _ hN =>
    obtain ⟨d, hd, hn⟩ := primality (atomic_arrs (O := O)) (N.map (mem true))
      (by simp only [List.forall_mem_map]; exact fun a ha => (hN a ha).1.atomic)
      (by simp only [List.forall_mem_map]
          exact fun a ha => (not_sub_up (hN a ha).1.static).1 (hN a ha).2)
    simp only [List.forall_mem_map] at hn
    exact ⟨d, (mem_negGen hN).2 ⟨hd, hn⟩⟩
  | tup _ ih =>
    exact ⟨.tup fun i => Classical.choose (ih i), by
      rw [mem]; exact ⟨_, rfl, fun i => Classical.choose_spec (ih i)⟩⟩

theorem SGen.dir {v g g'} (h : SGen O om v g) : SGen O om v g' →
    ∃ k, SGen O om v k ∧ ∀ p (d : D O), mem p k d → mem p g d ∧ mem p g' d := by
  induction h generalizing g' with
  | cst => intro k; cases k; exact ⟨_, .cst, fun _ _ m => ⟨m, m⟩⟩
  | lam n h s => intro k; cases k; exact ⟨_, .lam n h s, fun _ _ m => ⟨m, m⟩⟩
  | lamNeg N n h s a =>
    intro k; cases k with
    | lamNeg N' _ _ _ a' =>
      have a2 : ∀ b ∈ N ++ N', _ := fun b hb => (List.mem_append.1 hb).elim (a b) (a' b)
      refine ⟨_, .lamNeg (N ++ N') n h s a2, fun p d m => ?_⟩
      rw [mem_negGen a2] at m
      rw [mem_negGen a, mem_negGen a']
      exact ⟨⟨m.1, fun b hb => m.2 b (by simp [hb])⟩, m.1, fun b hb => m.2 b (by simp [hb])⟩
  | tup _ ih =>
    intro k; cases k with
    | tup k =>
      refine ⟨_, .tup fun i => (Classical.choose_spec (ih i (k i))).1, fun p d m => ?_⟩
      simp only [mem] at m ⊢
      obtain ⟨ds, rfl, m⟩ := m
      have := fun i => (Classical.choose_spec (ih i (k i))).2 p (ds i) (m i)
      exact ⟨⟨ds, rfl, fun i => (this i).1⟩, ds, rfl, fun i => (this i).2⟩

/-- Lemma "Generators" (1). -/
theorem SGen.complete {Γ v t} (h : SE O om Γ v t) : Γ = [] → IsVal (erase v) →
    ∃ g, SGen O om v g ∧ Sub O g t := by
  induction h with
  | cst => intros; exact ⟨_, .cst, .refl⟩
  | lam n h s => intro g _; subst g; exact ⟨_, .lam n h s, .refl⟩
  | lamNeg H n h s a => intro g _; subst g; exact ⟨_, .lamNeg H n h s a, .refl⟩
  | tup _ ih =>
    intro g v
    simp only [erase] at v
    cases v with
    | tup v =>
      refine ⟨_, .tup fun i => (Classical.choose_spec (ih i g (v i))).1, fun p d m => ?_⟩
      simp only [mem] at m ⊢
      obtain ⟨ds, rfl, m⟩ := m
      exact ⟨ds, rfl, fun i => (Classical.choose_spec (ih i g (v i))).2 _ _ (m i)⟩
  | var | app | case | proj | add | projOm | projTopOm | size | gcase | gcaseOm => intro _ v; cases v
  | sub _ s ih => intro g v; obtain ⟨g, hg, h⟩ := ih g v; exact ⟨g, hg, h.trans s⟩
  | and _ _ ih1 ih2 =>
    intro g v
    obtain ⟨g1, hg, h⟩ := ih1 g v
    obtain ⟨g2, hg', h'⟩ := ih2 g v
    obtain ⟨k, hk, hd⟩ := hg.dir hg'
    exact ⟨k, hk, fun p d m => mem_and.2 ⟨h p d (hd p d m).1, h' p d (hd p d m).2⟩⟩

theorem SGen.shape {v g} {q : Bool} {d : D O} (h : SGen O om v g) (m : mem q g d) :
    (∃ c, v = .cst c ∧ d = .cst c) ∨ (∃ (n : Nat) (b : Bool) (I : List (Arrow n)) (e : MTm) (R : _), v = .lam b I e ∧ d = .fn n R) ∨
    ∃ (n : Nat) (vs : Fin n → MTm) (gs : Fin n → Ty) (ds : Fin n → D O), v = .tup vs ∧
      d = .tup ds ∧ ∀ i, SGen O om (vs i) (gs i) ∧ mem q (gs i) (ds i) := by
  cases h with
  | @cst c => simp only [mem] at m; exact .inl ⟨c, rfl, m⟩
  | lam => obtain ⟨R, rfl, _⟩ := mem_arrs.1 m; exact .inr (.inl ⟨_, _, _, _, R, rfl, rfl⟩)
  | lamNeg N _ _ _ hN =>
    obtain ⟨R, rfl, _⟩ := mem_arrs.1 ((mem_negGen hN).1 m).1
    exact .inr (.inl ⟨_, _, _, _, R, rfl, rfl⟩)
  | tup h =>
    simp only [mem] at m
    obtain ⟨ds, rfl, m⟩ := m
    exact .inr (.inr ⟨_, _, _, ds, rfl, rfl, fun i => ⟨h i, m i⟩⟩)

/-- Lemma "Generators" (4). -/
theorem SGen.test : ∀ (τ : Test) {v g} (p q : Bool) {d : D O}, SGen O om v g → mem q g d →
    (τ.Has (erase v) ↔ mem p τ.ty d) := by
  intro τ
  induction τ with
  | or τ σ ih1 ih2 =>
    intro v g p q d h m; simp only [Test.Has, Test.ty, mem_or, ih1 p q h m, ih2 p q h m]
  | neg τ ih => intro v g p q d h m; simp only [Test.Has, Test.ty, mem_neg, ih (!p) q h m]
  | tup τs ih =>
    intro v g p q d h m
    rcases h.shape m with ⟨c, rfl, rfl⟩ | ⟨n, b, I, e, R, rfl, rfl⟩ | ⟨n, vs, gs, ds, rfl, rfl, k⟩
    · simp [Test.Has, Test.ty, mem, erase]
    · simp [Test.Has, Test.ty, mem, erase]
    · simp only [Test.Has, Test.ty, mem, erase]
      constructor
      · rintro ⟨vs', e, H⟩; cases e
        exact ⟨ds, rfl, fun i => (ih i p q (k i).1 (k i).2).1 (H i)⟩
      · rintro ⟨ds', e, H⟩; cases e
        exact ⟨_, rfl, fun i => (ih i p q (k i).1 (k i).2).2 (H i)⟩
  | otup τs ih =>
    intro v g p q d h m
    rcases h.shape m with ⟨c, rfl, rfl⟩ | ⟨n, b, I, e, R, rfl, rfl⟩ | ⟨n, vs, gs, ds, rfl, rfl, k⟩
    · simp [Test.Has, Test.ty, mem, erase]
    · simp [Test.Has, Test.ty, mem, erase]
    · simp only [Test.Has, Test.ty, mem, erase]
      constructor
      · rintro ⟨n', vs', l, e, H⟩; cases e
        exact ⟨n, ds, l, rfl, fun i => (ih i p q (k _).1 (k _).2).1 (H i)⟩
      · rintro ⟨n', ds', l, e, H⟩; cases e
        exact ⟨n, _, l, rfl, fun i => (ih i p q (k _).1 (k _).2).2 (H i)⟩
  | func =>
    intro v g p q d h m
    rcases h.shape m with ⟨c, rfl, rfl⟩ | ⟨n, b, I, e, R, rfl, rfl⟩ | ⟨n, vs, gs, ds, rfl, rfl, k⟩
    · simp [Test.Has, Test.ty, mem, erase]
    · simp only [Test.Has, Test.ty, mem, erase]
      exact ⟨fun _ => ⟨_, _, rfl⟩, fun _ => ⟨_, _, _, rfl⟩⟩
    · simp [Test.Has, Test.ty, mem, erase]
  | funN m' =>
    intro v g p q d h m
    rcases h.shape m with ⟨c, rfl, rfl⟩ | ⟨n, b, I, e, R, rfl, rfl⟩ | ⟨n, vs, gs, ds, rfl, rfl, k⟩
    · simp [Test.Has, Test.ty, mem, erase]
    · simp only [Test.Has, Test.ty, mem, erase]
      constructor
      · rintro ⟨_, _, e⟩; cases e; exact ⟨_, rfl⟩
      · rintro ⟨_, e⟩; cases e; exact ⟨_, _, rfl⟩
    · simp [Test.Has, Test.ty, mem, erase]
  | int | bool | atom | tupTop | cst =>
    intro v g p q d h m
    rcases h.shape m with ⟨c, rfl, rfl⟩ | ⟨n, b, I, e, R, rfl, rfl⟩ | ⟨n, vs, gs, ds, rfl, rfl, k⟩
    · simp [Test.Has, Test.ty, mem, erase]
    · simp [Test.Has, Test.ty, mem, erase]
    · first
        | (simp [Test.Has, Test.ty, mem, erase]; done)
        | (simp only [Test.Has, Test.ty, mem, erase]
           exact ⟨fun _ => ⟨n, ds, rfl⟩, fun _ => ⟨n, _, rfl⟩⟩)

/-! ### Marked values -/

/-- Lemma "Generators" (5): marking keeps the static types. -/
theorem SGen.mark {v g} (h : SGen O om v g) : ∃ g', SGen O om (mark v) g' ∧
    ∀ p (d : D O), mem p g' d → mem true g d := by
  induction h with
  | cst => exact ⟨_, .cst, fun _ _ m => m⟩
  | lam n h s =>
    exact ⟨_, .lamNeg [] n h s (by simp), fun p d m => ((mem_negGen (by simp)).1 m).1⟩
  | lamNeg N n h s a =>
    exact ⟨_, .lamNeg N n h s a, fun p d m => (mem_negGen a).2 ((mem_negGen a).1 m)⟩
  | tup _ ih =>
    refine ⟨_, .tup fun i => (Classical.choose_spec (ih i)).1, fun p d m => ?_⟩
    simp only [mem] at m ⊢
    obtain ⟨ds, rfl, m⟩ := m
    exact ⟨ds, rfl, fun i => (Classical.choose_spec (ih i)).2 p _ (m i)⟩

/-- The generators of a marked value do not distinguish the two materializations. -/
theorem SGen.flat : ∀ {v : MTm} {g}, SGen O om (CoreElixir.mark v) g →
    ∀ (p q : Bool) (d : D O), mem p g d → mem q g d
  | .cst _, _, h, p, q, d, m => by cases h; exact m
  | .lam _ _ _, _, h, p, q, d, m => by
    cases h with
    | lamNeg N _ _ _ a => exact (mem_negGen a).2 ((mem_negGen a).1 m)
  | .tup vs, _, h, p, q, d, m => by
    cases h with
    | tup h =>
      simp only [mem] at m ⊢
      obtain ⟨ds, rfl, m⟩ := m
      exact ⟨ds, rfl, fun i => SGen.flat (h i) p q _ (m i)⟩
  | .var _, _, h, _, _, _, _ | .app _ _, _, h, _, _, _, _ | .proj _ _, _, h, _, _, _, _
  | .add _ _, _, h, _, _, _, _ | .case _ _ _, _, h, _, _, _, _ => by cases h

theorem SGen.directed {v} : Directed O (SGen O om v) := fun _ _ h k =>
  let ⟨g, hg, hd⟩ := h.dir k; ⟨g, hg, hd true⟩

/-- Lemma "Dichotomy". -/
theorem sdichotomy : ∀ (v : MTm), (∃ g, SGen O om (mark v) g) →
    ∀ (t : Ty) (p : Bool), Decides (O := O) (SGen O om (mark v)) (mem p t) := by
  have base : ∀ {v}, (∃ g, SGen O om v g) → ∀ (τ : Test) p,
      Decides (O := O) (SGen O om v) (mem p τ.ty) := by
    rintro v ⟨g, hg⟩ τ p
    by_cases h : τ.Has (erase v)
    · exact ⟨g, hg, .inl fun d m => (SGen.test τ p true hg m).1 h⟩
    · exact ⟨g, hg, .inr fun d m k => h ((SGen.test τ p true hg m).2 k)⟩
  intro v
  induction v with
  | cst c =>
    intro hex
    refine decides_aux hex SGen.directed (base hex) ?_ ?_ ?_ ?_ <;> intros <;>
      exact ⟨_, .cst, .inr fun d m => by simp only [mem] at m; subst m; simp [mem]⟩
  | @lam n b I e _ =>
    intro hex
    obtain ⟨g0, h0⟩ := hex
    simp only [mark] at h0 ⊢
    have hex : ∃ g, SGen O om (.lam true I e) g := ⟨g0, h0⟩
    cases h0 with
    | lamNeg _ hn h s _ =>
      have atom : ∀ a, Atom a → Decides (O := O) (SGen O om (.lam true I e)) (mem true a) := by
        intro a ha
        by_cases k : ∀ d : D O, mem true (.arrs I) d → mem true a d
        · exact ⟨_, .lamNeg [] hn h s (by simp), .inl fun d m =>
            k d ((mem_negGen (by simp)).1 m).1⟩
        · have hN : ∀ b ∈ [a], Atom b ∧ ¬ Sub O (Ty.arrs I).up b := by
            simp only [List.mem_singleton, forall_eq]
            exact ⟨ha, (not_sub_up ha.static).2 k⟩
          exact ⟨_, .lamNeg [a] hn h s hN, .inr fun d m => ((mem_negGen hN).1 m).2 a (by simp)⟩
      refine decides_aux hex SGen.directed (base hex) ?_ ?_ ?_ ?_
      · intro n ts s p
        have := atom (Ty.mat p (.arr ts s))
          (.inl ⟨_, _, _, fun i => static_mat _ _, static_mat _ _, rfl⟩)
        rwa [mem_mat] at this
      · intro t s p
        have := atom (Ty.mat p (.sarr t s)) (.inr ⟨_, _, static_mat _ _, static_mat _ _, rfl⟩)
        rwa [mem_mat] at this
      all_goals
        intro n ts p
        obtain ⟨g, hg⟩ := hex
        refine ⟨g, hg, .inr fun d m => ?_⟩
        have := (SGen.test .func true true hg m).1 ⟨_, I, erase e, rfl⟩
        simp only [Test.ty, mem] at this
        obtain ⟨_, R, rfl⟩ := this
        simp [mem]
  | @tup n vs ih =>
    intro hex
    simp only [mark] at hex ⊢
    have hc : ∀ i, ∃ g, SGen O om (mark (vs i)) g := by
      obtain ⟨g, hg⟩ := hex; cases hg with | tup h => exact fun i => ⟨_, h i⟩
    obtain ⟨h1, h2, h3, h4⟩ := decides_tuple (G := SGen O om (.tup fun i => mark (vs i)))
      (fun i => ih i (hc i)) fun gs hgs => ⟨_, .tup hgs, fun d m => by rwa [mem] at m⟩
    exact decides_aux hex SGen.directed (base hex) h1 h2 h3 h4
  | var | app | proj | add | case | size | gcase => rintro ⟨g, h⟩; cases h

/-! ### Preservation -/

theorem SE.bigAnd {Γ e} {l : List Ty} (h0 : SE O om Γ e .top) (h : ∀ t ∈ l, SE O om Γ e t) :
    SE O om Γ e (.bigAnd l) := by
  induction l with
  | nil => exact h0
  | cons t l ih => exact .and (h t (by simp)) (ih fun s hs => h s (by simp [hs]))

/-- Lemma "Canonical forms" (1): the interface of an abstraction of type (t₁, …, t_n) → s
is below (t₁, …, t_n) → s. -/
theorem canon_arr {n : Nat} {I : List (Arrow n)} {ts : Fin n → Ty} {b e s}
    (h : SE O om [] (.lam b I e) (.arr ts s)) :
    (∀ x ∈ I, SE O om (List.ofFn x.1 ++ []) e x.2) ∧ Separated O I ∧ Sub O (.arrs I) (.arr ts s) := by
  obtain ⟨g, hg, hle⟩ := SGen.complete h rfl .lam
  cases hg with
  | lam n h s => exact ⟨h, s, hle⟩
  | lamNeg N n h sep hN =>
    refine ⟨h, sep, ?_⟩
    have key : ∀ d : D O, mem true (.arrs I) d → mem false (.arr ts s) d := by
      refine Classical.byContradiction fun hc => ?_
      obtain ⟨d, hd, hn⟩ := primality (atomic_arrs (O := O) (p := true) (I := I))
        (mem false (.arr ts s) :: N.map (mem true))
        (by simp only [List.forall_mem_cons, List.forall_mem_map]
            exact ⟨atomic_arr, fun a ha => (hN a ha).1.atomic⟩)
        (by simp only [List.forall_mem_cons, List.forall_mem_map]
            exact ⟨hc, fun a ha => (not_sub_up (hN a ha).1.static).1 (hN a ha).2⟩)
      simp only [List.forall_mem_cons, List.forall_mem_map] at hn
      exact hn.1 (hle false d ((mem_negGen hN).2 ⟨hd, hn.2⟩))
    intro p d m
    cases p
    · exact key d (mem_le _ d m)
    · exact mem_le _ d (key d m)

/-- A pair of a relation in ⋀(tᵢ→sᵢ) is in t→s. -/
theorem single_arr {p : Bool} {n : Nat} {I : List (Arrow n)} {ts : Fin n → Ty} {s : Ty}
    (h : ∀ d : D O, mem p (.arrs I) d → mem p (.arr ts s) d) {d0 : Fin n → D O}
    (h0 : ∀ i, mem (!p) (ts i) (d0 i)) (o : Option (D O))
    (ho : ∀ x ∈ I, (∀ i, mem (!p) (x.1 i) (d0 i)) → out (mem p x.2) o) : out (mem p s) o := by
  have := h (.fn n [(pt d0, o)]) (mem_arrs.2 ⟨_, rfl, fun r hr x hx k => by
    obtain rfl := List.mem_singleton.1 hr
    exact ho x hx fun i => by simpa only [pt_val, inp] using k i⟩)
  rw [mem] at this
  obtain ⟨R, e, k⟩ := this; cases e
  exact k (pt d0, o) (by simp) fun i => by simpa only [pt_val, inp] using h0 i

/-- A generator of a marked argument, below its static type, that decides both parts of the
domains of an interface. -/
theorem sarg_gen {a t} (va : IsVal (erase a)) (st : t.Static) (ha : SE O om [] a t) (l : List Ty) :
    ∃ g, SGen O om (mark a) g ∧ (∀ p (d : D O), mem true g d → mem p t d) ∧
      ∀ s ∈ l, ∀ p, (∀ d : D O, mem true g d → mem p s d) ∨ ∀ d : D O, mem true g d → ¬ mem p s d := by
  obtain ⟨g1, hg1, hle1⟩ := SGen.complete ha rfl va
  obtain ⟨g2, hg2, hle2⟩ := hg1.mark
  have hex : ∃ g, SGen O om (mark a) g := ⟨g2, hg2⟩
  obtain ⟨g3, hg3, hdec⟩ := decide_all (O := O) hex SGen.directed
    (l.map (mem false) ++ l.map (mem true)) (by
      intro P hP
      rcases List.mem_append.1 hP with h | h <;> obtain ⟨x, _, rfl⟩ := List.mem_map.1 h <;>
        exact sdichotomy a hex x _)
  obtain ⟨g, hg, hd⟩ := hg2.dir hg3
  refine ⟨g, hg, fun p d m => ?_, fun s hs p => ?_⟩
  · rw [mem_static t st p true]; exact hle1 true _ (hle2 true _ (hd true d m).1)
  · have := hdec (mem p s) (by
      cases p
      · exact List.mem_append.2 (.inl (List.mem_map_of_mem hs))
      · exact List.mem_append.2 (.inr (List.mem_map_of_mem hs)))
    exact this.imp (fun k d m => k d (hd true d m).2) fun k d m => k d (hd true d m).2

theorem beta_static {n : Nat} {I : List (Arrow n)} {as : Fin n → MTm} {ts : Fin n → Ty} {b e s}
    (ca : ∀ i, Closed (erase (as i))) (st : ∀ i, (ts i).Static)
    (va : ∀ i, IsVal (erase (as i))) (hf : SE O om [] (.lam b I e) (.arr ts s))
    (ha : ∀ i, SE O om [] (as i) (ts i)) :
    SE O om [] (msubsts 0 (List.ofFn fun i => mark (as i)) e) s := by
  classical
  obtain ⟨hb, sep, hle⟩ := canon_arr hf
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice
    fun i => sarg_gen (va i) (st i) (ha i) (I.map fun x => x.1 i)
  obtain ⟨d0, h0⟩ := Classical.axiomOfChoice fun i => (hg i).1.ne
  have h0' := fun i => mem_le _ _ (h0 i)
  have ht : ∀ p i, mem p (ts i) (d0 i) := fun p i => (hg i).2.1 p _ (h0' i)
  -- domains containing d0 with certainty
  let Q := I.filter fun x => decide (∀ i, mem false (x.1 i) (d0 i))
  have hQ : ∀ x, x ∈ Q ↔ x ∈ I ∧ ∀ i, mem false (x.1 i) (d0 i) := fun x => by
    simp only [Q, List.mem_filter, decide_eq_true_eq]
  have body : ∀ x ∈ Q, SE O om [] (msubsts 0 (List.ofFn fun i => mark (as i)) e) x.2 := by
    intro x hx
    obtain ⟨hI, hm⟩ := (hQ x).1 hx
    refine SE.substsFn (fun i => by rw [erase_mark]; exact ca i)
      (fun i => .sub (hg i).1.sound fun p d m => ?_) (hb x hI)
    have pos := ((hg i).2.2 (x.1 i) (List.mem_map.2 ⟨x, hI, rfl⟩) false).resolve_right
      fun k => k _ (h0' i) (hm i)
    have := pos d ((hg i).1.flat p true d m)
    cases p
    · exact this
    · exact mem_le _ _ this
  obtain ⟨y, hy⟩ : ∃ y, y ∈ Q := by
    refine Classical.byContradiction fun hc => ?_
    exact single_arr (hle true) (ht _) none fun x hx m => hc ⟨x, (hQ x).2 ⟨hx, m⟩⟩
  -- separation: a domain that may contain d0 contains it with certainty
  have hsep : ∀ x ∈ I, (∀ i, mem true (x.1 i) (d0 i)) → x ∈ Q := fun x hx m =>
    (hQ x).2 ⟨hx, Classical.byContradiction fun k =>
      sep x hx y ((hQ y).1 hy).1 ⟨d0, ⟨m, k⟩, ((hQ y).1 hy).2⟩⟩
  refine .sub (SE.bigAnd (l := Q.map Prod.snd) (.sub (body y hy) .top)
    (by simp only [List.forall_mem_map]; exact body)) fun p d m => ?_
  simp only [mem_bigAnd, List.forall_mem_map] at m
  refine single_arr (hle p) (ht _) (some d) fun x hx k => m x ?_
  cases p
  · exact hsep x hx k
  · exact (hQ x).2 ⟨hx, k⟩

theorem SGen.tup_inv {n : Nat} {vs : Fin n → MTm} {t : Ty} (h : SE O om [] (.tup vs) t)
    (hv : IsVal (erase (.tup vs))) : ∃ gs : Fin n → Ty, (∀ i, SGen O om (vs i) (gs i)) ∧
      Sub O (.tup gs) t := by
  obtain ⟨g, hg, hle⟩ := SGen.complete h rfl hv
  cases hg with | tup k => exact ⟨_, k, hle⟩

theorem SGen.points {n : Nat} {vs : Fin n → MTm} {gs : Fin n → Ty}
    (h : ∀ i, SGen O om (vs i) (gs i)) (j : Fin n) {p : Bool} {d : D O} (m : mem p (gs j) d) :
    ∃ ds : Fin n → D O, ds j = d ∧ mem p (.tup gs) (.tup ds) := by
  refine ⟨upd (fun i => Classical.choose (h i).ne) j d, by simp [upd], ?_⟩
  rw [mem]; refine ⟨_, rfl, fun i => ?_⟩
  simp only [upd]; split
  · next e => subst e; exact m
  · have := Classical.choose_spec (h i).ne
    cases p
    · exact this
    · exact mem_le _ _ this

/-- An index in ⋁_{k∈K} k is a member of K. -/
theorem index_inv {n : Nat} {K : List (Fin n)} {z : Int}
    (h : SE O om [] (.cst (.int z)) (indices K)) : ∃ k ∈ K, (k.val : Int) = z := by
  obtain ⟨g, hg, hle⟩ := SGen.complete h rfl .cst
  obtain ⟨d, hd⟩ := hg.ne
  have m := hle _ d hd
  cases hg
  simp only [mem] at hd; subst hd
  simp only [indices, mem_bigOr, List.mem_map] at m
  obtain ⟨_, ⟨k, hk, rfl⟩, m⟩ := m
  simp only [mem, D.cst.injEq, Cst.int.injEq] at m
  exact ⟨k, hk, m.symm⟩

/-! ### Guarded case -/

theorem SGen.pv {v g} (h : SGen O om v g) : ∀ {q} {d : D O}, mem q g d → PV (erase v) d := by
  induction h with
  | cst => intro q d m; simp only [mem] at m; subst m; exact .cst
  | lam => intro q d m; obtain ⟨R, rfl, _⟩ := mem_arrs.1 m; exact .lam
  | lamNeg N _ _ _ hN =>
    intro q d m; obtain ⟨R, rfl, _⟩ := mem_arrs.1 ((mem_negGen hN).1 m).1; exact .lam
  | tup _ ih =>
    intro q d m; simp only [mem] at m
    obtain ⟨ds, rfl, m⟩ := m; exact .tup fun i => ih i (m i)

/-- The points of a generator, in both materializations. -/
def SGen.pts {v g} (h : SGen O om v g) : Pts O (erase v) where
  P q d := mem q g d
  ne := let ⟨d, m⟩ := h.ne; ⟨false, d, m⟩
  pv _ _ k := h.pv k

/-- Lemma "Patterns" (6), for marked values. -/
theorem SGen.capture : ∀ {p : Pat} {v σ g}, SGen O om v g → p.MMatch v σ →
    ∀ {k : Nat} {w}, σ[k]? = some w → ∃ h, SGen O om w h ∧ ∀ q (y : D O), mem q h y →
      ∃ d δ, mem q g d ∧ p.DMatch d δ ∧ δ[k]? = some y
  | .cst _, _, _, _, _, hm, _, _, e => by obtain ⟨_, rfl⟩ := hm; simp at e
  | .var, _, _, g, hg, hm, k, _, e => by
    simp only [Pat.MMatch] at hm; subst hm
    cases k with
    | zero => simp at e; subst e; exact ⟨g, hg, fun q y m => ⟨y, [y], m, rfl, rfl⟩⟩
    | succ => simp at e
  | .tup ps, _, _, _, hg, hm, K, _, e => by
    have full := hm.erase
    obtain ⟨vs, σs, rfl, h, rfl⟩ := hm
    have hl := fun i => by have := (h i).erase.length; rwa [List.length_map] at this
    have hK := lt_of_get e
    rw [fin_length hl] at hK
    obtain ⟨i, k, hk, rfl⟩ := fin_cov hK
    rw [fin_get hl i hk] at e
    have hg' := hg
    cases hg with
    | @tup _ _ gs hgs =>
      obtain ⟨t, ht, H⟩ := SGen.capture (hgs i) (h i) e
      refine ⟨t, ht, fun q y my => ?_⟩
      obtain ⟨d, δ, md, hd, ey⟩ := H q y my
      obtain ⟨ds, rfl, mt⟩ := SGen.points hgs i md
      obtain ⟨δ', hδ', _⟩ := full.point (hg'.pv mt)
      refine ⟨_, δ', mt, hδ', ?_⟩
      obtain ⟨ds', δs, e', hδs, rfl⟩ := hδ'
      cases e'
      rw [fin_get (fun i => (hδs i).length) i hk, (hδs i).det hd]; exact ey
  | .and p r, _, _, _, hg, hm, k, _, e => by
    obtain ⟨σ₁, σ₂, h1, h2, rfl⟩ := hm
    by_cases l : k < σ₁.length
    · rw [List.getElem?_append_left l] at e
      obtain ⟨t, ht, H⟩ := SGen.capture hg h1 e
      refine ⟨t, ht, fun q y my => ?_⟩
      obtain ⟨d, δ, md, hd, ey⟩ := H q y my
      obtain ⟨δ₂, hd2, _⟩ := h2.erase.point (hg.pv md)
      exact ⟨d, _, md, ⟨_, _, hd, hd2, rfl⟩, by
        rw [List.getElem?_append_left (lt_of_get ey)]; exact ey⟩
    · rw [List.getElem?_append_right (by omega)] at e
      obtain ⟨t, ht, H⟩ := SGen.capture hg h2 e
      refine ⟨t, ht, fun q y my => ?_⟩
      obtain ⟨d, δ, md, hd, ey⟩ := H q y my
      obtain ⟨δ₁, hd1, _⟩ := h1.erase.point (hg.pv md)
      refine ⟨d, _, md, ⟨_, _, hd1, hd, rfl⟩, ?_⟩
      have e1 : δ₁.length = σ₁.length := by
        rw [hd1.length, ← h1.erase.length, List.length_map]
      rw [List.getElem?_append_right (by omega), e1]; exact ey

/-- Preservation for rule [Case]. -/
theorem gmatch_static {n : Nat} {p : Fin n → Pat} {g : Fin n → Guard} {e : MTm} {v : MTm} {t s : Ty}
    {B : Fin n → List (Ty × Bool)} {j : Fin n} {σ : List MTm} (c : Closed (erase v))
    (hv : IsVal (erase v)) (h1 : SE O om [] v t) (b : SeqAcc O t p g B) (hm : (p j).MMatch v σ)
    (hg : GEval (σ.map erase) (g j) true)
    (hi : ∀ i, i < j → ∀ σ', ¬ Accepts (erase v) (p i) (g i) σ')
    (h2 : ∀ x ∈ B j, ¬ Sub O x.1 .bot → SE O om (tyEnv O x.1 (p j) ++ []) e s) :
    SE O om [] (msubsts 0 σ e) s := by
  obtain ⟨g, hgen, hle⟩ := SGen.complete h1 rfl hv
  obtain ⟨x, hx, mx⟩ := b.necessary hv (F := hgen.pts) (fun q d k => hle q d k) ⟨hm.erase, hg⟩ hi
  obtain ⟨d, hd⟩ := hgen.ne
  have hl := hm.erase.length
  rw [List.length_map] at hl
  refine SE.substs (Δ := []) (ts := tyEnv O x.1 (p j)) (by rw [hl, tyEnv_length])
    (fun w hw => hm.erase.closed c _ (List.mem_map_of_mem hw)) (fun i w s hw hs => ?_)
    (by simpa using h2 x hx fun k => mem_bot (k _ d (mx false d hd)))
  obtain ⟨t', ht, H⟩ := hgen.capture hm hw
  refine .sub ht.sound fun q y my => ?_
  obtain ⟨d, δ, md, hd, ey⟩ := H q y my
  have := (mem_tyEnv (by rw [← tyEnv_length (O := O) (t := x.1)]; exact lt_of_get hs)).2
    ⟨d, δ, mx q d md, hd, ey⟩
  rwa [hs] at this

/-- Lemma "Static Preservation"; the flag `om` is kept, so ω-free derivations stay ω-free. -/
theorem static_preservation (h : SE O om Γ e t) : Γ = [] → Closed (erase e) →
    ∀ {e'}, MStep e e' → SE O om [] e' t := by
  induction h with
  | cst | var | lam | lamNeg => intro _ _ e' s; cases s
  | sub _ k ih => intro g c e' s; exact .sub (ih g c s) k
  | and _ _ ih1 ih2 => intro g c e' s; exact .and (ih1 g c s) (ih2 g c s)
  | tup h ih =>
    intro g c e' s; subst g
    cases s with
    | tup i _ s =>
      refine .tup fun j => ?_
      simp only [upd]; split
      · next e => subst e; exact ih _ rfl (c _) s
      · exact h j
  | app h1 h2 st ih1 ih2 =>
    intro g c e' r; subst g
    cases r with
    | appL r => exact .app (ih1 rfl c.1 r) h2 st
    | appR i _ _ r =>
      refine .app h1 (fun j => ?_) st
      simp only [upd]; split
      · next e => subst e; exact ih2 _ rfl (c.2 _) r
      · exact h2 j
    | beta va => exact beta_static c.2 st va h1 h2
  | case h1 h2 k ih1 ih2 =>
    intro g c e' r; subst g
    cases r with
    | case r => exact .case (ih1 rfl c.1 r) h2 k
    | match_ j v hj hi =>
      refine h2 j fun k => ?_
      obtain ⟨g, hg, hle⟩ := SGen.complete h1 rfl v
      obtain ⟨d, hd⟩ := hg.ne
      refine mem_bot (k false d ?_)
      simp only [region, mem_diff, mem_and, mem_bigOr, List.mem_map]
      refine ⟨⟨hle _ d hd, (SGen.test _ _ _ hg hd).1 hj⟩, ?_⟩
      rintro ⟨_, ⟨i, hii, rfl⟩, m⟩
      have hlt : i < j := by simpa using (List.mem_filter.1 hii).2
      exact hi i hlt ((SGen.test _ _ _ hg hd).2 m)
  | @proj Γ i e n ts K h1 h2 ih1 ih2 =>
    intro g c e' r; subst g
    cases r with
    | projL r => exact .proj K (ih1 rfl c.1 r) h2
    | projR _ r => exact .proj K h1 (ih2 rfl c.2 r)
    | projTup j v =>
      obtain ⟨k, hk, hkj⟩ := index_inv h1
      obtain ⟨gs, hgs, hle⟩ := SGen.tup_inv h2 v
      refine .sub (hgs j).sound fun p d m => ?_
      obtain ⟨ds, rfl, hds⟩ := SGen.points hgs j m
      have := hle _ _ hds
      rw [mem] at this
      obtain ⟨n', ds', l, e, H⟩ := this; cases e
      refine mem_bigOr.2 ⟨_, List.mem_map_of_mem hk, ?_⟩
      have e : k.castLE l = j := Fin.ext (by simpa using Int.ofNat.inj hkj)
      simpa [e] using H k
  | add h1 h2 ih1 ih2 =>
    intro g c e' r; subst g
    cases r with
    | addL r => exact .add (ih1 rfl c.1 r) h2
    | addR _ r => exact .add h1 (ih2 rfl c.2 r)
    | plus =>
      refine .sub .cst fun p d m => ?_
      simp only [mem] at m ⊢; exact ⟨_, m⟩
  | size h ih =>
    intro g c e' r; subst g
    cases r with
    | size r => exact .size (ih rfl c r)
    | sizeTup =>
      refine .sub .cst fun p d m => ?_
      simp only [mem] at m ⊢; exact ⟨_, m⟩
  | @gcase Γ e t s n p gs es B h1 b h2 k ih1 ih2 =>
    intro g c e' r; subst g
    cases r with
    | gcase r => exact .gcase (ih1 rfl c.1 r) b h2 k
    | gmatch j v hm hg hi => exact gmatch_static c.1 v h1 b hm hg hi (h2 j)
  | @gcaseOm Γ e t s n p gs es B w h1 b h2 k ih1 ih2 =>
    intro g c e' r; subst g
    cases r with
    | gcase r => exact .gcaseOm w (ih1 rfl c.1 r) b h2 k
    | gmatch j v hm hg hi => exact gmatch_static c.1 v h1 b hm hg hi (h2 j)
  | projOm w h1 h2 ih1 ih2 =>
    intro g c e' r; subst g
    cases r with
    | projL r => exact .projOm w (ih1 rfl c.1 r) h2
    | projR _ r => exact .projOm w h1 (ih2 rfl c.2 r)
    | projTup j v =>
      obtain ⟨gs, hgs, hle⟩ := SGen.tup_inv h2 v
      refine .sub (hgs j).sound fun p d m => ?_
      obtain ⟨ds, rfl, hds⟩ := SGen.points hgs j m
      have := hle _ _ hds
      rw [mem] at this
      obtain ⟨ds', e, H⟩ := this; cases e
      exact mem_bigOr.2 ⟨_, List.mem_map_of_mem (List.mem_finRange j), H j⟩
  | projTopOm w h1 h2 ih1 ih2 =>
    intro g c e' r; subst g
    cases r with
    | projL r => exact .projTopOm w (ih1 rfl c.1 r) h2
    | projR _ r => exact .projTopOm w h1 (ih2 rfl c.2 r)
    | projTup j v =>
      obtain ⟨gs, hgs, _⟩ := SGen.tup_inv h2 v
      exact .sub (hgs j).sound .top

/-! ### Failures -/

/-- A value whose type is below a test type passes the test. -/
theorem SE.has {v t} (h : SE O om [] v t) (hv : IsVal (erase v)) (τ : Test) (k : Sub O t τ.ty) :
    τ.Has (erase v) := by
  obtain ⟨g, hg, hle⟩ := SGen.complete h rfl hv
  obtain ⟨d, hd⟩ := hg.ne
  exact (SGen.test τ _ _ hg hd).2 (k _ d (hle _ d hd))

/-- No guarded case: the expressions of Section 2 (and `size`). -/
def Plain : Tm → Prop
  | .var _ | .cst _ => True
  | .lam _ e | .size e => Plain e
  | .app f as => Plain f ∧ ∀ i, Plain (as i)
  | .proj a b | .add a b => Plain a ∧ Plain b
  | .tup es => ∀ i, Plain (es i)
  | .case e _ es => Plain e ∧ ∀ i, Plain (es i)
  | .gcase _ _ _ _ => False

theorem Plain.subst : ∀ {e : Tm} {k : Nat} {v : Tm}, Plain e → Plain v →
    Plain (CoreElixir.subst k v e)
  | .var i, k, v, _, hv => by
    simp only [CoreElixir.subst]; split
    · trivial
    · split
      · exact hv
      · trivial
  | .cst _, _, _, h, _ => h
  | .lam _ e, _, _, h, hv => Plain.subst (e := e) h hv
  | .size e, _, _, h, hv => Plain.subst (e := e) h hv
  | .app _ _, _, _, h, hv => ⟨h.1.subst hv, fun i => (h.2 i).subst hv⟩
  | .proj _ _, _, _, h, hv | .add _ _, _, _, h, hv =>
    ⟨h.1.subst hv, h.2.subst hv⟩
  | .tup _, _, _, h, hv => fun i => (h i).subst hv
  | .case _ _ _, _, _, h, hv => ⟨h.1.subst hv, fun i => (h.2 i).subst hv⟩
  | .gcase _ _ _ _, _, _, h, _ => h.elim

theorem Plain.substs : ∀ {σ : List Tm} {e : Tm} {k : Nat}, Plain e → (∀ v ∈ σ, Plain v) →
    Plain (CoreElixir.substs k σ e)
  | [], _, _, h, _ => h
  | v :: _, _, _, h, hv =>
    Plain.subst (Plain.substs h fun w hw => hv w (List.mem_cons_of_mem _ hw)) (hv v List.mem_cons_self)

theorem Step.plain (h : Step e e') : Plain e → Plain e' := by
  induction h with
  | @beta b _ _ _ _ =>
    intro c; exact Plain.substs (e := b) c.1 fun v hv => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hv; exact c.2 i
  | projTup j _ => intro c; exact c.2 j
  | match_ j _ _ _ => intro c; exact c.2 j
  | plus | sizeTup _ => intro _; trivial
  | appL _ ih | projL _ ih | addL _ ih | case _ ih => intro c; exact ⟨ih c.1, c.2⟩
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
  | size _ ih => intro c; exact ih c
  | gmatch | gcase => intro c; exact c.elim

/-- Lemma "Static Progress", for failures: only out-of-range projections and guarded cases
without an accepting clause, and only with ω-rules. -/
theorem static_failures (h : SE O om Γ e t) : Γ = [] →
    ∀ {ω}, Err (erase e) ω → om = true ∧ (ω = .outOfRange ∨ (ω = .caseClause ∧ ¬ Plain (erase e))) := by
  have lift : ∀ {ω : Fail} {e e' : Tm}, (om = true ∧ (ω = .outOfRange ∨ (ω = .caseClause ∧
      ¬ Plain e))) → (Plain e' → Plain e) →
      om = true ∧ (ω = .outOfRange ∨ (ω = .caseClause ∧ ¬ Plain e')) :=
    fun h k => ⟨h.1, h.2.imp id fun h => ⟨h.1, fun c => h.2 (k c)⟩⟩
  induction h with
  | cst | var | lam | lamNeg => intro _ ω s; cases s
  | sub _ _ ih => intro g ω s; exact ih g s
  | and _ _ ih _ => intro g ω s; exact ih g s
  | tup _ ih =>
    intro g ω s; simp only [erase] at s
    cases s with | tup i _ s => exact lift (ih i g s) fun c => c i
  | @app Γ f s n as ts h1 h2 st ih1 ih2 =>
    intro g ω r; subst g; simp only [erase] at r
    cases r with
    | appL r => exact lift (ih1 rfl r) fun c => c.1
    | appR i _ _ r => exact lift (ih2 i rfl r) fun c => c.2 i
    | app vf _ hn =>
      obtain ⟨I, b, e⟩ := h1.has vf (.funN n) fun p d m => by
        simp only [mem] at m; obtain ⟨R, rfl, _⟩ := m; exact ⟨R, rfl⟩
      exact absurd e (hn I b)
  | case h1 _ k ih1 _ =>
    intro g ω r; subst g; simp only [erase] at r
    cases r with
    | case r => exact lift (ih1 rfl r) fun c => c.1
    | match_ v hn =>
      obtain ⟨g, hg, hle⟩ := SGen.complete h1 rfl v
      obtain ⟨d, hd⟩ := hg.ne
      have m := k _ d (hle _ d hd)
      simp only [tests, mem_bigOr, List.mem_map] at m
      obtain ⟨_, ⟨i, _, rfl⟩, m⟩ := m
      exact absurd ((SGen.test _ _ _ hg hd).2 m) (hn i)
  | @proj Γ i e n ts K h1 h2 ih1 ih2 =>
    intro g ω r; subst g; simp only [erase] at r
    generalize he : erase e = e0 at r
    cases r with
    | projL r => exact lift (ih1 rfl r) fun c => c.1
    | projR _ r => subst he; exact lift (ih2 rfl r) fun c => c.2
    | notTuple _ v hn =>
      subst he
      obtain ⟨m, vs, e⟩ := h2.has v .tupTop fun p d m => by
        simp only [mem] at m; obtain ⟨n, ds, _, rfl, _⟩ := m; exact ⟨n, ds, rfl⟩
      exact absurd e (hn m vs)
    | @range _ n' vs vi v hn =>
      exfalso
      obtain ⟨z, hz⟩ := h1.has vi .int fun p d m => by
        simp only [indices, mem_bigOr, List.mem_map] at m
        obtain ⟨_, ⟨k, _, rfl⟩, m⟩ := m
        simp only [mem] at m; exact ⟨_, m⟩
      cases i <;> simp only [erase, reduceCtorEq, Tm.cst.injEq] at hz
      subst hz
      obtain ⟨k, hk, rfl⟩ := index_inv h1
      cases e <;> simp only [erase, reduceCtorEq] at he
      cases he
      obtain ⟨gs, hgs, hle⟩ := SGen.tup_inv h2 v
      obtain ⟨d, hd⟩ := (SGen.tup hgs).ne
      have := hle _ d hd
      simp only [mem] at hd this
      obtain ⟨ds, rfl, _⟩ := hd
      obtain ⟨n'', ds', l, e, _⟩ := this; cases e
      exact hn (k.castLE l) rfl
  | add h1 h2 ih1 ih2 =>
    intro g ω r; subst g; simp only [erase] at r
    cases r with
    | addL r => exact lift (ih1 rfl r) fun c => c.1
    | addR _ r => exact lift (ih2 rfl r) fun c => c.2
    | plus va vb hn =>
      obtain ⟨m, e⟩ := h1.has va .int .refl
      obtain ⟨n, e'⟩ := h2.has vb .int .refl
      exact absurd ⟨m, n, e, e'⟩ hn
  | size h ih =>
    intro g ω r; subst g; simp only [erase] at r
    cases r with
    | size r => exact lift (ih rfl r) id
    | sizeV v hn =>
      obtain ⟨m, vs, e⟩ := h.has v .tupTop .refl
      exact absurd e (hn m vs)
  | gcase h1 b _ k ih1 _ =>
    intro g ω r; subst g; simp only [erase] at r
    cases r with
    | gcase r => exact lift (ih1 rfl r) fun c => c.elim
    | gmatch v hn =>
      obtain ⟨g, hg, hle⟩ := SGen.complete h1 rfl v
      obtain ⟨d, hd⟩ := hg.ne
      obtain ⟨i, σ, a⟩ := b.exhaustive v (hg.pv hd) (mem_le _ _ (k _ d (hle _ d hd)))
      exact absurd a (hn i σ)
  | gcaseOm w _ _ _ _ ih1 _ =>
    intro g ω r; subst g; simp only [erase] at r
    cases r with
    | gcase r => exact lift (ih1 rfl r) fun c => c.elim
    | gmatch v hn => exact ⟨w, .inr ⟨rfl, id⟩⟩
  | @projOm Γ i e n ts w h1 h2 ih1 ih2 =>
    intro g ω r; subst g; simp only [erase] at r
    generalize he : erase e = e0 at r
    cases r with
    | projL r => exact lift (ih1 rfl r) fun c => c.1
    | projR _ r => subst he; exact lift (ih2 rfl r) fun c => c.2
    | range => exact ⟨w, .inl rfl⟩
    | notTuple _ v hn =>
      subst he
      obtain ⟨m, vs, e⟩ := h2.has v .tupTop fun p d m => by
        simp only [mem] at m; obtain ⟨ds, rfl, _⟩ := m; exact ⟨_, ds, rfl⟩
      exact absurd e (hn m vs)
  | @projTopOm Γ i e w h1 h2 ih1 ih2 =>
    intro g ω r; subst g; simp only [erase] at r
    generalize he : erase e = e0 at r
    cases r with
    | projL r => exact lift (ih1 rfl r) fun c => c.1
    | projR _ r => subst he; exact lift (ih2 rfl r) fun c => c.2
    | range => exact ⟨w, .inl rfl⟩
    | notTuple _ v hn =>
      subst he
      obtain ⟨m, vs, e⟩ := h2.has v .tupTop .refl
      exact absurd e (hn m vs)

/-! ### Soundness -/

/-- `v : t` for the values of Theorems 2.3 and 2.4: some marking of `v` has type `t` in ⊢s¬. -/
def ValTy (O : Type) (om : Bool) (v : Tm) (t : Ty) : Prop :=
  ∃ m : MTm, erase m = v ∧ SE O om [] m t

/-- For a constant (a value without λ), `v : t` is ∅ ⊢s v : t, derived without ω-rules. -/
theorem valTy_lamFree {v t} (hv : IsVal v) (l : LamFree v) :
    ValTy O om v t ↔ StaticJ O [] v t := by
  constructor
  · rintro ⟨m, rfl, h⟩
    obtain ⟨g, hg, hle⟩ := SGen.complete h rfl hv
    refine .sub ?_ hle
    clear hle h hv
    induction hg with
    | cst => exact .cst
    | lam | lamNeg => exact l.elim
    | tup _ ih => exact .tup fun i => ih i (l i)
  · intro h
    refine ⟨embed v, erase_embed v, ?_⟩
    obtain ⟨g, hg, hle⟩ := SGen.complete (h.toSE rfl) rfl (by rwa [erase_embed])
    refine .sub ?_ hle
    have l' : LamFree (erase (embed v)) := by rwa [erase_embed]
    clear hle h hv
    generalize embed v = m at hg l'
    induction hg with
    | cst => exact .cst
    | lam | lamNeg => exact l'.elim
    | tup _ ih => exact .tup fun i => ih i (l' i)

theorem static_safety {e t} (c : Closed e) (h : Typing O false om [] e t) :
    Diverges e ∨ (om = true ∧ ∃ e' ω, Steps e e' ∧ Err e' ω ∧
        (ω = .outOfRange ∨ (ω = .caseClause ∧ ¬ Plain e))) ∨
      ∃ v, Steps e v ∧ IsVal v ∧ ValTy O om v t := by
  let P : Tm → Prop := fun e => Closed e ∧ ValTy O om e t
  have pres : ∀ e e', P e → Step e e' → P e' := by
    rintro _ e' ⟨c, m, rfl, h⟩ s
    obtain ⟨m', k, rfl⟩ := lift_step m s
    exact ⟨s.closed c, m', rfl, static_preservation h rfl c k⟩
  have start : P e := ⟨c, embed e, erase_embed e, h.toSE rfl⟩
  rcases trichotomy (P := P) pres (fun e p => progress p.1) start with h | ⟨e', ω, s, k⟩ | ⟨v, s, hv, p⟩
  · exact .inl h
  · have p : P e' ∧ (Plain e → Plain e') := by
      clear k h c
      induction s with
      | refl => exact ⟨start, id⟩
      | head s _ ih => exact ⟨(ih (pres _ _ start s)).1, fun k => (ih (pres _ _ start s)).2 (s.plain k)⟩
    obtain ⟨⟨_, m, rfl, h⟩, pl⟩ := p
    obtain ⟨w, hω⟩ := static_failures h rfl k
    exact .inr (.inl ⟨w, _, ω, s, k, hω.imp id fun h => ⟨h.1, fun c => h.2 (pl c)⟩⟩)
  · exact .inr (.inr ⟨v, s, hv, p.2⟩)

/-- **Theorem 2.3 (Soundness)** and Theorem "Static Soundness" of Section 3: without ω-rules, a
well-typed expression, with or without guards, reduces to a value of its type or diverges. -/
theorem static_soundness {e t} (c : Closed e) (h : StaticJ O [] e t) :
    (∃ v, Steps e v ∧ IsVal v ∧ ValTy O false v t) ∨ Diverges e := by
  rcases static_safety c h with h | ⟨w, _⟩ | h
  · exact .inr h
  · cases w
  · exact .inl h

/-- **Theorem 2.4 (ω-Soundness)**, for the expressions of Section 2: with ω-rules, the only
possible failure is an out-of-range projection. -/
theorem omega_soundness {e t} (c : Closed e) (p : Plain e) (h : StaticOmJ O [] e t) :
    Diverges e ∨ (∃ v, Steps e v ∧ IsVal v ∧ ValTy O true v t) ∨
      ∃ e', Steps e e' ∧ Err e' .outOfRange := by
  rcases static_safety c h with h | ⟨_, e', ω, s, k, rfl | ⟨_, n⟩⟩ | h
  · exact .inl h
  · exact .inr (.inr ⟨e', s, k⟩)
  · exact absurd p n
  · exact .inr (.inl h)

/-- **Theorem "ω-Soundness" of Section 3**, for all expressions: the only possible failures are
out-of-range projections and case expressions without an accepting clause. -/
theorem guard_omega_soundness {e t} (c : Closed e) (h : StaticOmJ O [] e t) :
    Diverges e ∨ (∃ v, Steps e v ∧ IsVal v ∧ ValTy O true v t) ∨
      ∃ e', Steps e e' ∧ (Err e' .outOfRange ∨ Err e' .caseClause) := by
  rcases static_safety c h with h | ⟨_, e', ω, s, k, rfl | ⟨rfl, _⟩⟩ | h
  · exact .inl h
  · exact .inr (.inr ⟨e', s, .inl k⟩)
  · exact .inr (.inr ⟨e', s, .inr k⟩)
  · exact .inr (.inl h)

end CoreElixir
