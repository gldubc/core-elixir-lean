import CoreElixir.StaticSafety
import CoreElixir.GuardCorrect
import CoreElixir.Faithful
/-!
# Statements in the form of the paper

The proofs of soundness use lemmas about generators and points of the domain, which are often more
general than the lemmas of the appendix. This file states the latter as the paper does.
-/
namespace CoreElixir
variable {O : Type} {om : Bool}

/-! ### Primality -/

/-- Static arrow atoms of arity n -/
def AtomN (n : Nat) (a : Ty) : Prop :=
  (∃ (c : Fin n → Ty) (d : Ty), (∀ i, (c i).Static) ∧ d.Static ∧ a = .arr c d) ∨
    n = 1 ∧ ∃ c d : Ty, c.Static ∧ d.Static ∧ a = .sarr c d

theorem AtomN.pairs {n : Nat} {a : Ty} (h : AtomN n a) :
    ∃ Q : ((Nat → O ⊕ D O) × Option (D O)) → Prop,
      ∀ d, mem true a d ↔ ∃ R, d = .fn n R ∧ ∀ r ∈ R, Q r := by
  obtain ⟨c, d, _, _, rfl⟩ | ⟨rfl, c, d, _, _, rfl⟩ := h <;> exact ⟨_, fun d => by rw [mem]⟩
theorem AtomN.static {n : Nat} {a : Ty} (h : AtomN n a) : a.Static := by
  obtain ⟨c, d, h, k, rfl⟩ | ⟨rfl, c, d, h, k, rfl⟩ := h <;> exact ⟨h, k⟩

theorem atomic_inter {n : Nat} {K : List Ty} (hK : ∀ a ∈ K, AtomN n a) :
    Atomic (mem (O := O) true (.and (.funN n) (.bigAnd K))) := by
  refine ⟨n, fun r => ∀ a, ∀ h : a ∈ K, Classical.choose ((hK a h).pairs (O := O)) r, fun d => ?_⟩
  rw [mem_and, mem_bigAnd, mem]
  constructor
  · rintro ⟨⟨R, rfl⟩, h⟩
    refine ⟨R, rfl, fun r hr a ha => ?_⟩
    obtain ⟨R', e, k⟩ := (Classical.choose_spec ((hK a ha).pairs (O := O)) _).1 (h a ha)
    cases e; exact k r hr
  · rintro ⟨R, rfl, h⟩
    exact ⟨⟨R, rfl⟩, fun a ha => (Classical.choose_spec ((hK a ha).pairs (O := O)) _).2
      ⟨R, rfl, fun r hr => h r hr a ha⟩⟩

/-- Lemma "Primality". For `K = []`, the type on the left is function_n. -/
theorem arrow_primality {n : Nat} {K N : List Ty} (hK : ∀ a ∈ K, AtomN n a)
    (hN : ∀ a ∈ N, (∃ m, AtomN m a) ∨ a = .func ∨ ∃ m, a = .funN m) :
    (Sub O (.and (.funN n) (.bigAnd K)) (.bigOr N) ↔
      ∃ a ∈ N, Sub O (.and (.funN n) (.bigAnd K)) a) ∧
    (¬ Sub O (.and (.and (.funN n) (.bigAnd K)) (.bigAnd (N.map .neg))) .bot ↔
      ∀ a ∈ N, ¬ Sub O (.and (.funN n) (.bigAnd K)) a) := by
  have stN : ∀ a ∈ N, a.Static := fun a ha => by
    obtain ⟨m, h⟩ | rfl | ⟨m, rfl⟩ := hN a ha
    · exact h.static
    · trivial
    · trivial
  have stL : ∀ (p q : Bool) (d : D O), mem p (.and (.funN n) (.bigAnd K)) d →
      mem q (.and (.funN n) (.bigAnd K)) d := fun p q d m => by
    rw [mem_and, mem_bigAnd] at m ⊢
    exact ⟨by have := m.1; rw [mem] at this ⊢; exact this,
      fun a ha => by rw [mem_static a (hK a ha).static q p]; exact m.2 a ha⟩
  have key : (∀ a ∈ N, ¬ Sub O (.and (.funN n) (.bigAnd K)) a) →
      ∃ d : D O, mem true (.and (.funN n) (.bigAnd K)) d ∧ ∀ a ∈ N, ¬ mem true a d := by
    intro h
    have at_ : ∀ A ∈ N.map (mem (O := O) true), Atomic A := by
      simp only [List.forall_mem_map]
      intro a ha
      obtain ⟨m, k⟩ | rfl | ⟨m, rfl⟩ := hN a ha
      · exact ⟨m, k.pairs⟩
      · refine (h _ ha fun p d m => ?_).elim
        have := (mem_and.1 m).1
        simp only [mem] at this ⊢; exact ⟨n, this⟩
      · exact ⟨m, fun _ => True, fun d => by rw [mem]; simp⟩
    obtain ⟨d, hd, k⟩ := primality (atomic_inter hK) _ at_ (by
      simp only [List.forall_mem_map]
      exact fun a ha k => h a ha fun p d m => by
        rw [mem_static a (stN a ha) p true]; exact k d (stL _ _ _ m))
    exact ⟨d, hd, by simpa only [List.forall_mem_map] using k⟩
  constructor
  · constructor
    · intro h
      refine Classical.byContradiction fun c => ?_
      obtain ⟨d, hd, k⟩ := key fun a ha s => c ⟨a, ha, s⟩
      obtain ⟨a, ha, m⟩ := mem_bigOr.1 (h true d hd)
      exact k a ha m
    · rintro ⟨a, ha, h⟩ p d m; exact mem_bigOr.2 ⟨a, ha, h p d m⟩
  · constructor
    · intro h a ha s
      refine h fun p d m => ?_
      rw [mem_and, mem_bigAnd] at m
      have := m.2 _ (List.mem_map_of_mem ha)
      rw [mem_neg] at this
      exact (this (s _ d (stL _ _ _ m.1))).elim
    · intro h s
      obtain ⟨d, hd, k⟩ := key h
      refine mem_bot (s true d (mem_and.2 ⟨hd, mem_bigAnd.2 ?_⟩))
      simp only [List.forall_mem_map, mem_neg]
      exact fun a ha m => k a ha (by rwa [mem_static a (stN a ha) true (!true)])

/-! ### Constants (values without λ) -/

/-- The singleton type of a constant, tuples of constants included. -/
def cty : Tm → Ty
  | .cst c => .cst c
  | .tup vs => .tup fun i => cty (vs i)
  | _ => .bot

theorem cty_point : ∀ {v : Tm} {p q : Bool} {d d' : D O}, mem p (cty v) d → mem q (cty v) d' → d = d'
  | .cst _, _, _, _, _, h, h' => by simp only [cty, mem] at h h'; rw [h, h']
  | .tup vs, _, _, _, _, h, h' => by
    simp only [cty, mem] at h h'
    obtain ⟨ds, rfl, h⟩ := h; obtain ⟨ds', rfl, h'⟩ := h'
    rw [funext fun i => cty_point (h i) (h' i)]
  | .var _, _, _, _, _, h, _ | .lam _ _, _, _, _, _, h, _ | .app _ _, _, _, _, _, h, _
  | .proj _ _, _, _, _, _, h, _ | .add _ _, _, _, _, _, h, _ | .case _ _ _, _, _, _, _, h, _
  | .size _, _, _, _, _, h, _ | .gcase _ _ _ _, _, _, _, _, h, _ => (mem_bot h).elim

theorem Gen.cty {v g} (h : Gen O v g) (l : LamFree v) (d : D O) :
    mem true g d ↔ mem true (cty v) d := by
  induction h generalizing d with
  | cst => simp [CoreElixir.cty]
  | lam => exact l.elim
  | tup _ ih => simp [CoreElixir.cty, mem, fun i d => ih i (l i) d]
theorem SGen.cty {v : MTm} {g} (h : SGen O om v g) (l : LamFree (erase v)) (p : Bool) (d : D O) :
    mem p g d ↔ mem p (cty (erase v)) d := by
  induction h generalizing d with
  | cst => rfl
  | lam | lamNeg => exact l.elim
  | tup _ ih => simp only [erase, CoreElixir.cty, mem, fun i d => ih i (l i) d]

/-! ### The enriched static system: generators, dichotomy, canonical forms, progress -/

section
variable {v : MTm} {s t : Ty}

/-- Lemma "Generators" (1) -/
theorem generators_1 (hv : IsVal (erase v)) :
    SE O om [] v t ↔ ∃ g, SGen O om v g ∧ Sub O g t :=
  ⟨fun h => SGen.complete h rfl hv, fun ⟨_, h, k⟩ => .sub h.sound k⟩

/-- Lemma "Generators" (4) -/
theorem generators_4 (hv : IsVal (erase v)) (h : SE O om [] v s) (τ : Test) :
    (SE O om [] v τ.ty ↔ τ.Has (erase v)) ∧ (SE O om [] v (.neg τ.ty) ↔ ¬ τ.Has (erase v)) := by
  obtain ⟨g, hg, _⟩ := SGen.complete h rfl hv
  refine ⟨⟨fun k => k.has hv τ .refl, fun k => .sub hg.sound fun p d m => ?_⟩,
    ⟨fun k => k.has hv (.neg τ) .refl, fun k => .sub hg.sound fun p d m => ?_⟩⟩
  · exact (SGen.test τ p p hg m).1 k
  · exact mem_neg.2 fun m' => k ((SGen.test τ _ p hg m).2 m')

/-- Lemma "Generators" (5) -/
theorem generators_5 (hv : IsVal (erase v)) (st : t.Static) (h : SE O om [] v t) :
    SE O om [] (mark v) t := by
  obtain ⟨g, hg, hle⟩ := SGen.complete h rfl hv
  obtain ⟨g', hg', k⟩ := hg.mark
  exact .sub hg'.sound fun p d m => by
    rw [mem_static t st p true]; exact hle true d (k p d m)

theorem Typing.ofGen {dyn : Bool} {Γ : List Ty} {v : Tm} {s : Ty} (h : Typing O dyn om Γ v s) :
    dyn = false → Γ = [] → IsVal v → ∀ g, SGen O om (embed v) g → Typing O false om [] v g := by
  induction h with
  | cst => intro _ _ _ g hg; cases hg; exact .cst
  | lam n h sp _ => intro e e' _ g hg; subst e e'; cases hg; exact .lam n h sp
  | tup _ ih =>
    intro e e' hv g hg
    cases hv with | tup hv => cases hg with | tup hg => exact .tup fun i => ih i e e' (hv i) _ (hg i)
  | sub _ _ ih => exact ih
  | lamDyn d | lamStar d => intro e; rw [d] at e; cases e
  | _ => intro _ _ hv; cases hv

/-- Lemma "Generators" (6): for a value that ⊢s types, the marks add no type. -/
theorem generators_6 {v : Tm} (hv : IsVal v) (h : Typing O false om [] v s) :
    SE O om [] (embed v) t ↔ Typing O false om [] v t := by
  refine ⟨fun k => ?_, fun k => k.toSE rfl⟩
  obtain ⟨g, hg, hle⟩ := SGen.complete k rfl (by rwa [erase_embed])
  exact .sub (h.ofGen rfl rfl hv g hg) hle

/-- Lemma "Generators" (6), for constants: v : t if and only if v ≤ t. -/
theorem generators_6_cst {v : Tm} (hv : IsVal v) (l : LamFree v) :
    StaticJ O [] v t ↔ Sub O (cty v) t := by
  have ex : ∀ {v : Tm}, IsVal v → LamFree v → StaticJ O [] v (cty v) := by
    intro v hv l
    induction hv with
    | cst => exact .cst
    | lam => exact l.elim
    | tup _ ih => exact .tup fun i => ih i (l i)
  refine ⟨fun h => ?_, fun h => .sub (ex hv l) h⟩
  obtain ⟨g, hg, hle⟩ := SGen.complete (h.toSE rfl) rfl (by rwa [erase_embed])
  have l' : LamFree (erase (embed v)) := by rwa [erase_embed]
  exact fun p d m => hle p d ((hg.cty l' p d).2 (by rwa [erase_embed]))

/-- Lemma "Dichotomy" -/
theorem static_dichotomy (hv : IsVal (erase v)) (h : SE O om [] (mark v) s) (st : t.Static) :
    SE O om [] (mark v) t ∨ SE O om [] (mark v) (.neg t) := by
  obtain ⟨g, hg, _⟩ := SGen.complete h rfl (by rwa [erase_mark])
  obtain ⟨g, hg, k | k⟩ := sdichotomy v ⟨g, hg⟩ t true
  · exact .inl (.sub hg.sound fun p d m => by
      rw [mem_static t st p true]; exact k d (hg.flat p true d m))
  · exact .inr (.sub hg.sound fun p d m => mem_neg.2 (by
      rw [mem_static t st (!p) true]; exact k d (hg.flat p true d m)))

/-- Corollary "Selection" -/
theorem selection {l : List Ty} (hv : IsVal (erase v)) (st : ∀ t ∈ l, t.Static)
    (h : SE O om [] (mark v) (.bigOr l)) : ∃ t ∈ l, SE O om [] (mark v) t := by
  refine Classical.byContradiction fun c => ?_
  have k : SE O om [] (mark v) (.bigAnd (l.map .neg)) := .bigAnd (.sub h .top) (by
    simp only [List.forall_mem_map]
    exact fun t ht => (static_dichotomy hv h (st t ht)).resolve_left fun k => c ⟨t, ht, k⟩)
  obtain ⟨g, hg, hle⟩ := SGen.complete (.and h k) rfl (by rwa [erase_mark])
  obtain ⟨d, hd⟩ := hg.ne
  have := mem_and.1 (hle _ d hd)
  obtain ⟨t, ht, m⟩ := mem_bigOr.1 this.1
  have n := mem_bigAnd.1 this.2 _ (List.mem_map_of_mem ht)
  exact mem_neg.1 n (by rwa [mem_static t (st t ht) (!false) false])

/-- Lemma "Canonical forms" (1) -/
theorem canonical_arr {n : Nat} {ts : Fin n → Ty} (hv : IsVal (erase v))
    (h : SE O om [] v (.arr ts t)) :
    ∃ (b : Bool) (I : List (Arrow n)) (e : MTm), v = .lam b I e ∧ Sub O (.arrs I) (.arr ts t) := by
  obtain ⟨I, e, k⟩ := h.has hv (.funN n) fun p d m => by
    simp only [Test.ty, mem] at m ⊢; obtain ⟨R, rfl, _⟩ := m; exact ⟨R, rfl⟩
  cases v <;> simp only [erase, reduceCtorEq] at k
  cases k; exact ⟨_, _, _, rfl, (canon_arr h).2.2⟩

/-- Lemma "Canonical forms" (2) -/
theorem canonical_otup {n : Nat} {ts : Fin n → Ty} (hv : IsVal (erase v))
    (h : SE O om [] v (.otup ts)) : ∃ (m : Nat) (vs : Fin m → MTm) (l : n ≤ m), v = .tup vs ∧
      ∀ j, SE O om [] (vs (j.castLE l)) (ts j) := by
  obtain ⟨m, ws, k⟩ := h.has hv .tupTop fun p d m => by
    simp only [Test.ty, mem] at m ⊢; obtain ⟨n, ds, _, rfl, _⟩ := m; exact ⟨n, ds, rfl⟩
  cases v <;> simp only [erase, reduceCtorEq] at k
  next m' vs =>
  obtain ⟨gs, hgs, hle⟩ := SGen.tup_inv h hv
  have l : n ≤ m' := by
    obtain ⟨d, hd⟩ := (SGen.tup hgs).ne
    have := hle _ d hd
    simp only [mem] at hd this
    obtain ⟨_, rfl, _⟩ := hd; obtain ⟨_, _, l, e, _⟩ := this; cases e; exact l
  refine ⟨m', vs, l, rfl, fun j => .sub (hgs _).sound fun p d hd => ?_⟩
  obtain ⟨ds, rfl, k⟩ := SGen.points hgs (j.castLE l) hd
  have := hle p _ k
  simp only [mem] at this
  obtain ⟨_, _, _, e, k⟩ := this; cases e; exact k j
theorem canonical_tup {n : Nat} {ts : Fin n → Ty} (hv : IsVal (erase v))
    (h : SE O om [] v (.tup ts)) :
    ∃ vs : Fin n → MTm, v = .tup vs ∧ ∀ j, SE O om [] (vs j) (ts j) := by
  obtain ⟨m, vs, l, rfl, k⟩ := canonical_otup hv (.sub h fun p d m => by
    simp only [mem] at m ⊢; obtain ⟨ds, rfl, m⟩ := m; exact ⟨n, ds, Nat.le_refl _, rfl, m⟩)
  obtain ⟨gs, hgs, hle⟩ := SGen.tup_inv h hv
  obtain ⟨d, hd⟩ := (SGen.tup hgs).ne
  have := hle _ d hd
  simp only [mem] at hd this
  obtain ⟨_, rfl, _⟩ := hd; obtain ⟨_, e, _⟩ := this; cases e
  exact ⟨vs, rfl, k⟩

/-- Lemma "Static Progress" -/
theorem static_progress {e : MTm} (c : Closed (erase e)) (h : SE O om [] e t) :
    IsVal (erase e) ∨ (∃ e', MStep e e') ∨ (om = true ∧ ∃ ω, Err (erase e) ω ∧
      (ω = .outOfRange ∨ (ω = .caseClause ∧ ¬ Plain (erase e)))) := by
  rcases progress c with h | ⟨_, s⟩ | ⟨ω, k⟩
  · exact .inl h
  · obtain ⟨m, s, _⟩ := lift_step e s; exact .inr (.inl ⟨m, s⟩)
  · obtain ⟨w, k'⟩ := static_failures h rfl k; exact .inr (.inr ⟨w, ω, k, k'⟩)
end

/-! ### The enriched weak system -/

section
variable {v : Tm} {s t : Ty} (hv : IsVal v) (c : Closed v)
include hv c

/-- Lemma "Weak generators" (1) -/
theorem weak_generators_1 : WeakE O [] v t ↔ ∃ g, Gen O v g ∧ Sub O g t := by
  refine ⟨fun h => ?_, fun ⟨_, h, k⟩ => .sub (weakE_iff.2 (h.sound c)) k⟩
  obtain ⟨g, hg, hle⟩ := Gen.complete (weakE_iff.1 h) hv c
  exact ⟨g, hg, hg.sub hle⟩

/-- Lemma "Weak generators" (2) -/
theorem weak_generators_2 (h : WeakE O [] v t) : ¬ Sub O t.up .bot := by
  obtain ⟨g, hg, hle⟩ := Gen.complete (weakE_iff.1 h) hv c
  obtain ⟨d, hd⟩ := hg.ne
  exact fun k => mem_bot (k true d (by rw [Ty.up, mem_mat]; exact hle d hd))

/-- Lemma "Weak generators" (3) -/
theorem weak_generators_3 (τ : Test) :
    (WeakE O [] v τ.ty ↔ τ.Has v) ∧ (WeakE O [] v (.neg τ.ty) ↔ ¬ τ.Has v) := by
  have has : ∀ σ : Test, WeakE O [] v σ.ty → σ.Has v := fun σ h => by
    obtain ⟨g, hg, hle⟩ := Gen.complete (weakE_iff.1 h) hv c
    obtain ⟨d, hd⟩ := hg.ne
    exact (Gen.test σ true hg hd).2 (hle d hd)
  have of : ∀ σ : Test, σ.Has v → WeakE O [] v σ.ty := fun σ h => by
    obtain ⟨g, hg⟩ := Gen.ex (O := O) hv
    exact (weak_generators_1 hv c).2 ⟨g, hg, hg.sub fun d m => (Gen.test σ true hg m).1 h⟩
  exact ⟨⟨has τ, of τ⟩, ⟨has (.neg τ), of (.neg τ)⟩⟩

/-- Lemma "Weak generators" (4) -/
theorem weak_generators_4 (l : LamFree v) :
    (WeakE O [] v t ↔ Sub O (cty v) t.up) ∧ (WeakE O [] v t ↔ WeakJ O [] v t) := by
  refine ⟨?_, lamFree_weakJ hv c l⟩
  obtain ⟨g, hg⟩ := Gen.ex (O := O) hv
  constructor
  · intro h
    obtain ⟨g, hg, hle⟩ := Gen.complete (weakE_iff.1 h) hv c
    intro p d m
    rw [Ty.up, mem_mat]
    obtain ⟨d', hd⟩ := hg.ne
    rw [cty_point m ((hg.cty l d').1 hd)]; exact hle d' hd
  · intro h
    refine (weak_generators_1 hv c).2 ⟨g, hg, hg.sub fun d m => ?_⟩
    have := h true d ((hg.cty l d).1 m)
    rwa [Ty.up, mem_mat] at this

/-- Lemma "Weak dichotomy" -/
theorem weak_dichotomy (st : t.Static) : WeakE O [] v t ∨ WeakE O [] v (.neg t) := by
  obtain ⟨g, hg, k | k⟩ := dichotomy (O := O) hv t true
  · exact .inl ((weak_generators_1 hv c).2 ⟨g, hg, hg.sub k⟩)
  · exact .inr ((weak_generators_1 hv c).2 ⟨g, hg, hg.sub fun d m => mem_neg.2 (by
      rw [mem_static t st (!true) true]; exact k d m)⟩)

/-- Corollary "gradual-soundness", last part: for a constant, the condition of Theorem 2.5 is
typability in the weak system. -/
theorem shape_cst (l : LamFree v) :
    (∀ s, WeakJ O [] v s → ¬ Sub O (.and s t) .bot) ↔ WeakJ O [] v t := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := Gen.ex (O := O) hv
    have ne : ∃ d : D O, mem true g d ∧ mem true t d := Classical.byContradiction fun no =>
      h g (hg.soundJ l) fun p d m => by
        have m : mem true (.and g t) d := by
          cases p
          · exact mem_le _ d m
          · exact m
        exact (no ⟨d, mem_and.1 m⟩).elim
    obtain ⟨d, h1, h2⟩ := ne
    refine .sub (hg.soundJ l) (hg.sub fun d' m => ?_)
    rwa [cty_point ((hg.cty l d').1 m) ((hg.cty l d).1 h1)]
  · intro h s hs k
    obtain ⟨g, hg, hle⟩ := Gen.complete (.and (weakE_iff.1 hs.toE) (weakE_iff.1 h.toE)) hv c
    obtain ⟨d, hd⟩ := hg.ne
    exact mem_bot (k true d (hle d hd))
end

/-- Corollary "gradual-soundness", for both hypotheses (⊢g is included in ⊢w). -/
theorem weak_soundness_shape {e t} (c : Closed e) (h : GradualJ O [] e t ∨ WeakJ O [] e t) :
    Diverges e ∨ (∃ e' ω, Steps e e' ∧ Err e' ω) ∨ ∃ v, Steps e v ∧ IsVal v ∧
      (∀ s, WeakJ O [] v s → ¬ Sub O (.and s t) .bot) ∧ (LamFree v → WeakJ O [] v t) := by
  rcases weak_soundness c (h.elim (·.toWeak) id) with h | h | ⟨v, st, hv, cv, hw⟩
  · exact .inl h
  · exact .inr (.inl h)
  · refine .inr (.inr ⟨v, st, hv, fun s hs k => ?_, fun l => (lamFree_weakJ hv cv l).1 hw⟩)
    obtain ⟨g, hg, hle⟩ := Gen.complete (.and (weakE_iff.1 hs.toE) (weakE_iff.1 hw)) hv cv
    obtain ⟨d, hd⟩ := hg.ne
    exact mem_bot (k true d (hle d hd))

/-! ### Patterns -/

/-- Lemma "Patterns" (1): v ∈ ⟅p⟆_Θ, on any point of v. -/
theorem patterns_1 {p : Pat} {v : Tm} {d : D O} {Θ : List Ty} {q : Bool} (h : PV v d) :
    mem q (acc p Θ) d ↔ ∃ σ δ, p.Match v σ ∧ PVs σ δ ∧ p.DMatch d δ ∧ EnvMem q Θ δ := by
  rw [mem_acc]
  constructor
  · rintro ⟨δ, hd, m⟩
    obtain ⟨σ, hm⟩ := hd.value h
    obtain ⟨δ', hd', hσ⟩ := hm.point h
    cases hd.det hd'
    exact ⟨σ, δ, hm, hσ, hd, m⟩
  · rintro ⟨σ, δ, _, _, hd, m⟩; exact ⟨δ, hd, m⟩

/-- Lemma "Patterns" (2), monotonicity -/
theorem patterns_2 {p : Pat} {Θ Θ' : List Ty}
    (h : ∀ k : Nat, Sub O (Θ'[k]?.getD .top) (Θ[k]?.getD .top)) : Sub O (acc p Θ') (acc p Θ) :=
  fun q d m => by
    obtain ⟨δ, hd, m⟩ := mem_acc.1 m
    exact mem_acc.2 ⟨δ, hd, fun k x e => h k q x (m k x e)⟩

/-- Lemma "Patterns" (2), materializations: `b` is ⇑ or ⇓. -/
theorem patterns_2_mat {p : Pat} {Θ : List Ty} (b : Bool) :
    Equiv O ((acc p Θ).mat b) (acc p (Θ.map (·.mat b))) := by
  have key : ∀ q (d : D O), mem q ((acc p Θ).mat b) d ↔ mem q (acc p (Θ.map (·.mat b))) d := by
    intro q d
    rw [mem_mat, mem_acc, mem_acc]
    refine exists_congr fun δ => and_congr Iff.rfl (forall_congr' fun k => forall_congr' fun x =>
      forall_congr' fun _ => ?_)
    rw [List.getElem?_map]
    cases Θ[k]? <;> simp [mem_mat]
  exact ⟨fun q d => (key q d).1, fun q d => (key q d).2⟩

/-! ### The two lemmas of Section 3 on accepted types

For the values of the two systems: `v : t` is SE for the static one and WeakE for the weak one. -/

section
variable {n : Nat} {t : Ty} {p : Fin n → Pat} {g : Fin n → Guard} {A : Fin n → List (Ty × Bool)}

/-- Lemma "Surely accepted types are sufficient", static system -/
theorem surely_sufficient {v : MTm} (hv : IsVal (erase v)) (h : SeqAcc O t p g A) {i : Fin n}
    {x : Ty × Bool} (hx : x ∈ A i) (b : x.2 = true) (k : SE O om [] v x.1) :
    ∃ σ, Accepts (erase v) (p i) (g i) σ := by
  obtain ⟨G, hG, hle⟩ := SGen.complete k rfl hv
  obtain ⟨d, hd⟩ := hG.ne
  exact (h i).sufficient hv (hG.pv hd) hx b (mem_le _ d (hle _ d hd))

/-- The same, weak system -/
theorem surely_sufficient_weak {v : Tm} (hv : IsVal v) (c : Closed v) (h : SeqAcc O t p g A)
    {i : Fin n} {x : Ty × Bool} (hx : x ∈ A i) (b : x.2 = true) (k : WeakE O [] v x.1) :
    ∃ σ, Accepts v (p i) (g i) σ := by
  obtain ⟨G, hG, hle⟩ := Gen.complete (weakE_iff.1 k) hv c
  obtain ⟨d, hd⟩ := hG.ne
  exact (h i).sufficient hv (hG.pv hd) hx b (hle d hd)

/-- Lemma "Possibly accepted types are necessary", static system -/
theorem possibly_necessary {v : MTm} (hv : IsVal (erase v)) (h : SeqAcc O t p g A) {i : Fin n}
    (k : SE O om [] v t) (hi : ∀ j, j < i → ∀ σ, ¬ Accepts (erase v) (p j) (g j) σ) {σ}
    (a : Accepts (erase v) (p i) (g i) σ) : ∃ x ∈ A i, SE O om [] v x.1 := by
  obtain ⟨G, hG, hle⟩ := SGen.complete k rfl hv
  obtain ⟨x, hx, m⟩ := h.necessary hv (F := hG.pts) (fun q d m => hle q d m) a hi
  exact ⟨x, hx, .sub hG.sound fun q d k => m q d k⟩

/-- The same, weak system -/
theorem possibly_necessary_weak {v : Tm} (hv : IsVal v) (c : Closed v) (h : SeqAcc O t p g A)
    {i : Fin n} (k : WeakE O [] v t) (hi : ∀ j, j < i → ∀ σ, ¬ Accepts v (p j) (g j) σ) {σ}
    (a : Accepts v (p i) (g i) σ) : ∃ x ∈ A i, WeakE O [] v x.1 := by
  obtain ⟨G, hG, hle⟩ := Gen.complete (weakE_iff.1 k) hv c
  obtain ⟨x, hx, m⟩ := h.necessary hv (F := hG.pts)
    (fun q d m => by obtain ⟨rfl, m⟩ := m; exact hle d m) a hi
  exact ⟨x, hx, .sub (weakE_iff.2 (hG.sound c)) (hG.sub fun d k => m true d ⟨rfl, k⟩)⟩
end

/-! ### Remark "Alternative design": separated interfaces -/

/-- t' = t⇓ ∨ (? ∧ (t⇑ \ ⋁ⱼ tⱼ⇓)) -/
def sepDom (Ts : List Ty) (t : Ty) : Ty :=
  .or t.down (.and .dyn (.diff t.up (.bigOr (Ts.map Ty.down))))

theorem mem_sepDom {Ts : List Ty} {t : Ty} {p : Bool} {d : D O} : mem p (sepDom Ts t) d ↔
    mem false t d ∨ (p = true ∧ mem true t d ∧ ∀ s ∈ Ts, ¬ mem false s d) := by
  simp only [sepDom, Ty.down, Ty.up, mem_or, mem_and, mem_diff, mem_dyn, mem_bigOr, List.mem_map, mem_mat]
  simp [mem_mat]

theorem sepDom_le {Ts : List Ty} {t : Ty} : Sub O (sepDom Ts t) t := fun p d m => by
  rcases mem_sepDom.1 m with h | ⟨rfl, h, _⟩
  · cases p
    · exact h
    · exact mem_le _ d h
  · exact h
/-- "nor the union of their domains" -/
theorem sepDom_union {Ts : List Ty} :
    Equiv O (.bigOr (Ts.map (sepDom Ts))) (.bigOr Ts) := by
  constructor <;> intro p d m <;> simp only [mem_bigOr, List.mem_map] at m ⊢
  · obtain ⟨_, ⟨t, ht, rfl⟩, m⟩ := m; exact ⟨t, ht, sepDom_le p d m⟩
  · obtain ⟨t, ht, m⟩ := m
    by_cases h : ∃ s ∈ Ts, mem false s d
    · obtain ⟨s, hs, h⟩ := h; exact ⟨_, ⟨s, hs, rfl⟩, mem_sepDom.2 (.inl h)⟩
    · cases p
      · exact (h ⟨t, ht, m⟩).elim
      · exact ⟨_, ⟨t, ht, rfl⟩, mem_sepDom.2 (.inr ⟨rfl, m, fun s hs k => h ⟨s, hs, k⟩⟩)⟩
/-- The interface {tᵢ' → sᵢ} is separated. -/
theorem sepDom_separated {L : List (Ty × Ty)} :
    Separated O (n := 1) (L.map fun x => (fun _ => sepDom (L.map (·.1)) x.1, x.2)) := by
  rintro _ hx _ hy ⟨ds, ⟨m1, m2⟩, m3⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hx
  obtain ⟨y, hy', rfl⟩ := List.mem_map.1 hy
  have m3 := (mem_sepDom.1 (m3 0)).resolve_right (by simp)
  rcases mem_sepDom.1 (m1 0) with h | ⟨_, _, h⟩
  · exact m2 fun i => mem_sepDom.2 (.inl (by rw [Fin.fin_one_eq_zero i]; exact h))
  · exact h _ (List.mem_map_of_mem hy') m3
/-- "when 𝕀 is separated, tᵢ' ≃ tᵢ for every i" -/
theorem sepDom_of_separated {L : List (Ty × Ty)}
    (h : Separated O (n := 1) (L.map fun x => (fun _ => x.1, x.2))) {x : Ty × Ty} (hx : x ∈ L) :
    Equiv O (sepDom (L.map (·.1)) x.1) x.1 := by
  refine ⟨sepDom_le, fun p d m => mem_sepDom.2 ?_⟩
  by_cases k : mem false x.1 d
  · exact .inl k
  · cases p
    · exact .inl m
    · refine .inr ⟨rfl, m, fun s hs k' => ?_⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hs
      exact h _ (List.mem_map_of_mem hx) _ (List.mem_map_of_mem hy)
        ⟨fun _ => d, ⟨fun _ => m, fun k'' => k (k'' 0)⟩, fun _ => k'⟩

end CoreElixir
