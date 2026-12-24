import CoreElixir.WeakBasic
/-!
# Generators and dichotomy

`Gen O v g`: `g` is a weak generator of the closed value `v`. The types of `v` are exactly
the supertypes of its generators (`Gen.sound`, `Gen.complete`).
-/
namespace CoreElixir
variable {O : Type}

/-- The judgment of the enriched system on a fixed expression. -/
abbrev Bd (O : Type) (e : Tm) : List Ty → Ty → Prop := fun Γ s => WeakE O Γ e s

theorem Io_spec {B : List Ty → Ty → Prop} {n : Nat} {I : List (Arrow n)} {x} (h : x ∈ Io B I) :
    B (List.ofFn x.1) x.2 ∧ x ∈ I := by
  unfold Io at h; split at h
  · next k => exact ⟨k x h, h⟩
  · simp at h
theorem Io_eq {B : List Ty → Ty → Prop} {n : Nat} {I : List (Arrow n)}
    (h : ∀ x ∈ I, B (List.ofFn x.1) x.2) :
    Io B I = I := by unfold Io; exact ite_eq_left h

theorem mem_arrsUp {n : Nat} {I : List (Arrow n)} {p : Bool} {d : D O} : mem p (arrsUp I) d ↔
    ∃ R, d = .fn n R ∧ ∀ r ∈ R, ∀ x ∈ I,
      (∀ i, inp (mem true (x.1 i)) (r.1 i)) → out (mem p x.2) r.2 := by
  simp only [arrsUp, mem_arrs, List.forall_mem_map, mem_mat]

section
variable {B : List Ty → Ty → Prop} {n : Nat} {I : List (Arrow n)}

/-- Only unary abstractions have strong arrows. -/
theorem Str.one {c d : Ty} (h : Str O B I c d) : n = 1 := by cases h; assumption

theorem Lk_iff {K : List (Ty × Ty)} {d : D O} (hn : ∀ k ∈ K, n = 1) :
    Lk O B I K d ↔ ∃ R, d = .fn n R ∧ ∀ r ∈ R,
    (∀ x ∈ Io B I, (∀ i, inp (mem true (x.1 i)) (r.1 i)) → out (mem true x.2) r.2) ∧
    ∀ k ∈ K, (inp (mem false k.1) (r.1 0) → out (mem true k.2) r.2) ∧
      (r.2 = none ∨ out (mem true k.2) r.2) := by
  unfold Lk; rw [mem_arrsUp]
  constructor
  · rintro ⟨⟨R, rfl, h⟩, k⟩
    refine ⟨R, rfl, fun r hr => ⟨h r hr, fun x hx => ?_⟩⟩
    have := k x hx; rw [mem] at this
    obtain ⟨R', e, h'⟩ := this; cases e; exact h' r hr
  · rintro ⟨R, rfl, h⟩
    refine ⟨⟨R, rfl, fun r hr => (h r hr).1⟩, fun k hk => ?_⟩
    obtain rfl := hn k hk
    rw [mem]; exact ⟨R, rfl, fun r hr => (h r hr).2 k hk⟩

theorem atomic_Lk {K : List (Ty × Ty)} (hK : ∀ k ∈ K, Str O B I k.1 k.2) : Atomic (Lk O B I K) :=
  ⟨_, _, fun _ => Lk_iff fun k hk => (hK k hk).one⟩

theorem Atom.atomic {a : Ty} (h : Atom a) : Atomic (mem (O := O) true a) := by
  obtain ⟨m, c, d, _, _, rfl⟩ | ⟨c, d, _, _, rfl⟩ := h
  · exact atomic_arr
  · exact atomic_sarr
theorem Atom.static {a : Ty} (h : Atom a) : a.Static := by
  obtain ⟨m, c, d, hc, hd, rfl⟩ | ⟨c, d, hc, hd, rfl⟩ := h <;> exact ⟨hc, hd⟩
end

noncomputable def lamGen (O : Type) {n : Nat} (I : List (Arrow n)) (e : Tm) (K : List (Ty × Ty))
    (N : List Ty) : Ty :=
  .and (.and (arrsUp (Io (Bd O e) I))
    (.and (.bigAnd (K.map fun k => .sarr k.1 k.2)) (.bigAnd (N.map .neg)))) .dyn

inductive Gen (O : Type) : Tm → Ty → Prop
  | cst : Gen O (.cst c) (.and (.cst c) .dyn)
  | lam {n : Nat} {I : List (Arrow n)} (K : List (Ty × Ty)) (N : List Ty) : (∀ k ∈ K, Str O (Bd O e) I k.1 k.2) →
      (∀ a ∈ N, Admissible O (Bd O e) I a) → Gen O (.lam I e) (lamGen O I e K N)
  | tup {n : Nat} {vs : Fin n → Tm} {gs : Fin n → Ty} : (∀ i, Gen O (vs i) (gs i)) →
      Gen O (.tup vs) (.and (.tup gs) .dyn)

theorem mem_sarrs {K : List (Ty × Ty)} {p : Bool} {d : D O} :
    mem p (.bigAnd (K.map fun k => .sarr k.1 k.2)) d ↔ ∀ k ∈ K, mem p (.sarr k.1 k.2) d := by
  simp only [mem_bigAnd, List.forall_mem_map]
theorem mem_negs {N : List Ty} {p : Bool} {d : D O} :
    mem p (.bigAnd (N.map .neg)) d ↔ ∀ a ∈ N, ¬ mem (!p) a d := by
  simp only [mem_bigAnd, List.forall_mem_map, mem_neg]

theorem mem_lamGen {n : Nat} {I : List (Arrow n)} {e K N} {d : D O} (hN : ∀ a ∈ N, Admissible O (Bd O e) I a) :
    mem true (lamGen O I e K N) d ↔ Lk O (Bd O e) I K d ∧ ∀ a ∈ N, ¬ mem true a d := by
  have : (∀ a ∈ N, ¬ mem false a d) ↔ ∀ a ∈ N, ¬ mem true a d :=
    forall_congr' fun a => forall_congr' fun h => by
      rw [mem_static a (hN a h).1.static false true]
  simp only [lamGen, mem_and, mem_dyn, and_true, mem_sarrs, mem_negs, Bool.not_true, this, Lk,
    and_assoc]

theorem Gen.lo {v g} {d : D O} (h : Gen O v g) : ¬ mem false g d := by
  cases h <;> simp [lamGen]

theorem Gen.sub {v g t} (h : Gen O v g) (k : ∀ d : D O, mem true g d → mem true t d) :
    Sub O g t := by
  intro p d m
  cases p
  · exact absurd m h.lo
  · exact k d m

theorem Gen.ex {v} (h : IsVal v) : ∃ g, Gen O v g := by
  induction h with
  | cst => exact ⟨_, .cst⟩
  | lam => exact ⟨_, .lam [] [] (by simp) (by simp)⟩
  | tup _ ih => exact ⟨_, .tup fun i => Classical.choose_spec (ih i)⟩

/-- Consequence of primality: the negated atoms of a generator are irrelevant below an
atomic predicate. -/
theorem lam_le {n : Nat} {I : List (Arrow n)} {e K N} {P : D O → Prop} (hP : Atomic P) (hK : ∀ k ∈ K, Str O (Bd O e) I k.1 k.2)
    (hN : ∀ a ∈ N, Admissible O (Bd O e) I a)
    (h : ∀ d, mem true (lamGen O I e K N) d → P d) : ∀ d, Lk O (Bd O e) I K d → P d := by
  refine Classical.byContradiction fun hc => ?_
  obtain ⟨d, hd, hn⟩ := primality (atomic_Lk hK)
    (P :: N.map (mem true))
    (by simp only [List.forall_mem_cons, List.forall_mem_map]
        exact ⟨hP, fun a ha => (hN a ha).1.atomic⟩)
    (by simp only [List.forall_mem_cons, List.forall_mem_map]
        exact ⟨hc, fun a ha => (hN a ha).2 K hK⟩)
  simp only [List.forall_mem_cons, List.forall_mem_map] at hn
  exact hn.1 (h d ((mem_lamGen hN).2 ⟨hd, hn.2⟩))

theorem Gen.ne {v g} (h : Gen O v g) : ∃ d : D O, mem true g d := by
  induction h with
  | @cst c => exact ⟨.cst c, by simp [mem]⟩
  | lam K N hK hN =>
    obtain ⟨d, hd, hn⟩ := primality (atomic_Lk hK) (N.map (mem true))
      (by simp only [List.forall_mem_map]; exact fun a ha => (hN a ha).1.atomic)
      (by simp only [List.forall_mem_map]; exact fun a ha => (hN a ha).2 K hK)
    simp only [List.forall_mem_map] at hn
    exact ⟨d, (mem_lamGen hN).2 ⟨hd, hn⟩⟩
  | tup _ ih =>
    refine ⟨.tup fun i => Classical.choose (ih i), ?_⟩
    simp only [mem_and, and_true, mem]
    exact ⟨_, rfl, fun i => Classical.choose_spec (ih i)⟩

theorem Gen.dir {v g g'} (h : Gen O v g) : Gen O v g' →
    ∃ g'', Gen O v g'' ∧ ∀ d : D O, mem true g'' d → mem true g d ∧ mem true g' d := by
  induction h generalizing g' with
  | cst => intro k; cases k; exact ⟨_, .cst, fun d m => ⟨m, m⟩⟩
  | lam K N hK hN =>
    intro k; cases k with
    | lam K' N' hK' hN' =>
      have hN2 : ∀ a ∈ N ++ N', Admissible O _ _ a :=
        fun a ha => (List.mem_append.1 ha).elim (hN a) (hN' a)
      refine ⟨_, .lam (K ++ K') (N ++ N')
        (fun a ha => (List.mem_append.1 ha).elim (hK a) (hK' a)) hN2, fun d m => ?_⟩
      rw [mem_lamGen hN2] at m
      rw [mem_lamGen hN, mem_lamGen hN']
      obtain ⟨⟨m1, m2⟩, m3⟩ := m
      exact ⟨⟨⟨m1, fun k hk => m2 k (by simp [hk])⟩, fun a ha => m3 a (by simp [ha])⟩,
        ⟨⟨m1, fun k hk => m2 k (by simp [hk])⟩, fun a ha => m3 a (by simp [ha])⟩⟩
  | tup _ ih =>
    intro k; cases k with
    | tup k =>
      refine ⟨_, .tup fun i => (Classical.choose_spec (ih i (k i))).1, fun d m => ?_⟩
      simp only [mem_and, and_true, mem] at m ⊢
      obtain ⟨ds, rfl, m⟩ := m
      have := fun i => (Classical.choose_spec (ih i (k i))).2 (ds i) (m i)
      exact ⟨⟨ds, rfl, fun i => (this i).1⟩, ds, rfl, fun i => (this i).2⟩

/-! ### Generators describe the types of closed values -/

theorem Weak.bigAnd {A : Tm → Ty → Prop} {Γ e} {l : List Ty} (h0 : Weak O A Γ e .top)
    (h : ∀ t ∈ l, Weak O A Γ e t) : Weak O A Γ e (.bigAnd l) := by
  induction l with
  | nil => exact h0
  | cons t l ih => exact .and (h t (by simp)) (ih fun s hs => h s (by simp [hs]))

theorem ax_lam {n : Nat} {I : List (Arrow n)} {e} {N : List Ty} (c : Closed (.lam I e))
    (hN : ∀ a ∈ N, Admissible O (Bd O e) I a) : Weak O (EAx O) [] (.lam I e)
      (.and (arrsUp (Io (Bd O e) I)) (.bigAnd (N.map .neg))) :=
  .ax ⟨n, I, e, rfl, c, N, hN, rfl⟩

theorem Str.sound {n : Nat} {I : List (Arrow n)} {e s u} (c : Closed (.lam I e)) (h : Str O (Bd O e) I s u) :
    Weak O (EAx O) [] (.lam I e) (.sarr s u) := by
  induction h with
  | mk K h1 _ _ _ hle hb ih =>
    subst h1
    refine .lamStar ?_ (weakE_iff.1 hb)
    have h1 : Weak O (EAx O) [] (.lam I e) (arrsUp (Io (Bd O e) I)) :=
      .sub (ax_lam (N := []) c (by simp)) .and_left
    have h2 := (Weak.bigAnd (l := K.map fun k => .sarr k.1 k.2) h1.top
      (by simp only [List.forall_mem_map]; exact ih))
    refine .sub ((Weak.and h1 h2).andDyn lamAx_E) (.of_dyn fun d m => hle d ?_)
    rw [mem_and, mem_sarrs] at m; exact m

theorem Gen.sound {v g} (h : Gen O v g) : Closed v → Weak O (EAx O) [] v g := by
  induction h with
  | cst => intro _; exact .cst
  | lam K N hK hN =>
    intro c
    refine Weak.andDyn lamAx_E ?_
    have h1 := ax_lam (N := N) c hN
    exact .and (.sub h1 .and_left) (.and (.bigAnd h1.top
      (by simp only [List.forall_mem_map]; exact fun k hk => (hK k hk).sound c))
      (.sub h1 .and_right))
  | tup _ ih => intro c; exact (Weak.tup fun i => ih i (c i)).andDyn lamAx_E

theorem Gen.complete {Γ v t} (h : Weak O (EAx O) Γ v t) : IsVal v → Closed v →
    ∃ g, Gen O v g ∧ ∀ d : D O, mem true g d → mem true t d := by
  induction h with
  | cst => intros; exact ⟨_, .cst, fun _ m => m⟩
  | unit =>
    intros; exact ⟨_, .tup (gs := fun _ => .top) (fun i => i.elim0), fun d m => by
      simp only [mem_and, and_true, mem] at m ⊢
      obtain ⟨ds, rfl, _⟩ := m; exact ⟨ds, rfl, fun i => i.elim0⟩⟩
  | tup _ ih =>
    intro v c
    cases v with
    | tup v =>
      refine ⟨_, .tup fun i => (Classical.choose_spec (ih i (v i) (c i))).1, fun d m => ?_⟩
      simp only [mem_and, and_true, mem] at m ⊢
      obtain ⟨ds, rfl, m⟩ := m
      exact ⟨ds, rfl, fun i => (Classical.choose_spec (ih i (v i) (c i))).2 _ (m i)⟩
  | @lam Γ e n I h _ =>
    intro _ c
    refine ⟨_, .lam [] [] (by simp) (by simp), fun d m => ?_⟩
    have e : Io (Bd O e) I = I := Io_eq fun x hx => weakE_iff.2 <| (h x hx).ctx (k := n) c
      fun i hi => List.getElem?_append_left (by rwa [List.length_ofFn])
    have := ((mem_lamGen (by simp)).1 m).1.1
    rwa [e] at this
  | lamDyn =>
    intros
    refine ⟨_, .lam [] [] (by simp) (by simp), fun d m => ?_⟩
    obtain ⟨R, rfl, _⟩ := mem_arrsUp.1 ((mem_lamGen (by simp)).1 m).1.1
    simp [mem]
  | @lamStar Γ e t s I h1 h2 ih _ =>
    intro v c
    obtain ⟨g, hg, hle⟩ := ih v c
    cases hg with
    | lam K N hK hN =>
      have hl := lam_le atomic_arr hK hN hle
      have hs : Str O (Bd O e) I t.down s.up := by
        refine .mk K rfl hK (static_mat _ _) (static_mat _ _) (fun r hr => ?_) (weakE_iff.2 ?_)
        · have : mem true (Ty.mat true (.arr1 t s)) r := by rw [mem_mat]; exact hl r hr
          exact this
        · refine .sub (h2.ctx (k := 1) (Γ' := [.dyn]) c ?_) (.of_dyn fun d m => ?_)
          · intro i hi; obtain rfl : i = 0 := by omega
            simp
          · simpa [mem_mat] using m
      refine ⟨_, .lam ((t.down, s.up) :: K) [] (by simpa using ⟨hs, fun a b => hK (a, b)⟩) (by simp),
        fun d m => ?_⟩
      have := ((mem_lamGen (by simp)).1 m).1.2 _ List.mem_cons_self
      have e : mem true (Ty.mat true (.sarr t s)) d := this
      rwa [mem_mat] at e
  | app | appDyn | appStar | proj | projInt | projTop | case | add | size | gcase | var => intro v; cases v
  | sub _ s ih => intro v c; obtain ⟨g, hg, h⟩ := ih v c; exact ⟨g, hg, fun d m => s true d (h d m)⟩
  | and _ _ ih1 ih2 =>
    intro v c
    obtain ⟨g, hg, h⟩ := ih1 v c
    obtain ⟨g', hg', h'⟩ := ih2 v c
    obtain ⟨k, hk, hd⟩ := hg.dir hg'
    exact ⟨k, hk, fun d m => mem_and.2 ⟨h d (hd d m).1, h' d (hd d m).2⟩⟩
  | ax h =>
    intro _ _
    obtain ⟨n, I, e, rfl, c, N, hN, rfl⟩ := h
    refine ⟨_, .lam [] N (by simp) hN, fun d m => ?_⟩
    simp only [lamGen, mem_and] at m ⊢
    exact ⟨m.1.1, m.1.2.2⟩

/-- Tests agree with types on generators. -/
theorem Gen.test : ∀ (τ : Test) {v g} (p : Bool) {d : D O}, Gen O v g → mem true g d →
    (τ.Has v ↔ mem p τ.ty d) := by
  have key : ∀ {v g} {d : D O}, Gen O v g → mem true g d →
      (∃ c, v = .cst c ∧ d = .cst c) ∨ (∃ (n : Nat) (I : List (Arrow n)) (e : Tm) (R : _), v = .lam I e ∧ d = .fn n R) ∨
      ∃ (n : Nat) (vs : Fin n → Tm) (gs : Fin n → Ty) (ds : Fin n → D O), v = .tup vs ∧
        d = .tup ds ∧ ∀ i, Gen O (vs i) (gs i) ∧ mem true (gs i) (ds i) := by
    intro v g d h m
    cases h with
    | @cst c => simp [mem] at m; exact .inl ⟨c, rfl, m⟩
    | @lam e n I K N hK hN =>
      obtain ⟨R, rfl, _⟩ := mem_arrsUp.1 ((mem_lamGen hN).1 m).1.1
      exact .inr (.inl ⟨n, I, e, R, rfl, rfl⟩)
    | tup h =>
      simp only [mem_and, and_true, mem] at m
      obtain ⟨ds, rfl, m⟩ := m
      exact .inr (.inr ⟨_, _, _, ds, rfl, rfl, fun i => ⟨h i, m i⟩⟩)
  intro τ
  induction τ with
  | or τ σ ih1 ih2 => intro v g p d h m; simp only [Test.Has, Test.ty, mem_or, ih1 p h m, ih2 p h m]
  | neg τ ih => intro v g p d h m; simp only [Test.Has, Test.ty, mem_neg, ih (!p) h m]
  | tup τs ih =>
    intro v g p d h m
    rcases key h m with ⟨c, rfl, rfl⟩ | ⟨n, I, e, R, rfl, rfl⟩ | ⟨n, vs, gs, ds, rfl, rfl, k⟩
    · simp [Test.Has, Test.ty, mem]
    · simp [Test.Has, Test.ty, mem]
    · simp only [Test.Has, Test.ty, mem]
      constructor
      · rintro ⟨vs', e, H⟩; cases e
        exact ⟨ds, rfl, fun i => (ih i p (k i).1 (k i).2).1 (H i)⟩
      · rintro ⟨ds', e, H⟩; cases e
        exact ⟨vs, rfl, fun i => (ih i p (k i).1 (k i).2).2 (H i)⟩
  | otup τs ih =>
    intro v g p d h m
    rcases key h m with ⟨c, rfl, rfl⟩ | ⟨n, I, e, R, rfl, rfl⟩ | ⟨n, vs, gs, ds, rfl, rfl, k⟩
    · simp [Test.Has, Test.ty, mem]
    · simp [Test.Has, Test.ty, mem]
    · simp only [Test.Has, Test.ty, mem]
      constructor
      · rintro ⟨n', vs', l, e, H⟩; cases e
        exact ⟨n, ds, l, rfl, fun i => (ih i p (k _).1 (k _).2).1 (H i)⟩
      · rintro ⟨n', ds', l, e, H⟩; cases e
        exact ⟨n, vs, l, rfl, fun i => (ih i p (k _).1 (k _).2).2 (H i)⟩
  | func =>
    intro v g p d h m
    rcases key h m with ⟨c, rfl, rfl⟩ | ⟨n, I, e, R, rfl, rfl⟩ | ⟨n, vs, gs, ds, rfl, rfl, k⟩
    · simp [Test.Has, Test.ty, mem]
    · simp only [Test.Has, Test.ty, mem]; exact ⟨fun _ => ⟨_, _, rfl⟩, fun _ => ⟨_, _, _, rfl⟩⟩
    · simp [Test.Has, Test.ty, mem]
  | funN m =>
    intro v g p d h m
    rcases key h m with ⟨c, rfl, rfl⟩ | ⟨n, I, e, R, rfl, rfl⟩ | ⟨n, vs, gs, ds, rfl, rfl, k⟩
    · simp [Test.Has, Test.ty, mem]
    · simp only [Test.Has, Test.ty, mem]
      constructor
      · rintro ⟨_, _, e⟩; cases e; exact ⟨_, rfl⟩
      · rintro ⟨_, e⟩; cases e; exact ⟨_, _, rfl⟩
    · simp [Test.Has, Test.ty, mem]
  | int | bool | atom | tupTop | cst =>
    intro v g p d h m
    rcases key h m with ⟨c, rfl, rfl⟩ | ⟨n, I, e, R, rfl, rfl⟩ | ⟨n, vs, gs, ds, rfl, rfl, k⟩
    · simp [Test.Has, Test.ty, mem]
    · simp [Test.Has, Test.ty, mem]
    · first
        | (simp [Test.Has, Test.ty, mem]; done)
        | (simp only [Test.Has, Test.ty, mem]
           exact ⟨fun _ => ⟨n, ds, rfl⟩, fun _ => ⟨n, vs, rfl⟩⟩)

/-! ### Dichotomy

Stated for any set `G` of types that plays the role of the generators of a value, so that the
static system can reuse it. -/

/-- Some type of `G` is included in `P` or disjoint from `P`. -/
def Decides (G : Ty → Prop) (P : D O → Prop) : Prop :=
  ∃ g, G g ∧ ((∀ d, mem true g d → P d) ∨ ∀ d, mem true g d → ¬ P d)

def Directed (O : Type) (G : Ty → Prop) : Prop := ∀ g g', G g → G g' →
  ∃ k, G k ∧ ∀ d : D O, mem true k d → mem true g d ∧ mem true g' d

/-- Induction on the Boolean structure of types; no disjunctive normal form. -/
theorem decides_aux {G : Ty → Prop} (hex : ∃ g, G g) (hdir : Directed O G)
    (base : ∀ (τ : Test) p, Decides (O := O) G (mem p τ.ty))
    (harr : ∀ (n : Nat) (ts : Fin n → Ty) s p, Decides (O := O) G (mem p (.arr ts s)))
    (hsarr : ∀ t s p, Decides (O := O) G (mem p (.sarr t s)))
    (htup : ∀ (n : Nat) (ts : Fin n → Ty) p, Decides (O := O) G (mem p (.tup ts)))
    (hotup : ∀ (n : Nat) (ts : Fin n → Ty) p, Decides (O := O) G (mem p (.otup ts))) :
    ∀ (t : Ty) (p : Bool), Decides (O := O) G (mem p t) := by
  intro t
  induction t with
  | int => exact base .int
  | bool => exact base .bool
  | atom => exact base .atom
  | func => exact base .func
  | funN m => exact base (.funN m)
  | tupTop => exact base .tupTop
  | cst c => exact base (.cst c)
  | dyn => intro p; obtain ⟨g, hg⟩ := hex; exact ⟨g, hg, by cases p <;> simp⟩
  | arr ts s _ _ => exact harr _ ts s
  | sarr t s _ _ => exact hsarr t s
  | tup ts _ => exact htup _ ts
  | otup ts _ => exact hotup _ ts
  | neg t ih =>
    intro p
    obtain ⟨g, hg, h | h⟩ := ih (!p)
    · exact ⟨g, hg, .inr fun d m => by rw [mem_neg]; exact fun k => k (h d m)⟩
    · exact ⟨g, hg, .inl fun d m => by rw [mem_neg]; exact h d m⟩
  | or t s iht ihs =>
    intro p
    obtain ⟨g, hg, h | h⟩ := iht p
    · exact ⟨g, hg, .inl fun d m => mem_or.2 (.inl (h d m))⟩
    · obtain ⟨g', hg', h' | h'⟩ := ihs p
      · exact ⟨g', hg', .inl fun d m => mem_or.2 (.inr (h' d m))⟩
      · obtain ⟨k, hk, hd⟩ := hdir _ _ hg hg'
        exact ⟨k, hk, .inr fun d m => by
          rw [mem_or]; exact fun q => q.elim (h d (hd d m).1) (h' d (hd d m).2)⟩

/-- The four structural cases for a tuple whose components satisfy the dichotomy. -/
theorem decides_tuple {G : Ty → Prop} {n : Nat} {Gi : Fin n → Ty → Prop}
    (ih : ∀ i t p, Decides (O := O) (Gi i) (mem p t))
    (hG : ∀ gs : Fin n → Ty, (∀ i, Gi i (gs i)) → ∃ g, G g ∧ ∀ d : D O, mem true g d →
      ∃ ds : Fin n → D O, d = .tup ds ∧ ∀ i, mem true (gs i) (ds i)) :
    (∀ (n' : Nat) (ts : Fin n' → Ty) s p, Decides (O := O) G (mem p (.arr ts s))) ∧
    (∀ t s p, Decides (O := O) G (mem p (.sarr t s))) ∧
    (∀ (n' : Nat) (ts : Fin n' → Ty) p, Decides (O := O) G (mem p (.tup ts))) ∧
    (∀ (n' : Nat) (ts : Fin n' → Ty) p, Decides (O := O) G (mem p (.otup ts))) := by
  obtain ⟨g0, hg0, h0⟩ : ∃ g, G g ∧ ∀ d : D O, mem true g d →
      ∃ ds : Fin n → D O, d = .tup ds := by
    obtain ⟨g, hg, h⟩ := hG _ fun i => (Classical.choose_spec (ih i .top true)).1
    exact ⟨g, hg, fun d m => (h d m).imp fun _ k => k.1⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n' ts s p
    exact ⟨g0, hg0, .inr fun d m => by obtain ⟨ds, rfl⟩ := h0 d m; simp [mem]⟩
  · intro t s p
    exact ⟨g0, hg0, .inr fun d m => by obtain ⟨ds, rfl⟩ := h0 d m; simp [mem]⟩
  · intro n' ts p
    by_cases hn : n' = n
    · subst hn
      have c := fun i => Classical.choose_spec (ih i (ts i) p)
      obtain ⟨g, hg, gen⟩ := hG _ fun i => (c i).1
      refine ⟨g, hg, ?_⟩
      by_cases h : ∀ i, ∀ d : D O, mem true (Classical.choose (ih i (ts i) p)) d → mem p (ts i) d
      · refine .inl fun d m => ?_
        obtain ⟨ds, rfl, m'⟩ := gen d m
        rw [mem]; exact ⟨ds, rfl, fun i => h i _ (m' i)⟩
      · obtain ⟨i, hi⟩ := Classical.not_forall.1 h
        refine .inr fun d m => ?_
        obtain ⟨ds, rfl, m'⟩ := gen d m
        rw [mem]; rintro ⟨ds', e, k⟩; cases e
        exact ((c i).2.resolve_left hi) _ (m' i) (k i)
    · exact ⟨g0, hg0, .inr fun d m => by
        obtain ⟨ds, rfl⟩ := h0 d m
        rw [mem]; rintro ⟨ds', e, _⟩; cases e; exact hn rfl⟩
  · intro m' ts p
    by_cases hn : m' ≤ n
    · let ts' : Fin n → Ty := fun i => if h : i.val < m' then ts ⟨i, h⟩ else .top
      have hts : ∀ i : Fin m', ts' (i.castLE hn) = ts i := by intro i; simp [ts']
      have c := fun i => Classical.choose_spec (ih i (ts' i) p)
      obtain ⟨g, hg, gen⟩ := hG _ fun i => (c i).1
      refine ⟨g, hg, ?_⟩
      by_cases h : ∀ i, ∀ d : D O, mem true (Classical.choose (ih i (ts' i) p)) d → mem p (ts' i) d
      · refine .inl fun d m => ?_
        obtain ⟨ds, rfl, m'⟩ := gen d m
        rw [mem]
        refine ⟨n, ds, hn, rfl, fun i => ?_⟩
        have := h (i.castLE hn) _ (m' _)
        rwa [hts] at this
      · obtain ⟨i, hi⟩ := Classical.not_forall.1 h
        refine .inr fun d m => ?_
        obtain ⟨ds, rfl, m'⟩ := gen d m
        rw [mem]; rintro ⟨n', ds', l, e, k⟩; cases e
        refine ((c i).2.resolve_left hi) _ (m' i) ?_
        simp only [ts']; split
        · next h => exact k ⟨i, h⟩
        · exact mem_top
    · exact ⟨g0, hg0, .inr fun d m => by
        obtain ⟨ds, rfl⟩ := h0 d m
        rw [mem]; rintro ⟨n', ds', l, e, _⟩; cases e; exact hn l⟩

/-- One type of `G` decides finitely many predicates. -/
theorem decide_all {G : Ty → Prop} (hex : ∃ g, G g) (hdir : Directed O G)
    (l : List (D O → Prop)) (hl : ∀ P ∈ l, Decides G P) : ∃ g, G g ∧ ∀ P ∈ l,
      (∀ d : D O, mem true g d → P d) ∨ ∀ d : D O, mem true g d → ¬ P d := by
  induction l with
  | nil => obtain ⟨g, hg⟩ := hex; exact ⟨g, hg, by simp⟩
  | cons t l ih =>
    obtain ⟨g, hg, h⟩ := ih fun P hP => hl P (by simp [hP])
    obtain ⟨g', hg', h'⟩ := hl t (by simp)
    obtain ⟨k, hk, hd⟩ := hdir _ _ hg hg'
    refine ⟨k, hk, fun s hs => ?_⟩
    rcases List.mem_cons.1 hs with rfl | hs
    · exact h'.imp (fun h d m => h d (hd d m).2) (fun h d m => h d (hd d m).2)
    · exact (h s hs).imp (fun h d m => h d (hd d m).1) (fun h d m => h d (hd d m).1)

theorem Gen.directed {v} : Directed O (Gen O v) := fun _ _ h k => h.dir k

/-- Lemma "Weak dichotomy". -/
theorem dichotomy {v} (hv : IsVal v) :
    ∀ (t : Ty) (p : Bool), Decides (O := O) (Gen O v) (mem p t) := by
  have base : ∀ {v}, IsVal v → ∀ (τ : Test) p, Decides (O := O) (Gen O v) (mem p τ.ty) := by
    intro v hv τ p
    obtain ⟨g, hg⟩ := Gen.ex (O := O) hv
    by_cases h : τ.Has v
    · exact ⟨g, hg, .inl fun d m => (Gen.test τ p hg m).1 h⟩
    · exact ⟨g, hg, .inr fun d m k => h ((Gen.test τ p hg m).2 k)⟩
  induction hv with
  | @cst c =>
    refine decides_aux (Gen.ex .cst) Gen.directed (base .cst) ?_ ?_ ?_ ?_ <;> intros <;>
      exact ⟨_, .cst, .inr fun d m => by simp [mem] at m; subst m; simp [mem]⟩
  | @lam n I e =>
    have atom : ∀ a, Atom a → Decides (O := O) (Gen O (.lam I e)) (mem true a) := by
      intro a ha
      by_cases h : ∃ K : List (Ty × Ty), (∀ k ∈ K, Str O (Bd O e) I k.1 k.2) ∧
          ∀ r, Lk O (Bd O e) I K r → mem true a r
      · obtain ⟨K, hK, h⟩ := h
        exact ⟨_, .lam K [] hK (by simp), .inl fun d m => h d ((mem_lamGen (by simp)).1 m).1⟩
      · have hN : ∀ b ∈ [a], Admissible O (Bd O e) I b := by
          simp only [List.mem_singleton, forall_eq]
          exact ⟨ha, fun K hK k => h ⟨K, hK, k⟩⟩
        exact ⟨_, .lam [] [a] (by simp) hN, .inr fun d m => ((mem_lamGen hN).1 m).2 a (by simp)⟩
    refine decides_aux (Gen.ex .lam) Gen.directed (base .lam) ?_ ?_ ?_ ?_
    · intro n ts s p
      have := atom (Ty.mat p (.arr ts s))
        (.inl ⟨_, _, _, fun i => static_mat _ _, static_mat _ _, rfl⟩)
      rwa [mem_mat] at this
    · intro t s p
      have := atom (Ty.mat p (.sarr t s)) (.inr ⟨_, _, static_mat _ _, static_mat _ _, rfl⟩)
      rwa [mem_mat] at this
    all_goals
      intro n ts p
      obtain ⟨g, hg⟩ := Gen.ex (O := O) (.lam (I := I) (e := e))
      refine ⟨g, hg, .inr fun d m => ?_⟩
      have := (Gen.test .func true hg m).1 ⟨_, I, e, rfl⟩
      simp only [Test.ty, mem] at this
      obtain ⟨_, R, rfl⟩ := this
      simp [mem]
  | @tup n vs hv ih =>
    obtain ⟨h1, h2, h3, h4⟩ := decides_tuple (G := Gen O (.tup vs)) ih fun gs hgs =>
      ⟨_, .tup hgs, fun d m => by simpa [mem] using m⟩
    exact decides_aux (Gen.ex (.tup hv)) Gen.directed (base (.tup hv)) h1 h2 h3 h4

theorem decide_list {v} (hv : IsVal v) (l : List Ty) : ∃ g, Gen O v g ∧ ∀ t ∈ l,
    (∀ d : D O, mem true g d → mem true t d) ∨ ∀ d : D O, mem true g d → ¬ mem true t d := by
  obtain ⟨g, hg, h⟩ := decide_all (O := O) (Gen.ex hv) Gen.directed (l.map (mem true))
    (by simp only [List.forall_mem_map]; exact fun t _ => dichotomy hv t true)
  exact ⟨g, hg, by simpa only [List.forall_mem_map] using h⟩

end CoreElixir
