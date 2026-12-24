import CoreElixir.GuardAnalysis
/-!
# Projections, accepted types and environments: their meaning

A value is described by its points: `PV v d` says that the point `d` of the domain has the shape
of `v`. Statements about guards are proved for one point at a time.
-/
namespace CoreElixir
variable {O : Type}

/-! ### Atoms and guards have at most one result -/

theorem AEval.det (h : AEval σ a v) : ∀ {w}, AEval σ a w → v = w := by
  induction h with
  | cst => intro _ k; cases k; rfl
  | var h => intro _ k; cases k with | var k => rw [h] at k; exact Option.some.inj k
  | tup _ ih => intro _ k; cases k with | tup k => congr 1; funext i; exact ih i (k i)
  | proj j _ _ ih1 ih2 =>
    intro _ k
    cases k with
    | proj j' k1 k2 =>
      cases ih2 k2
      have := ih1 k1
      simp only [Tm.cst.injEq, Cst.int.injEq] at this
      rw [show j = j' from Fin.ext (by omega)]
  | size _ ih => intro _ k; cases k with | size k => cases ih k; rfl

theorem GEval.det (h : GEval σ g b) : ∀ {b'}, GEval σ g b' → b = b' := by
  induction h with
  | isOf h e =>
    intro _ k; cases k with
    | isOf k e' => cases h.det k; exact Bool.eq_iff_iff.2 (e.trans e'.symm)
  | cmp h1 h2 e =>
    intro _ k; cases k with
    | cmp k1 k2 e' => cases h1.det k1; cases h2.det k2; exact Bool.eq_iff_iff.2 (e.trans e'.symm)
  | andT _ _ ih1 ih2 =>
    intro _ k; cases k with
    | andT _ k => exact ih2 k
    | andF k => cases ih1 k
  | andF _ ih =>
    intro _ k; cases k with
    | andT k _ => cases ih k
    | andF _ => rfl
  | orT _ ih =>
    intro _ k; cases k with
    | orT _ => rfl
    | orF k _ => cases ih k
  | orF _ _ ih1 ih2 =>
    intro _ k; cases k with
    | orT k => cases ih1 k
    | orF _ k => exact ih2 k

/-! ### Projections -/

def PMem (p : Bool) {n : Nat} (l : List (Fin n → Ty)) (ds : Fin n → D O) : Prop :=
  ∃ r ∈ l, ∀ i, mem p (r i) (ds i)

theorem mem_compl {p : Bool} {n : Nat} {ds : Fin n → D O} : ∀ {l : List (Fin n → Ty)},
    PMem p (compl l) ds ↔ ¬ PMem (!p) l ds
  | [] => by simp [PMem, compl]
  | r :: l => by
    have ih := mem_compl (p := p) (ds := ds) (l := l)
    have e : PMem (!p) (r :: l) ds ↔ (∀ i, mem (!p) (r i) (ds i)) ∨ PMem (!p) l ds := by
      simp [PMem]
    rw [e, not_or, ← ih]
    constructor
    · rintro ⟨_, hr, m⟩
      simp only [compl, List.mem_flatMap, List.mem_map] at hr
      obtain ⟨s, hs, i, _, rfl⟩ := hr
      have hi := m i
      simp only [upd, ite_true, mem_and, mem_neg] at hi
      refine ⟨fun h => hi.2 (h i), s, hs, fun j => ?_⟩
      have := m j
      simp only [upd] at this
      split at this
      · next e => subst e; exact (mem_and.1 this).1
      · exact this
    · rintro ⟨h, s, hs, m⟩
      obtain ⟨i, hi⟩ := Classical.not_forall.1 h
      refine ⟨upd s i (.and (s i) (.neg (r i))), ?_, fun j => ?_⟩
      · simp only [compl, List.mem_flatMap, List.mem_map]
        exact ⟨s, hs, i, List.mem_finRange i, rfl⟩
      · simp only [upd]; split
        · next e => subst e; exact mem_and.2 ⟨m _, mem_neg.2 hi⟩
        · exact m j

theorem mem_prods {n : Nat} (hn : 0 < n) {ds : Fin n → D O} : ∀ (t : Ty) (p : Bool),
    mem p t (.tup ds) ↔ PMem p (prods n t) ds
  | .int, _ | .bool, _ | .atom, _ | .func, _ | .cst _, _ | .arr _ _, _ | .sarr _ _, _ | .funN _, _ => by
    simp [prods, PMem, mem]
  | .tupTop, _ => by simp only [prods, PMem, mem]; simp
  | .dyn, p => by
    simp only [prods, PMem, mem_dyn, List.mem_singleton, exists_eq_left]
    exact ⟨fun h _ => h, fun h => h ⟨0, hn⟩⟩
  | .or t s, p => by
    rw [mem_or, mem_prods hn t p, mem_prods hn s p]
    simp only [prods, PMem, List.mem_append]
    constructor
    · rintro (⟨r, h, m⟩ | ⟨r, h, m⟩)
      · exact ⟨r, .inl h, m⟩
      · exact ⟨r, .inr h, m⟩
    · rintro ⟨r, h | h, m⟩
      · exact .inl ⟨r, h, m⟩
      · exact .inr ⟨r, h, m⟩
  | .neg t, p => by rw [mem_neg, mem_prods hn t (!p)]; exact mem_compl.symm
  | .tup (n := m) ts, p => by
    simp only [prods]
    by_cases h : n = m
    · subst h
      simp only [mem, dite_true, PMem, List.mem_singleton, exists_eq_left]
      constructor
      · rintro ⟨ds', e, m⟩; cases e; exact m
      · exact fun m => ⟨ds, rfl, m⟩
    · simp only [h, dite_false, PMem, List.not_mem_nil, false_and, exists_false, iff_false, mem]
      rintro ⟨ds', e, _⟩; cases e; exact h rfl
  | .otup (n := m) ts, p => by
    simp only [prods]
    by_cases h : m ≤ n
    · simp only [mem, h, ite_true, PMem, List.mem_singleton, exists_eq_left]
      constructor
      · rintro ⟨n', ds', l, e, m'⟩ i; cases e
        split
        · next hi => exact m' ⟨i.val, hi⟩
        · simp
      · intro m'
        refine ⟨n, ds, h, rfl, fun i => ?_⟩
        have := m' (i.castLE h)
        simpa using this
    · simp only [h, ite_false, PMem, List.not_mem_nil, false_and, exists_false, iff_false, mem]
      rintro ⟨n', ds', l, e, _⟩; cases e; exact h l

theorem compl_static {n : Nat} : ∀ {l : List (Fin n → Ty)}, (∀ r ∈ l, ∀ i, (r i).Static) →
    ∀ r ∈ compl l, ∀ i, (r i).Static
  | [], _, r, hr, i => by
    simp only [compl, List.mem_singleton] at hr; subst hr; exact ⟨trivial, trivial⟩
  | s :: l, h, r, hr, j => by
    simp only [compl, List.mem_flatMap, List.mem_map] at hr
    obtain ⟨s', hs, i, _, rfl⟩ := hr
    have ih := compl_static (fun r hr => h r (by simp [hr])) s' hs
    simp only [upd]; split
    · exact ⟨ih i, h s (by simp) i⟩
    · exact ih j

theorem prods_static {n : Nat} : ∀ (t : Ty), t.Static → ∀ r ∈ prods n t, ∀ i, (r i).Static
  | .int, _, _, h, _ | .bool, _, _, h, _ | .atom, _, _, h, _ | .func, _, _, h, _
  | .cst _, _, _, h, _ | .arr _ _, _, _, h, _ | .sarr _ _, _, _, h, _
  | .funN _, _, _, h, _ => by simp [prods] at h
  | .tupTop, _, r, h, i => by
    simp only [prods, List.mem_singleton] at h; subst h; exact ⟨trivial, trivial⟩
  | .or t s, st, r, h, i => by
    simp only [prods, List.mem_append] at h
    exact h.elim (fun h => prods_static t st.1 r h i) (fun h => prods_static s st.2 r h i)
  | .neg t, st, r, h, i => compl_static (prods_static t st) r h i
  | .tup (n := m) ts, st, r, h, i => by
    simp only [prods] at h; split at h
    · simp only [List.mem_singleton] at h; subst h; exact st _
    · simp at h
  | .otup (n := m) ts, st, r, h, i => by
    simp only [prods] at h; split at h
    · simp only [List.mem_singleton] at h; subst h; simp only
      split
      · exact st _
      · exact ⟨trivial, trivial⟩
    · simp at h

theorem mem_projS {n : Nat} {i : Fin n} {t : Ty} (st : t.Static) {p : Bool} {d : D O} :
    mem p (projS O i t) d ↔ ∃ ds : Fin n → D O, ds i = d ∧ mem true t (.tup ds) := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  simp only [projS, mem_bigOr, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨r, ⟨hr, ne⟩, rfl⟩, m⟩
    refine ⟨upd (fun j => Classical.choose (ne j)) i d, by simp [upd], ?_⟩
    refine (mem_prods hn t true).2 ⟨r, hr, fun j => ?_⟩
    simp only [upd]; split
    · next e => subst e; rwa [mem_static _ (prods_static t st r hr _) true p]
    · exact Classical.choose_spec (ne j)
  · rintro ⟨ds, rfl, m⟩
    obtain ⟨r, hr, m⟩ := (mem_prods hn t true).1 m
    exact ⟨_, ⟨r, ⟨hr, fun j => ⟨_, m j⟩⟩, rfl⟩, by
      rw [mem_static _ (prods_static t st r hr _) p true]; exact m i⟩

/-- πᵢ(t) is the set of the i-th components of the n-tuples of t, on both materializations:
it is the least type s such that t ≤ {𝟙, …, s, …, 𝟙}. -/
theorem mem_projTy {n : Nat} {i : Fin n} {t : Ty} {p : Bool} {d : D O} :
    mem p (projTy O i t) d ↔ ∃ ds : Fin n → D O, ds i = d ∧ mem p t (.tup ds) := by
  simp only [projTy, mem_or, mem_and, mem_dyn, mem_projS (static_mat _ _), mem_mat]
  cases p
  · simp
  · simp only [true_and]
    exact ⟨fun h => h.elim (fun ⟨ds, e, m⟩ => ⟨ds, e, mem_le _ _ m⟩) id, .inr⟩

/-! ### Indices in concatenations -/

theorem flatMap_get {α β : Type _} (f : α → List β) : ∀ (l : List α) (i : Nat) (h : i < l.length)
    (k : Nat), k < (f l[i]).length →
    (l.flatMap f)[((l.take i).map fun a => (f a).length).sum + k]? = (f l[i])[k]?
  | a :: l, 0, _, k, hk => by
    simp only [List.flatMap_cons, List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add]
    exact List.getElem?_append_left hk
  | a :: l, i + 1, h, k, hk => by
    have ih := flatMap_get f l i (by simpa using h) k hk
    simp only [List.flatMap_cons, List.take_succ_cons, List.map_cons, List.sum_cons]
    rw [List.getElem?_append_right (by omega)]
    rw [show (f a).length + ((l.take i).map fun a => (f a).length).sum + k - (f a).length =
      ((l.take i).map fun a => (f a).length).sum + k by omega]
    exact ih

theorem flatMap_cov {α β : Type _} (f : α → List β) : ∀ (l : List α) (K : Nat),
    K < (l.flatMap f).length → ∃ (i : Nat) (h : i < l.length) (k : Nat), k < (f l[i]).length ∧
      K = ((l.take i).map fun a => (f a).length).sum + k
  | [], K, h => by simp at h
  | a :: l, K, h => by
    by_cases hk : K < (f a).length
    · exact ⟨0, by simp, K, hk, by simp⟩
    · simp only [List.flatMap_cons, List.length_append] at h
      obtain ⟨i, hi, k, hk', e⟩ := flatMap_cov f l (K - (f a).length) (by omega)
      refine ⟨i + 1, by simpa using hi, k, hk', ?_⟩
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons]; omega

section
variable {n : Nat} {ps : Fin n → Pat} {β : Type _} {f : Fin n → List β}
  (hl : ∀ i, (f i).length = (ps i).vars)
include hl
theorem fin_get (i : Fin n) {k : Nat} (hk : k < (ps i).vars) :
    ((List.finRange n).flatMap f)[off ps i + k]? = (f i)[k]? := by
  have := flatMap_get f (List.finRange n) i.val (by simp) k (by simpa [hl] using hk)
  simpa [hl, off] using this
theorem fin_length : ((List.finRange n).flatMap f).length = (Pat.tup ps).vars := by
  simp only [List.length_flatMap, Pat.vars, hl]
end
theorem fin_cov {n : Nat} {ps : Fin n → Pat} {K : Nat} (h : K < (Pat.tup ps).vars) :
    ∃ (i : Fin n) (k : Nat), k < (ps i).vars ∧ K = off ps i + k := by
  have hl : ∀ i, (List.replicate (ps i).vars ()).length = (ps i).vars := by simp
  rw [← fin_length hl] at h
  obtain ⟨i, hi, k, hk, e⟩ := flatMap_cov _ _ _ h
  exact ⟨⟨i, by simpa using hi⟩, k, by simpa using hk, by simpa [off] using e⟩

/-! ### Matching of points -/

/-- d/p = δ -/
def Pat.DMatch : Pat → D O → List (D O) → Prop
  | .cst c, d, δ => d = .cst c ∧ δ = []
  | .var, d, δ => δ = [d]
  | .tup (n := n) ps, d, δ => ∃ (ds : Fin n → D O) (δs : Fin n → List (D O)), d = .tup ds ∧
      (∀ i, (ps i).DMatch (ds i) (δs i)) ∧ δ = (List.finRange n).flatMap δs
  | .and p q, d, δ => ∃ δ₁ δ₂, p.DMatch d δ₁ ∧ q.DMatch d δ₂ ∧ δ = δ₁ ++ δ₂

theorem Pat.DMatch.length : ∀ {p : Pat} {d : D O} {δ}, p.DMatch d δ → δ.length = p.vars
  | .cst _, _, _, h => by simp [h.2, Pat.vars]
  | .var, _, _, h => by simp only [Pat.DMatch] at h; simp [h, Pat.vars]
  | .tup ps, _, _, h => by
    obtain ⟨ds, δs, _, h, rfl⟩ := h; exact fin_length fun i => (h i).length
  | .and p q, _, _, h => by
    obtain ⟨δ₁, δ₂, h1, h2, rfl⟩ := h
    simp only [List.length_append, Pat.vars, h1.length, h2.length]

theorem Pat.DMatch.det : ∀ {p : Pat} {d : D O} {δ δ'}, p.DMatch d δ → p.DMatch d δ' → δ = δ'
  | .cst _, _, _, _, h, h' => by rw [h.2, h'.2]
  | .var, _, _, _, h, h' => by simp only [Pat.DMatch] at h h'; rw [h, h']
  | .tup ps, _, _, _, h, h' => by
    obtain ⟨vs, σs, rfl, h, rfl⟩ := h
    obtain ⟨vs', σs', e, h', rfl⟩ := h'
    cases e
    rw [show σs = σs' from funext fun i => (h i).det (h' i)]
  | .and p q, _, _, _, h, h' => by
    obtain ⟨σ₁, σ₂, h1, h2, rfl⟩ := h
    obtain ⟨σ₁', σ₂', h1', h2', rfl⟩ := h'
    rw [h1.det h1', h2.det h2']

/-- The points δ of the variables belong to the types Θ. -/
def EnvMem (q : Bool) (Θ : List Ty) (δ : List (D O)) : Prop :=
  ∀ (k : Nat) (x : D O), δ[k]? = some x → mem q (Θ[k]?.getD .top) x

theorem EnvMem.up {Θ : List Ty} {δ : List (D O)} : ∀ {q}, EnvMem q Θ δ → EnvMem true Θ δ
  | true, h => h
  | false, h => fun k x e => mem_le _ _ (h k x e)

theorem lt_of_get {α : Type _} {l : List α} {k : Nat} {x : α} (h : l[k]? = some x) :
    k < l.length := (List.getElem?_eq_some_iff.1 h).1

/-- Membership in ⟅p⟆_Θ. -/
theorem mem_acc : ∀ {p : Pat} {Θ : List Ty} {q : Bool} {d : D O},
    mem q (acc p Θ) d ↔ ∃ δ, p.DMatch d δ ∧ EnvMem q Θ δ
  | .cst c, Θ, q, d => by
    simp only [acc, mem, Pat.DMatch]
    exact ⟨fun h => ⟨[], ⟨h, rfl⟩, fun k x e => by simp at e⟩, fun ⟨_, h, _⟩ => h.1⟩
  | .var, Θ, q, d => by
    simp only [acc, Pat.DMatch, exists_eq_left, EnvMem]
    constructor
    · intro h k x e
      cases k with
      | zero => simp at e; subst e; exact h
      | succ => simp at e
    · exact fun h => h 0 d rfl
  | .tup ps, Θ, q, d => by
    simp only [acc, mem]
    constructor
    · rintro ⟨ds, rfl, m⟩
      have ih := fun i => (mem_acc (p := ps i)).1 (m i)
      have hl := fun i => (Classical.choose_spec (ih i)).1.length
      refine ⟨_, ⟨ds, fun i => Classical.choose (ih i), rfl,
        fun i => (Classical.choose_spec (ih i)).1, rfl⟩, fun K x e => ?_⟩
      have hK := lt_of_get e
      rw [fin_length hl] at hK
      obtain ⟨i, k, hk, rfl⟩ := fin_cov hK
      rw [fin_get hl i hk] at e
      have := (Classical.choose_spec (ih i)).2 k x e
      rwa [List.getElem?_drop] at this
    · rintro ⟨_, ⟨ds, δs, rfl, h, rfl⟩, m⟩
      have hl := fun i => (h i).length
      refine ⟨ds, rfl, fun i => mem_acc.2 ⟨δs i, h i, fun k x e => ?_⟩⟩
      have hk : k < (ps i).vars := by rw [← hl i]; exact lt_of_get e
      rw [List.getElem?_drop]
      exact m _ x (by rw [fin_get hl i hk]; exact e)
  | .and p r, Θ, q, d => by
    rw [acc, mem_and, mem_acc (p := p), mem_acc (p := r)]
    constructor
    · rintro ⟨⟨δ₁, h1, m1⟩, δ₂, h2, m2⟩
      refine ⟨_, ⟨δ₁, δ₂, h1, h2, rfl⟩, fun k x e => ?_⟩
      by_cases l : k < δ₁.length
      · rw [List.getElem?_append_left l] at e; exact m1 k x e
      · rw [List.getElem?_append_right (by omega)] at e
        have := m2 _ x e
        rw [List.getElem?_drop, h1.length] at this
        rw [h1.length] at l
        rwa [show p.vars + (k - p.vars) = k by omega] at this
    · rintro ⟨_, ⟨δ₁, δ₂, h1, h2, rfl⟩, m⟩
      refine ⟨⟨δ₁, h1, fun k x e => m k x ?_⟩, δ₂, h2, fun k x e => ?_⟩
      · rw [List.getElem?_append_left (lt_of_get e)]; exact e
      · rw [List.getElem?_drop, ← h1.length]
        refine m _ x ?_
        rw [List.getElem?_append_right (by omega)]
        simpa using e

theorem envOf_length : ∀ (p : Pat) (t : Ty), (envOf O p t).length = p.vars
  | .cst _, _ | .var, _ => rfl
  | .tup ps, t => fin_length fun i => envOf_length (ps i) _
  | .and p q, t => by simp only [envOf, List.length_append, Pat.vars, envOf_length p, envOf_length q]

theorem mem_envOf : ∀ {p : Pat} {t : Ty}, (∀ q (d : D O), mem q t d → ∃ δ, p.DMatch d δ) →
    ∀ {q : Bool} {k : Nat} {y : D O}, k < p.vars → (mem q ((envOf O p t)[k]?.getD .top) y ↔
      ∃ d δ, mem q t d ∧ p.DMatch d δ ∧ δ[k]? = some y)
  | .cst _, _, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | .var, t, _, q, k, y, h => by
    obtain rfl : k = 0 := by simp only [Pat.vars] at h; omega
    simp only [envOf, List.getElem?_cons_zero, Option.getD_some, Pat.DMatch]
    constructor
    · exact fun m => ⟨y, _, m, rfl, rfl⟩
    · rintro ⟨d, _, m, rfl, e⟩; simp at e; subst e; exact m
  | .tup (n := n) ps, t, H, q, K, y, h => by
    obtain ⟨i, k, hk, rfl⟩ := fin_cov h
    have Hi : ∀ q (d : D O), mem q (projTy O i t) d → ∃ δ, (ps i).DMatch d δ := by
      intro q d m
      obtain ⟨ds, rfl, m'⟩ := mem_projTy.1 m
      obtain ⟨_, ds', δs, e, h, _⟩ := H q _ m'
      cases e; exact ⟨_, h i⟩
    rw [envOf, fin_get (fun i => envOf_length (ps i) _) i hk, mem_envOf Hi hk]
    constructor
    · rintro ⟨d, δ, m, hd, e⟩
      obtain ⟨ds, rfl, m'⟩ := mem_projTy.1 m
      obtain ⟨_, ds', δs, e', h, rfl⟩ := H q _ m'
      cases e'
      refine ⟨_, _, m', ⟨ds, δs, rfl, h, rfl⟩, ?_⟩
      rw [fin_get (fun i => (h i).length) i hk, (h i).det hd]; exact e
    · rintro ⟨_, _, m, ⟨ds, δs, rfl, h, rfl⟩, e⟩
      rw [fin_get (fun i => (h i).length) i hk] at e
      exact ⟨_, _, mem_projTy.2 ⟨ds, rfl, m⟩, h i, e⟩
  | .and p r, t, H, q, k, y, h => by
    have H1 : ∀ q (d : D O), mem q t d → ∃ δ, p.DMatch d δ := fun q d m => by
      obtain ⟨_, _, _, h, _⟩ := H q d m; exact ⟨_, h⟩
    have H2 : ∀ q (d : D O), mem q t d → ∃ δ, r.DMatch d δ := fun q d m => by
      obtain ⟨_, _, _, _, h, _⟩ := H q d m; exact ⟨_, h⟩
    by_cases l : k < p.vars
    · rw [envOf, List.getElem?_append_left (by rwa [envOf_length]), mem_envOf H1 l]
      constructor
      · rintro ⟨d, δ, m, h1, e⟩
        obtain ⟨δ₂, h2⟩ := H2 q d m
        exact ⟨d, _, m, ⟨_, _, h1, h2, rfl⟩, by rw [List.getElem?_append_left (lt_of_get e)]; exact e⟩
      · rintro ⟨d, _, m, ⟨δ₁, δ₂, h1, h2, rfl⟩, e⟩
        rw [List.getElem?_append_left (by rwa [h1.length])] at e
        exact ⟨d, _, m, h1, e⟩
    · have l' : k - p.vars < r.vars := by simp only [Pat.vars] at h; omega
      rw [envOf, List.getElem?_append_right (by rw [envOf_length]; omega), envOf_length,
        mem_envOf H2 l']
      constructor
      · rintro ⟨d, δ, m, h2, e⟩
        obtain ⟨δ₁, h1⟩ := H1 q d m
        refine ⟨d, _, m, ⟨_, _, h1, h2, rfl⟩, ?_⟩
        rw [List.getElem?_append_right (by rw [h1.length]; omega), h1.length]; exact e
      · rintro ⟨d, _, m, ⟨δ₁, δ₂, h1, h2, rfl⟩, e⟩
        rw [List.getElem?_append_right (by rw [h1.length]; omega), h1.length] at e
        exact ⟨d, _, m, h2, e⟩

theorem tyEnv_length {t : Ty} {p : Pat} : (tyEnv O t p).length = p.vars := envOf_length _ _

/-- (t/p)(x) is the set of the parts captured by x in the points of t that match p. -/
theorem mem_tyEnv {p : Pat} {t : Ty} {q : Bool} {k : Nat} {y : D O} (h : k < p.vars) :
    mem q ((tyEnv O t p)[k]?.getD .top) y ↔ ∃ d δ, mem q t d ∧ p.DMatch d δ ∧ δ[k]? = some y := by
  rw [tyEnv, mem_envOf (fun q d m => by
    obtain ⟨δ, h, _⟩ := mem_acc.1 (mem_and.1 m).2; exact ⟨δ, h⟩) h]
  constructor
  · rintro ⟨d, δ, m, h⟩; exact ⟨d, δ, (mem_and.1 m).1, h⟩
  · rintro ⟨d, δ, m, h, e⟩
    exact ⟨d, δ, mem_and.2 ⟨m, mem_acc.2 ⟨δ, h, fun k x _ => by simp⟩⟩, h, e⟩

/-- Lemma "Patterns" (6), on points. -/
theorem envMem_tyEnv {p : Pat} {t : Ty} {q : Bool} {d : D O} {δ} (m : mem q t d)
    (h : p.DMatch d δ) : EnvMem q (tyEnv O t p) δ := fun k x e =>
  (mem_tyEnv (by rw [← h.length]; exact lt_of_get e)).2 ⟨d, δ, m, h, e⟩

/-- Lemma "Patterns" (3): if t ≤ ⟅p⟆_Θ, then t/p ≤ Θ. -/
theorem tyEnv_le {p : Pat} {t : Ty} {Θ : List Ty} {q : Bool} {δ : List (D O)}
    (hl : δ.length = p.vars) (h : ∀ d : D O, mem q t d → mem q (acc p Θ) d)
    (m : EnvMem q (tyEnv O t p) δ) : EnvMem q Θ δ := fun k x e => by
  obtain ⟨d, δ', md, hd, e'⟩ := (mem_tyEnv (by rw [← hl]; exact lt_of_get e)).1 (m k x e)
  obtain ⟨δ'', hd', m'⟩ := mem_acc.1 (h d md)
  cases hd.det hd'
  exact m' k x e'

/-- Lemma "Patterns" (4). -/
theorem envMem_updEnv {p : Pat} {Θ : List Ty} {x : Nat} {τ : Ty} {q : Bool} {d : D O} {δ}
    (hd : p.DMatch d δ) (hx : x < Θ.length) :
    EnvMem q (updEnv O p Θ x τ) δ ↔ EnvMem q Θ δ ∧ ∀ y, δ[x]? = some y → mem q τ y := by
  have key : EnvMem q (Θ.set x (.and (Θ[x]?.getD .top) τ)) δ ↔
      EnvMem q Θ δ ∧ ∀ y, δ[x]? = some y → mem q τ y := by
    constructor
    · intro m
      have hy : ∀ y, δ[x]? = some y → mem q (Θ[x]?.getD .top) y ∧ mem q τ y := fun y e => by
        have := m x y e
        rw [List.getElem?_set_self hx] at this
        exact mem_and.1 this
      refine ⟨fun k y e => ?_, fun y e => (hy y e).2⟩
      by_cases c : x = k
      · subst c; exact (hy y e).1
      · have := m k y e
        rwa [List.getElem?_set_ne c] at this
    · rintro ⟨m, h⟩ k y e
      by_cases c : x = k
      · subst c; rw [List.getElem?_set_self hx]; exact mem_and.2 ⟨m _ y e, h y e⟩
      · rw [List.getElem?_set_ne c]; exact m k y e
  rw [← key]
  exact ⟨tyEnv_le hd.length fun _ m => m,
    fun m => envMem_tyEnv (mem_acc.2 ⟨δ, hd, m⟩) hd⟩

/-! ### Points of values -/

inductive PV {O : Type} : Tm → D O → Prop
  | cst : PV (.cst c) (.cst c)
  | lam {n : Nat} {I : List (Arrow n)} {R} : PV (.lam I e) (.fn n R)
  | tup {n : Nat} {vs : Fin n → Tm} {ds : Fin n → D O} : (∀ i, PV (vs i) (ds i)) →
      PV (.tup vs) (.tup ds)

theorem PV.test : ∀ (τ : Test) {v : Tm} (p : Bool) {d : D O}, PV v d → (τ.Has v ↔ mem p τ.ty d) := by
  intro τ
  induction τ with
  | or τ σ ih1 ih2 => intro v p d h; simp only [Test.Has, Test.ty, mem_or, ih1 p h, ih2 p h]
  | neg τ ih => intro v p d h; simp only [Test.Has, Test.ty, mem_neg, ih (!p) h]
  | tup τs ih =>
    intro v p d h
    cases h with
    | cst | lam => simp [Test.Has, Test.ty, mem]
    | @tup n vs ds k =>
      simp only [Test.Has, Test.ty, mem]
      constructor
      · rintro ⟨vs', e, H⟩; cases e; exact ⟨ds, rfl, fun i => (ih i p (k i)).1 (H i)⟩
      · rintro ⟨ds', e, H⟩; cases e; exact ⟨vs, rfl, fun i => (ih i p (k i)).2 (H i)⟩
  | otup τs ih =>
    intro v p d h
    cases h with
    | cst | lam => simp [Test.Has, Test.ty, mem]
    | @tup n vs ds k =>
      simp only [Test.Has, Test.ty, mem]
      constructor
      · rintro ⟨n', vs', l, e, H⟩; cases e
        exact ⟨n, ds, l, rfl, fun i => (ih i p (k _)).1 (H i)⟩
      · rintro ⟨n', ds', l, e, H⟩; cases e
        exact ⟨n, vs, l, rfl, fun i => (ih i p (k _)).2 (H i)⟩
  | func =>
    intro v p d h
    cases h with
    | cst | tup => simp [Test.Has, Test.ty, mem]
    | lam => simp only [Test.Has, Test.ty, mem]; exact ⟨fun _ => ⟨_, _, rfl⟩, fun _ => ⟨_, _, _, rfl⟩⟩
  | funN m =>
    intro v p d h
    cases h with
    | cst | tup => simp [Test.Has, Test.ty, mem]
    | lam =>
      simp only [Test.Has, Test.ty, mem]
      constructor
      · rintro ⟨_, _, e⟩; cases e; exact ⟨_, rfl⟩
      · rintro ⟨_, e⟩; cases e; exact ⟨_, _, rfl⟩
  | int | bool | atom | tupTop | cst =>
    intro v p d h
    cases h with
    | cst | lam => simp [Test.Has, Test.ty, mem]
    | @tup n vs ds k =>
      first
        | (simp [Test.Has, Test.ty, mem]; done)
        | (simp only [Test.Has, Test.ty, mem]
           exact ⟨fun _ => ⟨n, ds, rfl⟩, fun _ => ⟨n, vs, rfl⟩⟩)

/-- Captured values and captured points, position by position. -/
def PVs (σ : List Tm) (δ : List (D O)) : Prop :=
  σ.length = δ.length ∧ ∀ (k : Nat) v d, σ[k]? = some v → δ[k]? = some d → PV v d

/-- A value matches a pattern iff its points do. -/
theorem Pat.Match.point : ∀ {p : Pat} {v σ} {d : D O}, p.Match v σ → PV v d →
    ∃ δ, p.DMatch d δ ∧ PVs σ δ
  | .cst _, _, _, _, h, k => by
    obtain ⟨rfl, rfl⟩ := h; cases k; exact ⟨[], ⟨rfl, rfl⟩, rfl, by simp⟩
  | .var, _, _, d, h, k => by
    simp only [Pat.Match] at h; subst h
    refine ⟨[d], rfl, rfl, fun i v d' e e' => ?_⟩
    cases i with
    | zero => simp at e e'; subst e e'; exact k
    | succ => simp at e
  | .tup ps, _, _, _, h, k => by
    obtain ⟨vs, σs, rfl, h, rfl⟩ := h
    cases k with
    | @tup _ _ ds k =>
      have ih := fun i => (h i).point (k i)
      have hl := fun i => (Classical.choose_spec (ih i)).1.length
      have hl' := fun i => (h i).length
      refine ⟨_, ⟨ds, _, rfl, fun i => (Classical.choose_spec (ih i)).1, rfl⟩,
        by rw [fin_length hl, fin_length hl'], fun K v d e e' => ?_⟩
      have hK := lt_of_get e
      rw [fin_length hl'] at hK
      obtain ⟨i, j, hj, rfl⟩ := fin_cov hK
      rw [fin_get hl i hj] at e'
      rw [fin_get hl' i hj] at e
      exact (Classical.choose_spec (ih i)).2.2 j v d e e'
  | .and p q, _, _, _, h, k => by
    obtain ⟨σ₁, σ₂, h1, h2, rfl⟩ := h
    obtain ⟨δ₁, d1, l1, k1⟩ := h1.point k
    obtain ⟨δ₂, d2, l2, k2⟩ := h2.point k
    refine ⟨_, ⟨_, _, d1, d2, rfl⟩, by simp [l1, l2], fun i v d e e' => ?_⟩
    by_cases l : i < σ₁.length
    · rw [List.getElem?_append_left l] at e
      rw [List.getElem?_append_left (by omega)] at e'
      exact k1 i v d e e'
    · rw [List.getElem?_append_right (by omega)] at e e'
      rw [← l1] at e'
      exact k2 _ v d e e'

theorem Pat.DMatch.value : ∀ {p : Pat} {v} {d : D O} {δ}, p.DMatch d δ → PV v d → ∃ σ, p.Match v σ
  | .cst _, _, _, _, h, k => by obtain ⟨rfl, rfl⟩ := h; cases k; exact ⟨[], rfl, rfl⟩
  | .var, v, _, _, _, _ => ⟨[v], rfl⟩
  | .tup ps, _, _, _, h, k => by
    obtain ⟨ds, δs, rfl, h, rfl⟩ := h
    cases k with
    | tup k => exact ⟨_, _, _, rfl, fun i => Classical.choose_spec ((h i).value (k i)), rfl⟩
  | .and p q, _, _, _, h, k => by
    obtain ⟨_, _, h1, h2, _⟩ := h
    obtain ⟨_, k1⟩ := h1.value k
    obtain ⟨_, k2⟩ := h2.value k
    exact ⟨_, _, _, k1, k2, rfl⟩

end CoreElixir
