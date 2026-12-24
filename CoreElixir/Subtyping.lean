import CoreElixir.GuardAnalysis
/-!
# Deciding subtyping of function types (Section 4, Appendices E and F)

First on sets, `X : D O → Prop`, as in the appendices: function spaces of any arity, their
containment, the algorithms Φ_n, and strong arrows. Then on types. `O = Empty` is the interpretation of the main text (𝒪 = ∅), `O = Unit` the one with ℧.

A finite relation is a list of pairs, and a finite family is indexed by `Fin m`.
-/
namespace CoreElixir

/-- Subsets of the domain. -/
abbrev DSet (O : Type) := D O → Prop

section Sets
variable {O : Type} {n m k : Nat}

/-! ### Finite parts (Lemma "exists-parts") -/

/-- An intersection of finite powersets is contained in a finite union of finite powersets iff it
is contained in one of them. `B j` may itself be an intersection Z_j ∩ W_j. -/
theorem exists_parts {α : Type} {A : α → Prop} {B : Fin k → α → Prop} :
    (∀ R : List α, (∀ a ∈ R, A a) → ∃ j, ∀ a ∈ R, B j a) ↔ ∃ j, ∀ a, A a → B j a := by
  constructor
  · intro h
    refine Classical.byContradiction fun hc => ?_
    have w : ∀ j, ∃ a, A a ∧ ¬ B j a := fun j => Classical.byContradiction fun hn =>
      hc ⟨j, fun a ha => Classical.byContradiction fun hb => hn ⟨a, ha, hb⟩⟩
    obtain ⟨j, hj⟩ := h ((List.finRange k).map fun j => Classical.choose (w j)) (by
      simp only [List.forall_mem_map]; exact fun j _ => (Classical.choose_spec (w j)).1)
    exact (Classical.choose_spec (w j)).2 (hj _ (List.mem_map_of_mem (List.mem_finRange j)))
  · rintro ⟨j, h⟩ R hR; exact ⟨j, fun a ha => h a (hR a ha)⟩

/-- Lemma "Powerset–intersection criterion". -/
theorem parts_iff {α : Type} {A B : α → Prop} :
    (∀ R : List α, (∀ a ∈ R, A a) → ∀ a ∈ R, B a) ↔ ∀ a, A a → B a :=
  ⟨fun h a ha => h [a] (by simpa using ha) a (by simp), fun h _ hR a ha => h a (hR a ha)⟩

/-! ### Multi-arity function spaces -/

/-- A pair ((d₁, …, d_n), δ), with dᵢ ∈ 𝒟 ∪ 𝒪 and δ ∈ 𝒟 ∪ {Ω}. -/
abbrev NPair (O : Type) (n : Nat) := (Fin n → O ⊕ D O) × Option (D O)

/-- The condition of (X₁, …, X_n) → Y on one pair. -/
def Fib (X : Fin n → DSet O) (Y : DSet O) (r : NPair O n) : Prop :=
  (∀ i, inp (X i) (r.1 i)) → out Y r.2

/-- (X₁, …, X_n) → Y, a set of finite relations (Definition "multi-arity"). -/
def Fun (X : Fin n → DSet O) (Y : DSet O) (R : List (NPair O n)) : Prop := ∀ r ∈ R, Fib X Y r

/-- Lemma "function-interpretation": the finite parts of a complement. -/
theorem fun_parts {X : Fin n → DSet O} {Y : DSet O} {R : List (NPair O n)} :
    Fun X Y R ↔ ∀ r ∈ R, ¬ ((∀ i, inp (X i) (r.1 i)) ∧ ¬ out Y r.2) := by
  simp only [Fun, Fib, not_and, Classical.not_not]

/-- Lemma "multi-arity-diff", for a point `x`. -/
theorem multi_arity_diff {α : Type} {X : Fin n → α → Prop} {Y : Fin m → Fin n → α → Prop}
    {x : Fin n → α} :
    ((∀ k, X k (x k)) ∧ ∀ i, ¬ ∀ k, Y i k (x k)) ↔
      ∃ ι : Fin m → Fin n, ∀ k, X k (x k) ∧ ∀ i, ι i = k → ¬ Y i k (x k) := by
  constructor
  · rintro ⟨h, h'⟩
    have w := fun i => Classical.not_forall.1 (h' i)
    exact ⟨fun i => Classical.choose (w i), fun k => ⟨h k, fun i e => e ▸ Classical.choose_spec (w i)⟩⟩
  · rintro ⟨ι, h⟩; exact ⟨fun k => (h k).1, fun i c => (h (ι i)).2 i rfl (c _)⟩

/-- The condition of Theorem "Multi-arity Set-Containment" for the arrow (Z₁, …, Z_n) → W.
`ι i = none` stands for ι(i) = n+1. The intersection of no codomain is 𝒟 ∪ {Ω}. -/
def Contained (X : Fin m → Fin n → DSet O) (Y : Fin m → DSet O) (Z : Fin n → DSet O)
    (W : DSet O) : Prop :=
  ∀ ι : Fin m → Option (Fin n),
    (∃ k, ∀ u, inp (Z k) u → ∃ i, ι i = some k ∧ inp (X i k) u) ∨
    ∀ o, (∀ i, ι i = none → out (Y i) o) → out W o

theorem contained_iff {X : Fin m → Fin n → DSet O} {Y : Fin m → DSet O} {Z : Fin n → DSet O}
    {W : DSet O} : (∀ r, (∀ i, Fib (X i) (Y i) r) → Fib Z W r) ↔ Contained X Y Z W := by
  classical
  constructor
  · intro h ι
    refine Classical.byContradiction fun hc => ?_
    simp only [not_or, not_exists, Classical.not_forall, not_and] at hc
    obtain ⟨h1, o, ho, hW⟩ := hc
    refine hW (h (fun k => Classical.choose (h1 k), o) (fun i c => ?_) fun k => ?_)
    · cases e : ι i with
      | none => exact ho i e
      | some k => exact absurd (c k) ((Classical.choose_spec (Classical.choose_spec (h1 k))) i e)
    · exact Classical.choose (Classical.choose_spec (h1 k))
  · intro h ⟨x, o⟩ hr hZ
    have w : ∀ i, ¬ out (Y i) o → ∃ k, ¬ inp (X i k) (x k) := fun i ho =>
      Classical.not_forall.1 fun c => ho (hr i c)
    rcases h fun i => if ho : out (Y i) o then none else some (Classical.choose (w i ho)) with
      ⟨k, hk⟩ | h
    · obtain ⟨i, e, hi⟩ := hk _ (hZ k)
      split at e
      · cases e
      · next ho =>
        cases e; exact (Classical.choose_spec (w i ho) hi).elim
    · refine h o fun i e => ?_
      split at e
      · next ho => exact ho
      · cases e

/-- **Theorem "Multi-arity Set-Containment"**, for both interpretations. -/
theorem multi_arity_containment {X : Fin m → Fin n → DSet O} {Y : Fin m → DSet O}
    {Z : Fin k → Fin n → DSet O} {W : Fin k → DSet O} :
    (∀ R, (∀ i, Fun (X i) (Y i) R) → ∃ j, Fun (Z j) (W j) R) ↔
      ∃ j, Contained X Y (Z j) (W j) := by
  rw [exists_congr fun j => (contained_iff (X := X) (Y := Y) (Z := Z j) (W := W j)).symm,
    ← exists_parts (A := fun r => ∀ i, Fib (X i) (Y i) r) (B := fun j r => Fib (Z j) (W j) r)]
  exact forall_congr' fun R =>
    ⟨fun h c => h fun i r hr => c r hr i, fun h c => h fun r hr i => c i r hr⟩

/-- Without ℧, the first clause is the one of Section 4: Z_k ⊆ ⋃_{ι(i)=k} X_i^k. -/
theorem clause_simple {X : Fin m → DSet Empty} {Z : DSet Empty} {P : Fin m → Prop} :
    (∀ u, inp Z u → ∃ i, P i ∧ inp (X i) u) ↔ ∀ d, Z d → ∃ i, P i ∧ X i d :=
  ⟨fun h d => h (.inr d), fun h u => match u with | .inl e => e.elim | .inr d => h d⟩

/-- With ℧, it also requires that some i has ι(i) = k (Remark "Lanvin's interpretation"). -/
theorem clause_mho {X : Fin m → DSet Unit} {Z : DSet Unit} {P : Fin m → Prop} :
    (∀ u, inp Z u → ∃ i, P i ∧ inp (X i) u) ↔ (∃ i, P i) ∧ ∀ d, Z d → ∃ i, P i ∧ X i d := by
  constructor
  · intro h; obtain ⟨i, p, _⟩ := h (.inl ()) trivial; exact ⟨⟨i, p⟩, fun d => h (.inr d)⟩
  · rintro ⟨⟨i, p⟩, h⟩ (u | d) hu
    · exact ⟨i, p, trivial⟩
    · exact h d hu

/-! ### The algorithms -/

/-- An arrow of arity n. -/
abbrev NArr (O : Type) (n : Nat) := (Fin n → DSet O) × DSet O

/-- Φ_n of the appendix, with accumulators. -/
def Phi : List (NArr O n) → (Fin n → Bool × DSet O × DSet O) → Bool × DSet O × DSet O → Prop
  | [], ts, t => (∃ i, (ts i).1 = true ∧ ∀ d, (ts i).2.1 d → (ts i).2.2 d) ∨
      (t.1 = true ∧ ∀ d, t.2.2 d → t.2.1 d)
  | f :: P, ts, t => Phi P ts (true, t.2.1, fun d => t.2.2 d ∧ f.2 d) ∧
      ∀ j, Phi P (upd ts j (true, (ts j).2.1, fun d => (ts j).2.2 d ∨ f.1 j d)) t

/-- Φ'_n, without accumulators. -/
def Phi' : List (NArr O n) → (Fin n → Bool × DSet O) → Bool × DSet O → Prop
  | [], ts, t => (∃ i, (ts i).1 = true ∧ ∀ d, ¬ (ts i).2 d) ∨ (t.1 = true ∧ ∀ d, ¬ t.2 d)
  | f :: P, ts, t => Phi' P ts (true, fun d => t.2 d ∧ f.2 d) ∧
      ∀ j, Phi' P (upd ts j (true, fun d => (ts j).2 d ∧ ¬ f.1 j d)) t

/-- Φ_n of Section 4, for the interpretation without ℧. -/
def PhiS : List (NArr O n) → (Fin n → DSet O) → Bool × DSet O → Prop
  | [], ts, t => (∃ i, ∀ d, ¬ ts i d) ∨ (t.1 = true ∧ ∀ d, ¬ t.2 d)
  | f :: P, ts, t => PhiS P ts (true, fun d => t.2 d ∧ f.2 d) ∧
      ∀ j, PhiS P (upd ts j fun d => ts j d ∧ ¬ f.1 j d) t

/-- The link between Φ_n and Φ'_n. -/
theorem phi_link : ∀ (P : List (NArr O n)) (ts : Fin n → Bool × DSet O × DSet O)
    (t : Bool × DSet O × DSet O), Phi P ts t ↔
      Phi' P (fun i => ((ts i).1, fun d => (ts i).2.1 d ∧ ¬ (ts i).2.2 d))
        (t.1, fun d => t.2.2 d ∧ ¬ t.2.1 d)
  | [], ts, t => by simp only [Phi, Phi', not_and, Classical.not_not]
  | f :: P, ts, t => by
    simp only [Phi, Phi', phi_link P]
    refine and_congr (iff_of_eq ?_) (forall_congr' fun j => iff_of_eq ?_)
    · congr 2; funext d; exact propext ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
    · congr 1; funext i
      simp only [upd]; split
      · next e =>
        subst e; congr 1; funext d
        exact propext ⟨fun h => ⟨⟨h.1, fun k => h.2 (.inl k)⟩, fun k => h.2 (.inr k)⟩,
          fun h => ⟨h.1.1, fun k => k.elim h.1.2 h.2⟩⟩
      · rfl

/-- A pair that refutes the inclusion: its inputs are in the tᵢ, or are ℧ when the Boolean is
false, its output is in t, or is Ω when the Boolean is false, and all arrows of `P` accept it. -/
def Refutes (P : List (NArr O n)) (ts : Fin n → Bool × DSet O) (t : Bool × DSet O)
    (x : Fin n → O ⊕ D O) (o : Option (D O)) : Prop :=
  (∀ i, match x i with | .inl _ => (ts i).1 = false | .inr d => (ts i).2 d) ∧
  (match o with | none => t.1 = false | some d => t.2 d) ∧ ∀ f ∈ P, Fib f.1 f.2 (x, o)

theorem phi'_iff : ∀ (P : List (NArr O n)) (ts : Fin n → Bool × DSet O) (t : Bool × DSet O),
    (∀ i, (ts i).1 = false → Nonempty O) → (Phi' P ts t ↔ ¬ ∃ x o, Refutes P ts t x o)
  | [], ts, t, hO => by
    simp only [Phi']
    constructor
    · rintro (⟨i, b, h⟩ | ⟨b, h⟩) ⟨x, o, hx, ho, _⟩
      · have := hx i
        split at this
        · rw [b] at this; cases this
        · exact h _ this
      · split at ho
        · rw [b] at ho; cases ho
        · exact h _ ho
    · intro h
      refine Classical.byContradiction fun hc => h ?_
      simp only [not_or, not_exists, not_and, Classical.not_forall, Classical.not_not] at hc
      have w : ∀ i, ∃ u : O ⊕ D O,
          match u with | .inl _ => (ts i).1 = false | .inr d => (ts i).2 d := fun i => by
        cases b : (ts i).1 with
        | false => obtain ⟨u⟩ := hO i b; exact ⟨.inl u, rfl⟩
        | true => obtain ⟨d, hd⟩ := hc.1 i b; exact ⟨.inr d, hd⟩
      have w' : ∃ o : Option (D O), match o with | none => t.1 = false | some d => t.2 d := by
        cases b : t.1 with
        | false => exact ⟨none, rfl⟩
        | true => obtain ⟨d, hd⟩ := hc.2 b; exact ⟨some d, hd⟩
      obtain ⟨o, ho⟩ := w'
      exact ⟨fun i => Classical.choose (w i), o, fun i => Classical.choose_spec (w i), ho, by simp⟩
  | f :: P, ts, t, hO => by
    simp only [Phi']
    rw [phi'_iff P _ _ hO, forall_congr' fun j => phi'_iff P (upd ts j _) t (fun i => by
      simp only [upd]; split
      · intro h; cases h
      · exact hO i)]
    rw [← not_exists, ← not_or]
    refine not_congr ⟨?_, ?_⟩
    · rintro (⟨x, o, hx, ho, hP⟩ | ⟨j, x, o, hx, ho, hP⟩)
      · cases o with
        | none => cases ho
        | some d =>
          exact ⟨x, some d, hx, ho.1, by
            simp only [List.forall_mem_cons]; exact ⟨fun _ => ho.2, hP⟩⟩
      · have hj := hx j
        simp only [upd, ite_true] at hj
        refine ⟨x, o, fun i => ?_, ho, ?_⟩
        · by_cases e : i = j
          · subst e
            split at hj
            · cases hj
            · exact hj.1
          · have := hx i
            simpa only [upd, e, ite_false] using this
        · simp only [List.forall_mem_cons]
          refine ⟨fun c => ?_, hP⟩
          have : inp (f.1 j) (x j) := c j
          split at hj
          · cases hj
          · next d e => rw [e] at this; exact absurd this hj.2
    · rintro ⟨x, o, hx, ho, hP⟩
      simp only [List.forall_mem_cons] at hP
      by_cases c : out f.2 o
      · cases o with
        | none => exact c.elim
        | some d => exact .inl ⟨x, some d, hx, ⟨ho, c⟩, hP.2⟩
      · obtain ⟨j, hj⟩ : ∃ j, ¬ inp (f.1 j) (x j) := Classical.not_forall.1 fun k => c (hP.1 k)
        refine .inr ⟨j, x, o, fun i => ?_, ho, hP.2⟩
        by_cases e : i = j
        · subst e
          have := hx i
          simp only [upd, ite_true]
          split
          · next u e => rw [e] at hj; exact (hj trivial).elim
          · next d e => rw [e] at hj this; exact ⟨this, hj⟩
        · simpa only [upd, e, ite_false] using hx i

open Classical in
/-- The Boolean β: `true` for 𝒪 = ∅ and `false` for 𝒪 = {℧}. -/
noncomputable def beta (O : Type) : Bool := decide ¬ Nonempty O

theorem beta_false (h : beta O = false) : Nonempty O := by
  simpa [beta] using h

/-- **Theorem "arity-decide"**: Φ'_n decides the inclusion in one arrow. For P = ∅ the
intersection is the set of all relations of arity n. -/
theorem phi'_decides {P : List (NArr O n)} {T : Fin n → DSet O} {t : DSet O} :
    (∀ R, (∀ f ∈ P, Fun f.1 f.2 R) → Fun T t R) ↔
      Phi' P (fun i => (beta O, T i)) (false, fun d => ¬ t d) := by
  rw [phi'_iff P _ _ fun _ h => beta_false h]
  have : (∀ R, (∀ f ∈ P, Fun f.1 f.2 R) → Fun T t R) ↔
      ∀ r : NPair O n, (∀ f ∈ P, Fib f.1 f.2 r) → Fib T t r := by
    constructor
    · intro h r hr
      exact h [r] (fun f hf r' hr' => by rw [List.mem_singleton.1 hr']; exact hr f hf) r (by simp)
    · exact fun h R hR r hr => h r fun f hf => hR f hf r hr
  rw [this]
  constructor
  · rintro h ⟨x, o, hx, ho, hP⟩
    have := h (x, o) hP fun i => by
      have := hx i
      show inp (T i) (x i)
      cases e : x i with
      | inl => trivial
      | inr d => rw [e] at this; exact this
    cases o with
    | none => exact this
    | some d => exact ho this
  · intro h ⟨x, o⟩ hP hx
    refine Classical.byContradiction fun hc => h ⟨x, o, fun i => ?_, ?_, hP⟩
    · have := hx i
      cases e : x i with
      | inl u => exact (by simpa [beta] using ⟨u⟩ : beta O = false)
      | inr d => have this : inp (T i) (x i) := this; rw [e] at this; exact this
    · cases o with
      | none => rfl
      | some d => exact hc

/-- **Theorem "arity-decide-acc"**: Φ_n decides the inclusion in one arrow. -/
theorem phi_decides {P : List (NArr O n)} {T : Fin n → DSet O} {t : DSet O} :
    (∀ R, (∀ f ∈ P, Fun f.1 f.2 R) → Fun T t R) ↔
      Phi P (fun i => (beta O, T i, fun _ => False)) (false, t, fun _ => True) := by
  rw [phi_link, phi'_decides]; simp only [not_false_eq_true, and_true, true_and]

/-- The application given in the appendix: inclusion between two arrows. -/
theorem one_arrow {S T : Fin n → DSet O} {s t : DSet O} :
    (∀ R, Fun S s R → Fun T t R) ↔
      ((∀ d, s d → t d) ∧ ∀ i d, T i d → S i d) ∨ (beta O = true ∧ ∃ i, ∀ d, ¬ T i d) := by
  have e : (∀ R, Fun S s R → Fun T t R) ↔ ∀ r, Fib S s r → Fib T t r := parts_iff
  rw [e]
  constructor
  · intro h
    refine Classical.byContradiction fun hc => ?_
    simp only [not_or, not_and, not_exists, Classical.not_forall, Classical.not_not] at hc
    have w : ∀ i, ∃ u, inp (T i) u := fun i => by
      cases b : beta O with
      | false => obtain ⟨u⟩ := beta_false b; exact ⟨.inl u, trivial⟩
      | true => obtain ⟨d, hd⟩ := hc.2 b i; exact ⟨.inr d, hd⟩
    obtain ⟨i, d, hT, hS⟩ := hc.1 fun d hd =>
      h (fun i => Classical.choose (w i), some d) (fun _ => hd) fun i => Classical.choose_spec (w i)
    refine h (upd (fun i => Classical.choose (w i)) i (.inr d), none) (fun k => hS ?_) fun j => ?_
    · have k := k i; simp only [upd, ite_true] at k; exact k
    · by_cases c : j = i
      · subst c; simp only [upd, ite_true]; exact hT
      · simp only [upd, c, ite_false]; exact Classical.choose_spec (w j)
  · rintro (⟨h1, h2⟩ | ⟨b, i, h⟩) ⟨x, o⟩ hr hx
    · refine out_mono h1 o (hr fun i => ?_)
      have := hx i
      show inp (S i) (x i)
      have this : inp (T i) (x i) := this
      cases e : x i with
      | inl => trivial
      | inr d => rw [e] at this; exact h2 i d this
    · have this : inp (T i) (x i) := hx i
      cases e : x i with
      | inl u =>
        classical
        have : ¬ Nonempty O := of_decide_eq_true (by unfold beta at b; exact b)
        exact (this ⟨u⟩).elim
      | inr d => rw [e] at this; exact (h d this).elim

theorem phiS_iff : ∀ (P : List (NArr O n)) (ts : Fin n → DSet O) (t : Bool × DSet O),
    PhiS P ts t ↔ Phi' P (fun i => (true, ts i)) t
  | [], ts, t => by simp only [PhiS, Phi', true_and]
  | f :: P, ts, t => by
    simp only [PhiS, Phi', phiS_iff P]
    refine and_congr Iff.rfl (forall_congr' fun j => iff_of_eq ?_)
    congr 1; funext i; simp only [upd]; split <;> rfl

/-- The function Φ_n of Section 4 decides the inclusion, for the interpretation without ℧. -/
theorem phiS_decides {P : List (NArr Empty n)} {T : Fin n → DSet Empty} {t : DSet Empty} :
    (∀ R, (∀ f ∈ P, Fun f.1 f.2 R) → Fun T t R) ↔ PhiS P T (false, fun d => ¬ t d) := by
  have : beta Empty = true := by
    classical unfold beta; exact decide_eq_true fun ⟨e⟩ => e.elim
  rw [phi'_decides, phiS_iff, this]

/-! ### Strong arrows -/

/-- An input-output pair of arity 1. -/
abbrev Pair (O : Type) := (O ⊕ D O) × Option (D O)

/-- The condition of X → Y on one pair. -/
def Arr (X Y : DSet O) (r : Pair O) : Prop := inp X r.1 → out Y r.2
/-- The condition of 𝒫_f(𝒟_𝒪 × (Y ∪ {Ω})) on one pair. -/
def Cod (Y : DSet O) (r : Pair O) : Prop := r.2 = none ∨ out Y r.2
/-- The condition of (X → Y)⋆ on one pair (Definition "strong-arrow"). -/
def SArr (X Y : DSet O) (r : Pair O) : Prop := Arr X Y r ∧ Cod Y r

/-- Lemma "strong-intersection", for a non-empty family. -/
theorem strong_intersection {X Y : Fin m → DSet O} (hm : 0 < m) {r : Pair O} :
    (∀ i, SArr (X i) (Y i) r) ↔ SArr (fun d => ∃ i, X i d) (fun d => ∀ i, Y i d) r := by
  obtain ⟨u, o⟩ := r
  simp only [SArr, Arr, Cod]
  constructor
  · intro h
    cases o with
    | none =>
      refine ⟨fun k => ?_, .inl rfl⟩
      cases u with
      | inl u => exact (h ⟨0, hm⟩).1 trivial
      | inr d => obtain ⟨i, k⟩ := k; exact (h i).1 k
    | some e =>
      have : ∀ i, Y i e := fun i => (h i).2.resolve_left (by simp)
      exact ⟨fun _ => this, .inr this⟩
  · rintro ⟨h1, h2⟩ i
    have up : inp (X i) u → inp (fun d => ∃ i, X i d) u := fun k => by
      cases u with
      | inl => trivial
      | inr d => exact ⟨i, k⟩
    have down : out (fun d => ∀ i, Y i d) o → out (Y i) o := by
      cases o with
      | none => exact id
      | some d => exact fun h => h i
    exact ⟨fun k => down (h1 (up k)), h2.imp id down⟩

/-- For the empty family it holds without ℧, and fails with ℧. -/
theorem strong_intersection_empty {r : Pair Empty} : SArr (fun _ => False) (fun _ => True) r := by
  obtain ⟨u, o⟩ := r
  refine ⟨fun k => ?_, by cases o <;> simp [Cod, out]⟩
  cases u with
  | inl u => exact u.elim
  | inr => exact k.elim
theorem strong_intersection_empty_mho :
    ¬ ∀ r : Pair Unit, SArr (fun _ => False) (fun _ => True) r :=
  fun h => (h (.inl (), none)).1 trivial

section
variable {X Y : Fin m → DSet O} {U V Z T : DSet O}

/-- The output of a pair selects J = {i | o ∉ Yᵢ}: the inputs of the arrows in J are excluded. -/
theorem split_J {u : O ⊕ D O} {o : Option (D O)} (h : ∀ i, Arr (X i) (Y i) (u, o)) :
    ∃ J : Fin m → Bool, (∀ i, J i = true → ¬ inp (X i) u) ∧ ∀ i, J i = false → out (Y i) o := by
  classical
  refine ⟨fun i => decide ¬ out (Y i) o, fun i e k => ?_, fun i e => ?_⟩
  · exact (of_decide_eq_true e) (h i k)
  · simpa using e

/-- Lemma "strong-arrow". -/
theorem strong_arrow : (∀ r, (∀ i, Arr (X i) (Y i) r) ∧ SArr U V r → Arr T Z r) ↔
    (∀ u, inp T u → (∃ i, inp (X i) u) ∨ inp U u) ∧
    ∀ J : Fin m → Bool, (∀ u, inp T u → ∃ j, J j = true ∧ inp (X j) u) ∨
      ∀ d, (∀ j, J j = false → Y j d) → V d → Z d := by
  constructor
  · intro h
    refine ⟨fun u hu => Classical.byContradiction fun hc => ?_, fun J => ?_⟩
    · simp only [not_or, not_exists] at hc
      exact h (u, none) ⟨fun i k => (hc.1 i k).elim, fun k => (hc.2 k).elim, .inl rfl⟩ hu
    · refine Classical.byContradiction fun hc => ?_
      simp only [not_or, Classical.not_forall, not_exists, not_and] at hc
      obtain ⟨⟨u, hu, h1⟩, d, h2, hV, hZ⟩ := hc
      refine hZ (h (u, some d) ⟨fun i k => ?_, fun _ => hV, .inr hV⟩ hu)
      cases e : J i with
      | true => exact (h1 i e k).elim
      | false => exact h2 i e
  · rintro ⟨h1, h2⟩ ⟨u, o⟩ ⟨hP, hS⟩ hu
    cases o with
    | none =>
      rcases h1 u hu with ⟨i, k⟩ | k
      · exact (hP i k).elim
      · exact (hS.1 k).elim
    | some d =>
      obtain ⟨J, j1, j2⟩ := split_J hP
      rcases h2 J with h | h
      · obtain ⟨j, e, k⟩ := h u hu; exact (j1 j e k).elim
      · exact h d j2 (hS.2.resolve_left (by simp))

/-- Lemma "strong-product". The two conditions of the paper are J = ∅ and J ≠ ∅. -/
theorem strong_product : (∀ r, (∀ i, Arr (X i) (Y i) r) ∧ SArr U V r → Cod Z r) ↔
    (∀ d, (∀ i, Y i d) → V d → Z d) ∧
    ∀ J : Fin m → Bool, (∃ j, J j = true) → (∀ d, ∃ j, J j = true ∧ X j d) ∨
      ∀ d, (∀ j, J j = false → Y j d) → V d → Z d := by
  constructor
  · intro h
    have key : ∀ (J : Fin m → Bool) (d e : D O), (∀ j, J j = true → ¬ X j d) →
        (∀ j, J j = false → Y j e) → V e → Z e := fun J d e h1 h2 hV => by
      refine (h (.inr d, some e) ⟨fun i k => ?_, fun _ => hV, .inr hV⟩).resolve_left (by simp)
      cases c : J i with
      | true => exact (h1 i c k).elim
      | false => exact h2 i c
    refine ⟨fun d k => key (fun _ => false) d d (by simp) fun j _ => k j, fun J _ => ?_⟩
    refine Classical.byContradiction fun hc => ?_
    simp only [not_or, Classical.not_forall, not_exists, not_and] at hc
    obtain ⟨⟨d, h1⟩, e, h2, hV, hZ⟩ := hc
    exact hZ (key J d e h1 h2 hV)
  · rintro ⟨h1, h2⟩ ⟨u, o⟩ ⟨hP, hS⟩
    cases o with
    | none => exact .inl rfl
    | some d =>
      have hV : V d := hS.2.resolve_left (by simp)
      obtain ⟨J, j1, j2⟩ := split_J hP
      refine .inr ?_
      by_cases hJ : ∃ j, J j = true
      · rcases h2 J hJ with h | h
        · cases u with
          | inl => obtain ⟨j, e⟩ := hJ; exact (j1 j e trivial).elim
          | inr c => obtain ⟨j, e, k⟩ := h c; exact (j1 j e k).elim
        · exact h d j2 hV
      · exact h1 d (fun i => j2 i (by simpa using fun e => hJ ⟨i, e⟩)) hV

/-- Lemma "weak-product". -/
theorem weak_product : (∀ r, (∀ i, Arr (X i) (Y i) r) → Cod Z r) ↔
    ∀ J : Fin m → Bool, ((∃ j, J j = true) ∧ ∀ d, ∃ j, J j = true ∧ X j d) ∨
      ∀ d, (∀ j, J j = false → Y j d) → Z d := by
  have e : (∀ r, (∀ i, Arr (X i) (Y i) r) → Cod Z r) ↔
      ∀ r, (∀ i, Arr (X i) (Y i) r) ∧ Cod (fun _ => True) r → Cod Z r :=
    forall_congr' fun r => ⟨fun h k => h k.1, fun h k => h ⟨k, by
      obtain ⟨_, o⟩ := r; cases o <;> simp [Cod, out]⟩⟩
  constructor
  · intro h J
    refine Classical.byContradiction fun hc => ?_
    simp only [not_or, Classical.not_forall, not_and] at hc
    obtain ⟨h1, d, h2, hZ⟩ := hc
    obtain ⟨c, hc⟩ : ∃ c, ∀ j, J j = true → ¬ X j c := by
      by_cases hJ : ∃ j, J j = true
      · obtain ⟨c, hc⟩ := h1 hJ; exact ⟨c, fun j e k => hc ⟨j, e, k⟩⟩
      · exact ⟨d, fun j e => (hJ ⟨j, e⟩).elim⟩
    refine hZ ((h (.inr c, some d) fun i k => ?_).resolve_left (by simp))
    cases e : J i with
    | true => exact (hc i e k).elim
    | false => exact h2 i e
  · rintro h ⟨u, o⟩ hP
    cases o with
    | none => exact .inl rfl
    | some d =>
      obtain ⟨J, j1, j2⟩ := split_J hP
      rcases h J with ⟨⟨j, e⟩, h⟩ | h
      · cases u with
        | inl => exact (j1 j e trivial).elim
        | inr c => obtain ⟨j, e, k⟩ := h c; exact (j1 j e k).elim
      · exact .inr (h d j2)
end
end Sets

/-! ## Subtyping on types

The statements are for static types, as in the paper; subtyping of gradual types is subtyping of
their two materializations (`sub_iff`), which are static. -/
section Types
variable {O : Type} {m k l : Nat}

/-- ⋁_{j∈J} tⱼ -/
def unionOn (J : Fin m → Bool) (ts : Fin m → Ty) : Ty :=
  .bigOr (((List.finRange m).filter J).map ts)
/-- ⋀_{j∈I∖J} sⱼ, which is 𝟙 for an empty family -/
def interOff (J : Fin m → Bool) (ss : Fin m → Ty) : Ty :=
  .bigAnd (((List.finRange m).filter fun j => !J j).map ss)
/-- ⋀ᵢ sᵢ -/
def interAll (ss : Fin m → Ty) : Ty := .bigAnd ((List.finRange m).map ss)
/-- ⋀ᵢ (tᵢ → sᵢ), which is function_1 for an empty family -/
def arrows (ts ss : Fin m → Ty) : Ty :=
  .arrs ((List.finRange m).map fun i => ((fun _ : Fin 1 => ts i), ss i))

section
variable {p : Bool} {ts ss : Fin m → Ty} {J : Fin m → Bool} {d : D O}
@[simp] theorem mem_unionAll : mem p (unionAll ts) d ↔ ∃ i, mem p (ts i) d := by
  simp only [unionAll, mem_bigOr, List.mem_map, List.mem_finRange, true_and]
  exact ⟨fun ⟨_, ⟨i, e⟩, h⟩ => ⟨i, e ▸ h⟩, fun ⟨i, h⟩ => ⟨_, ⟨i, rfl⟩, h⟩⟩
@[simp] theorem mem_interAll : mem p (interAll ss) d ↔ ∀ i, mem p (ss i) d := by
  simp [interAll]
@[simp] theorem mem_unionOn : mem p (unionOn J ts) d ↔ ∃ j, J j = true ∧ mem p (ts j) d := by
  simp only [unionOn, mem_bigOr, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
  exact ⟨fun ⟨_, ⟨i, c, e⟩, h⟩ => ⟨i, c, e ▸ h⟩, fun ⟨i, c, h⟩ => ⟨_, ⟨i, c, rfl⟩, h⟩⟩
@[simp] theorem mem_interOff :
    mem p (interOff J ss) d ↔ ∀ j, J j = false → mem p (ss j) d := by
  simp [interOff]
end

/-- For static types one materialization is enough. -/
theorem sub_static {t s : Ty} (ht : t.Static) (hs : s.Static) :
    Sub O t s ↔ ∀ d : D O, mem true t d → mem true s d :=
  ⟨fun h => h true, fun h p d m => by
    rw [mem_static s hs p true]; rw [mem_static t ht p true] at m; exact h d m⟩

/-- Subtyping is an emptiness problem: t ≤ s iff t ∖ s ≤ 𝟘. -/
theorem sub_iff_empty {t s : Ty} (hs : s.Static) : Sub O t s ↔ Sub O (.diff t s) .bot := by
  constructor
  · intro h p d m
    obtain ⟨m, n⟩ := mem_diff.1 m
    exact (n (by rw [mem_static s hs (!p) p]; exact h p d m)).elim
  · intro h p d m
    refine Classical.byContradiction fun n => mem_bot (h p d (mem_diff.2 ⟨m, fun k => n ?_⟩))
    rwa [mem_static s hs p (!p)]

/-- The set of a static type. -/
abbrev sem (O : Type) (t : Ty) : DSet O := mem true t

/-- A pair of a relation of the domain, and its first n inputs. -/
abbrev Pr (O : Type) := (Nat → O ⊕ D O) × Option (D O)
def prN (n : Nat) (r : Pr O) : NPair O n := (fun i => r.1 i, r.2)
def liN {n : Nat} (r : NPair O n) : Pr O :=
  (fun j => if h : j < n then r.1 ⟨j, h⟩ else .inr (.fn 0 []), r.2)
theorem pr_liN {n : Nat} (r : NPair O n) : prN n (liN r) = r := by simp [prN, liN]
def pr1 (r : Pr O) : Pair O := (r.1 0, r.2)
def li1 (r : Pair O) : Pr O := (fun _ => r.1, r.2)
theorem pr_li1 (r : Pair O) : pr1 (li1 r) = r := rfl

/-- The type `t` is the set of the relations of arity n all of whose pairs satisfy `A`. -/
def Den {P : Type} (n : Nat) (π : Pr O → P) (t : Ty) (A : P → Prop) : Prop :=
  ∀ d : D O, mem true t d ↔ ∃ R, d = .fn n R ∧ ∀ r ∈ R, A (π r)

theorem mem_arr_sem {t s : Ty} (ht : t.Static) :
    Den 1 pr1 (.arr1 t s) (Arr (sem O t) (sem O s)) := fun d => by
  simp only [mem_arr1, Arr, sem, pr1, mem_static t ht (!true) true]
theorem mem_sarr_sem {t s : Ty} (ht : t.Static) :
    Den 1 pr1 (.sarr t s) (SArr (sem O t) (sem O s)) := fun d => by
  simp only [mem, SArr, Arr, Cod, sem, pr1, mem_static t ht (!true) true]
theorem mem_arrows_sem {ts ss : Fin m → Ty} (ht : ∀ i, (ts i).Static) :
    Den 1 pr1 (arrows ts ss) fun r => ∀ i, Arr (sem O (ts i)) (sem O (ss i)) r := fun d => by
  have one : ∀ {P : Fin 1 → Prop}, (∀ i, P i) ↔ P 0 :=
    ⟨fun h => h 0, fun h i => by rw [Fin.fin_one_eq_zero i]; exact h⟩
  simp only [arrows, mem_arrs, List.forall_mem_map, List.mem_finRange, true_implies, Arr, sem, pr1,
    mem_static _ (ht _) (!true) true, one]
  exact Iff.rfl

theorem static_arrs {n : Nat} : ∀ {I : List (Arrow n)}, (∀ x ∈ I, (∀ i, (x.1 i).Static) ∧ x.2.Static) →
    (Ty.arrs I).Static
  | [], _ => trivial
  | x :: I, h => ⟨h x (by simp), static_arrs fun y hy => h y (by simp [hy])⟩
theorem static_arrows {ts ss : Fin m → Ty} (ht : ∀ i, (ts i).Static) (hs : ∀ i, (ss i).Static) :
    (arrows ts ss).Static := static_arrs (by simp only [List.forall_mem_map]; exact fun i _ => ⟨fun _ => ht i, hs i⟩)
theorem static_bigOr : ∀ {l : List Ty}, (∀ t ∈ l, t.Static) → (Ty.bigOr l).Static
  | [], _ => ⟨trivial, trivial⟩
  | t :: l, h => ⟨h t (by simp), static_bigOr fun y hy => h y (by simp [hy])⟩
theorem static_bigAnd : ∀ {l : List Ty}, (∀ t ∈ l, t.Static) → (Ty.bigAnd l).Static
  | [], _ => ⟨trivial, trivial⟩
  | t :: l, h => ⟨h t (by simp), static_bigAnd fun y hy => h y (by simp [hy])⟩
theorem static_unionAll {ts : Fin m → Ty} (h : ∀ i, (ts i).Static) : (unionAll ts).Static :=
  static_bigOr (by simp only [List.forall_mem_map]; exact fun i _ => h i)
theorem static_interAll {ts : Fin m → Ty} (h : ∀ i, (ts i).Static) : (interAll ts).Static :=
  static_bigAnd (by simp only [List.forall_mem_map]; exact fun i _ => h i)
theorem static_unionOn {ts : Fin m → Ty} (h : ∀ i, (ts i).Static) {J} : (unionOn J ts).Static :=
  static_bigOr (by simp only [List.forall_mem_map]; exact fun i _ => h i)
theorem static_interOff {ts : Fin m → Ty} (h : ∀ i, (ts i).Static) {J} : (interOff J ts).Static :=
  static_bigAnd (by simp only [List.forall_mem_map]; exact fun i _ => h i)

theorem stArr {t s : Ty} (h : t.Static) (h' : s.Static) : (Ty.arr1 t s).Static := ⟨fun _ => h, h'⟩
theorem stArrN {n : Nat} {ts : Fin n → Ty} {s : Ty} (h : ∀ i, (ts i).Static) (h' : s.Static) :
    (Ty.arr ts s).Static := ⟨h, h'⟩
theorem stSarr {t s : Ty} (h : t.Static) (h' : s.Static) : (Ty.sarr t s).Static := ⟨h, h'⟩
theorem stAnd {t s : Ty} (h : t.Static) (h' : s.Static) : (Ty.and t s).Static := ⟨h, h'⟩

/-- Inclusion between types given by conditions on pairs. -/
theorem sub_pairs {P : Type} {n : Nat} {π : Pr O → P} {ι : P → Pr O} (hι : ∀ r, π (ι r) = r)
    {t : Ty} {ss : Fin k → Ty} {A : P → Prop} {B : Fin k → P → Prop}
    (ht : t.Static) (hs : ∀ j, (ss j).Static) (eA : Den n π t A) (eB : ∀ j, Den n π (ss j) (B j)) :
    Sub O t (unionAll ss) ↔ ∃ j, ∀ r, A r → B j r := by
  rw [sub_static ht (static_unionAll hs), ← exists_parts (A := A) (B := B)]
  constructor
  · intro h R hR
    obtain ⟨j, m⟩ := mem_unionAll.1 (h (.fn n (R.map ι)) ((eA _).2 ⟨_, rfl, by
      simp only [List.forall_mem_map, hι]; exact hR⟩))
    obtain ⟨R', e, h'⟩ := (eB j _).1 m; cases e
    exact ⟨j, by simpa only [List.forall_mem_map, hι] using h'⟩
  · intro h d m
    obtain ⟨R, rfl, hR⟩ := (eA d).1 m
    obtain ⟨j, h'⟩ := h (R.map π) (by simpa only [List.forall_mem_map] using hR)
    exact mem_unionAll.2 ⟨j, (eB j _).2 ⟨R, rfl, by simpa only [List.forall_mem_map] using h'⟩⟩

theorem sub_pairsN {P : Type} {n : Nat} {π : Pr O → P} {ι : P → Pr O} (hι : ∀ r, π (ι r) = r)
    {t s : Ty} {A B : P → Prop} (ht : t.Static) (hs : s.Static) (eA : Den n π t A)
    (eB : Den n π s B) : Sub O t s ↔ ∀ r, A r → B r := by
  have e : Sub O t s ↔ Sub O t (unionAll fun _ : Fin 1 => s) := by
    simp only [Sub, mem_unionAll, exists_const]
  rw [e, sub_pairs hι ht (fun _ => hs) eA fun _ => eB]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨0, h⟩⟩
theorem sub_pairs1 {t s : Ty} {A B : Pair O → Prop} (ht : t.Static) (hs : s.Static)
    (eA : Den 1 pr1 t A) (eB : Den 1 pr1 s B) : Sub O t s ↔ ∀ r, A r → B r :=
  sub_pairsN pr_li1 ht hs eA eB

/-- Inclusion of domains: 𝒪 is in every domain, so a union of domains must not be empty. -/
theorem dom_le {a : Ty} {ts : Fin m → Ty} {P : Fin m → Prop} :
    (∀ u : O ⊕ D O, inp (sem O a) u → ∃ j, P j ∧ inp (sem O (ts j)) u) ↔
      ((∃ j, P j) ∨ ¬ Nonempty O) ∧ ∀ d, sem O a d → ∃ j, P j ∧ sem O (ts j) d := by
  constructor
  · refine fun h => ⟨?_, fun d => h (.inr d)⟩
    by_cases c : Nonempty O
    · obtain ⟨u⟩ := c; obtain ⟨j, hj, _⟩ := h (.inl u) trivial; exact .inl ⟨j, hj⟩
    · exact .inr c
  · rintro ⟨h1, h2⟩ (u | d) hu
    · obtain ⟨j, hj⟩ := h1.resolve_right fun c => c ⟨u⟩; exact ⟨j, hj, trivial⟩
    · exact h2 d hu

section
variable {ts ss : Fin m → Ty} {a b c d : Ty} (ht : ∀ i, (ts i).Static) (hs : ∀ i, (ss i).Static)
  (ha : a.Static) (hb : b.Static) (hc : c.Static) (hd : d.Static)
include ht

/-- The left-hand side ⋀ᵢ(tᵢ → sᵢ) ∧ (c → d)⋆ -/
theorem mem_left (hc : c.Static) : Den 1 pr1 (.and (arrows ts ss) (.sarr c d))
    fun r => (∀ i, Arr (sem O (ts i)) (sem O (ss i)) r) ∧ SArr (sem O c) (sem O d) r := fun e => by
  rw [mem_and, mem_arrows_sem ht, mem_sarr_sem hc]
  constructor
  · rintro ⟨⟨R, rfl, h⟩, R', e, h'⟩; cases e; exact ⟨R, rfl, fun r hr => ⟨h r hr, h' r hr⟩⟩
  · rintro ⟨R, rfl, h⟩; exact ⟨⟨R, rfl, fun r hr => (h r hr).1⟩, R, rfl, fun r hr => (h r hr).2⟩

include hs ha hb

/-- Theorem "Multi-arity Set-Containment" for the unary arrows of types, and one arrow on the
right: J is the set of the i with ι(i) = 1. -/
theorem weak_weak : Sub O (arrows ts ss) (.arr1 a b) ↔ ∀ J : Fin m → Bool,
    (((∃ j, J j = true) ∨ ¬ Nonempty O) ∧ Sub O a (unionOn J ts)) ∨
      ((∃ j, J j = false) ∧ Sub O (interOff J ss) b) := by
  rw [sub_pairs1 (static_arrows ht hs) (stArr ha hb) (mem_arrows_sem ht) (mem_arr_sem ha)]
  simp only [sub_static ha (static_unionOn ht), sub_static (static_interOff hs) hb, mem_unionOn,
    mem_interOff]
  constructor
  · intro h J
    refine Classical.byContradiction fun hc => ?_
    rw [← dom_le (O := O) (P := fun j => J j = true)] at hc
    simp only [not_or, Classical.not_forall, not_exists, not_and] at hc
    obtain ⟨⟨u, hu, h1⟩, h2⟩ := hc
    by_cases e : ∃ j, J j = false
    · obtain ⟨x, h3, h4⟩ := h2 e
      refine h4 (h (u, some x) (fun i k => ?_) hu)
      cases e : J i with
      | true => exact (h1 i e k).elim
      | false => exact h3 i e
    · refine h (u, none) (fun i k => (h1 i ?_ k).elim) hu
      simpa using fun k => e ⟨i, k⟩
  · rintro h ⟨u, o⟩ hP hu
    obtain ⟨J, j1, j2⟩ := split_J hP
    rcases h J with h | ⟨⟨j, e⟩, h⟩
    · obtain ⟨j, e, k⟩ := (dom_le (O := O) (P := fun j => J j = true)).2 h u hu
      exact (j1 j e k).elim
    · cases o with
      | none => exact (j2 j e).elim
      | some x => exact h x j2

include hc hd

/-- Theorem "strong-arrow-types". -/
theorem strong_weak : Sub O (.and (arrows ts ss) (.sarr c d)) (.arr1 a b) ↔
    Sub O a (.or (unionAll ts) c) ∧ ∀ J : Fin m → Bool,
      (((∃ j, J j = true) ∨ ¬ Nonempty O) ∧ Sub O a (unionOn J ts)) ∨
        Sub O (.and (interOff J ss) d) b := by
  rw [sub_pairs1 (stAnd (static_arrows ht hs) (stSarr hc hd)) (stArr ha hb) (mem_left ht hc)
    (mem_arr_sem ha), strong_arrow]
  simp only [sub_static ha (static_unionOn ht), sub_static ha (s := .or _ _) ⟨static_unionAll ht, hc⟩,
    sub_static (t := .and _ _) ⟨static_interOff hs, hd⟩ hb, mem_unionOn, mem_interOff, mem_or, mem_and,
    mem_unionAll, and_imp]
  refine and_congr ⟨fun h d => h (.inr d), fun h u hu => ?_⟩ (forall_congr' fun J =>
    or_congr (dom_le (O := O) (P := fun j => J j = true)) Iff.rfl)
  cases u with
  | inl => exact .inr trivial
  | inr x => exact h x hu

/-- Theorem "strong-strong". -/
theorem strong_strong : Sub O (.and (arrows ts ss) (.sarr c d)) (.sarr a b) ↔
    Sub O a (.or (unionAll ts) c) ∧ ∀ J : Fin m → Bool,
      Sub O .top (unionOn J ts) ∨ Sub O (.and (interOff J ss) d) b := by
  have e : Sub O (.and (arrows ts ss) (.sarr c d)) (.sarr a b) ↔
      Sub O (.and (arrows ts ss) (.sarr c d)) (.arr1 a b) ∧
      ∀ r, (∀ i, Arr (sem O (ts i)) (sem O (ss i)) r) ∧ SArr (sem O c) (sem O d) r →
        Cod (sem O b) r := by
    rw [sub_pairs1 (stAnd (static_arrows ht hs) (stSarr hc hd)) (stSarr ha hb) (mem_left ht hc)
        (mem_sarr_sem ha),
      sub_pairs1 (stAnd (static_arrows ht hs) (stSarr hc hd)) (stArr ha hb) (mem_left ht hc)
        (mem_arr_sem ha)]
    exact ⟨fun h => ⟨fun r k => (h r k).1, fun r k => (h r k).2⟩, fun h r k => ⟨h.1 r k, h.2 r k⟩⟩
  rw [e, strong_weak ht hs ha hb hc hd, strong_product]
  simp only [sub_static (t := .top) ⟨trivial, trivial⟩ (static_unionOn ht), mem_top, true_implies,
    sub_static (t := .and _ _) ⟨static_interOff hs, hd⟩ hb, mem_unionOn, mem_interOff, mem_and,
    and_imp]
  constructor
  · rintro ⟨⟨h1, _⟩, h2, h3⟩
    refine ⟨h1, fun J => ?_⟩
    by_cases hJ : ∃ j, J j = true
    · exact h3 J hJ
    · exact .inr fun x hx => h2 x fun i => hx i (by simpa using fun k => hJ ⟨i, k⟩)
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, fun J => (h2 J).imp (fun h => ⟨.inl ?_, fun p x _ => ?_⟩) id⟩, fun x hx => ?_,
      fun J _ => h2 J⟩
    · obtain ⟨j, e, _⟩ := h (.cst (.int 0)); exact ⟨j, e⟩
    · obtain ⟨j, e, k⟩ := h x
      exact mem_unionOn.2 ⟨j, e, by rwa [mem_static _ (ht j) p true]⟩
    · exact ((h2 fun _ => false).resolve_left fun h => by
        obtain ⟨_, e, _⟩ := h x; cases e) x fun i _ => hx i
omit hc hd

/-- Theorem "strong-no-strong-left". -/
theorem weak_strong : Sub O (arrows ts ss) (.sarr a b) ↔
    ((0 < m ∨ ¬ Nonempty O) ∧ Sub O a (unionAll ts)) ∧ ∀ J : Fin m → Bool,
      Sub O .top (unionOn J ts) ∨ Sub O (interOff J ss) b := by
  have e : Sub O (arrows ts ss) (.sarr a b) ↔ Sub O (arrows ts ss) (.arr1 a b) ∧
      ∀ r, (∀ i, Arr (sem O (ts i)) (sem O (ss i)) r) → Cod (sem O b) r := by
    rw [sub_pairs1 (static_arrows ht hs) (stSarr ha hb) (mem_arrows_sem ht)
        (mem_sarr_sem ha),
      sub_pairs1 (static_arrows ht hs) (stArr ha hb) (mem_arrows_sem ht) (mem_arr_sem ha)]
    exact ⟨fun h => ⟨fun r k => (h r k).1, fun r k => (h r k).2⟩, fun h r k => ⟨h.1 r k, h.2 r k⟩⟩
  rw [e, weak_weak ht hs ha hb, weak_product]
  simp only [sub_static (t := .top) ⟨trivial, trivial⟩ (static_unionOn ht), mem_top, true_implies,
    sub_static (static_interOff hs) hb, sub_static ha (static_unionOn ht),
    sub_static ha (static_unionAll ht), mem_unionAll, mem_unionOn, mem_interOff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun J => (h2 J).imp And.right id⟩
    rcases h1 fun _ => true with ⟨h, h'⟩ | ⟨⟨_, e⟩, _⟩
    · refine ⟨h.imp (fun ⟨j, _⟩ => Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt) id, fun x hx => ?_⟩
      obtain ⟨j, _, k⟩ := h' x hx; exact ⟨j, k⟩
    · cases e
  · rintro ⟨⟨h0, h1⟩, h2⟩
    have ne : ∀ {J : Fin m → Bool}, (∀ x : D O, ∃ j, J j = true ∧ mem true (ts j) x) →
        ∃ j, J j = true := fun h => by
      obtain ⟨j, e, _⟩ := h (.cst (.int 0)); exact ⟨j, e⟩
    refine ⟨fun J => ?_, fun J => (h2 J).imp (fun h => ⟨ne h, h⟩) id⟩
    by_cases hJ : ∃ j, J j = false
    · exact (h2 J).imp (fun h => ⟨.inl (ne h), fun x _ => h x⟩) fun h => ⟨hJ, h⟩
    · have all : ∀ j, J j = true := fun j => by simpa using fun k => hJ ⟨j, k⟩
      refine .inl ⟨h0.imp (fun h => ⟨⟨0, h⟩, all _⟩) id, fun x hx => ?_⟩
      obtain ⟨j, k⟩ := h1 x hx; exact ⟨j, all j, k⟩
end

/-- Lemma "strong-intersection" on types. -/
theorem sarrs_inter {us ws : Fin m → Ty} (hm : 0 < m) (hu : ∀ i, (us i).Static) {e : D O} :
    mem true (interAll fun i => .sarr (us i) (ws i)) e ↔
      mem true (.sarr (unionAll us) (interAll ws)) e := by
  rw [mem_sarr_sem (static_unionAll hu) e, mem_interAll]
  simp only [mem_sarr_sem (hu _) e]
  have key : ∀ r : Pair O, SArr (sem O (unionAll us)) (sem O (interAll ws)) r ↔
      ∀ i, SArr (sem O (us i)) (sem O (ws i)) r := fun r => by
    rw [strong_intersection hm]
    have e1 : sem O (unionAll us) = fun d => ∃ i, sem O (us i) d := funext fun d => propext mem_unionAll
    have e2 : sem O (interAll ws) = fun d => ∀ i, sem O (ws i) d := funext fun d => propext mem_interAll
    rw [e1, e2]
  simp only [key]
  constructor
  · intro h
    obtain ⟨R, rfl, _⟩ := h ⟨0, hm⟩
    refine ⟨R, rfl, fun r hr i => ?_⟩
    obtain ⟨R', e, h'⟩ := h i; cases e; exact h' r hr
  · rintro ⟨R, rfl, h⟩ i; exact ⟨R, rfl, fun r hr => h r hr i⟩

/-- An inclusion in a finite union of weak and strong arrows is an inclusion in one of them. -/
theorem sub_union {t : Ty} {A : Pair O → Prop} (ht : t.Static)
    (eA : Den 1 pr1 t A)
    {as bs : Fin k → Ty} {as' bs' : Fin l → Ty} (h1 : ∀ i, (as i).Static) (h2 : ∀ i, (bs i).Static)
    (h3 : ∀ i, (as' i).Static) (h4 : ∀ i, (bs' i).Static) :
    Sub O t (.or (unionAll fun j => .arr1 (as j) (bs j)) (unionAll fun j => .sarr (as' j) (bs' j))) ↔
      (∃ j, Sub O t (.arr1 (as j) (bs j))) ∨ ∃ j, Sub O t (.sarr (as' j) (bs' j)) := by
  constructor
  · intro h
    refine Classical.byContradiction fun hc => ?_
    simp only [not_or, not_exists] at hc
    have w1 : ∀ j, ∃ r, A r ∧ ¬ Arr (sem O (as j)) (sem O (bs j)) r := fun j => by
      have := hc.1 j
      rw [sub_pairs1 ht (stArr (h1 j) (h2 j)) eA (mem_arr_sem (h1 j))] at this
      simpa only [Classical.not_forall, exists_prop] using this
    have w2 : ∀ j, ∃ r, A r ∧ ¬ SArr (sem O (as' j)) (sem O (bs' j)) r := fun j => by
      have := hc.2 j
      rw [sub_pairs1 ht (stSarr (h3 j) (h4 j)) eA (mem_sarr_sem (h3 j))] at this
      simpa only [Classical.not_forall, exists_prop] using this
    let R := ((List.finRange k).map fun j => Classical.choose (w1 j)) ++
      (List.finRange l).map fun j => Classical.choose (w2 j)
    have := h true (.fn 1 (R.map li1)) ((eA _).2 ⟨_, rfl, by
      simp only [List.forall_mem_map, pr_li1]
      intro r hr
      rcases List.mem_append.1 hr with hr | hr <;> obtain ⟨j, _, rfl⟩ := List.mem_map.1 hr
      · exact (Classical.choose_spec (w1 j)).1
      · exact (Classical.choose_spec (w2 j)).1⟩)
    rcases mem_or.1 this with m | m <;> obtain ⟨j, m⟩ := mem_unionAll.1 m
    · obtain ⟨R', e, h'⟩ := (mem_arr_sem (h1 j) _).1 m; cases e
      exact (Classical.choose_spec (w1 j)).2
        (h' _ (List.mem_map_of_mem (List.mem_append.2 (.inl (List.mem_map_of_mem (List.mem_finRange j))))))
    · obtain ⟨R', e, h'⟩ := (mem_sarr_sem (h3 j) _).1 m; cases e
      exact (Classical.choose_spec (w2 j)).2
        (h' _ (List.mem_map_of_mem (List.mem_append.2 (.inr (List.mem_map_of_mem (List.mem_finRange j))))))
  · rintro (⟨j, h⟩ | ⟨j, h⟩) p d m
    · exact mem_or.2 (.inl (mem_unionAll.2 ⟨j, h p d m⟩))
    · exact mem_or.2 (.inr (mem_unionAll.2 ⟨j, h p d m⟩))

/-- **Theorem "Subtyping with weak/strong arrows"**, with a non-empty family (uᵢ → wᵢ)⋆ of strong
arrows on the left. `strong_weak` and `strong_strong` then give the conditions of the two
branches, with c = ⋁ᵢ uᵢ and d = ⋀ᵢ wᵢ. -/
theorem algo_strong {ts ss : Fin m → Ty} {n : Nat} {us ws : Fin n → Ty} (hn : 0 < n)
    {as bs : Fin k → Ty} {as' bs' : Fin l → Ty} (ht : ∀ i, (ts i).Static) (hs : ∀ i, (ss i).Static)
    (hu : ∀ i, (us i).Static) (hw : ∀ i, (ws i).Static) (h1 : ∀ i, (as i).Static)
    (h2 : ∀ i, (bs i).Static) (h3 : ∀ i, (as' i).Static) (h4 : ∀ i, (bs' i).Static) :
    let L : Ty := .and (arrows ts ss) (.sarr (unionAll us) (interAll ws))
    Sub O (.and (arrows ts ss) (interAll fun i => .sarr (us i) (ws i)))
        (.or (unionAll fun j => .arr1 (as j) (bs j)) (unionAll fun j => .sarr (as' j) (bs' j))) ↔
      (∃ j, Sub O L (.arr1 (as j) (bs j))) ∨ ∃ j, Sub O L (.sarr (as' j) (bs' j)) := by
  intro L
  have sL : L.Static := ⟨static_arrows ht hs, static_unionAll hu, static_interAll hw⟩
  have sR : (Ty.or (unionAll fun j => .arr1 (as j) (bs j))
      (unionAll fun j => .sarr (as' j) (bs' j))).Static :=
    ⟨static_unionAll fun j => stArr (h1 j) (h2 j), static_unionAll fun j => ⟨h3 j, h4 j⟩⟩
  rw [← sub_union sL (mem_left ht (static_unionAll hu)) h1 h2 h3 h4,
    sub_static (t := .and _ _) (stAnd (static_arrows ht hs) (static_interAll fun i => stSarr (hu i) (hw i))) sR,
    sub_static sL sR]
  simp only [L, mem_and, sarrs_inter hn hu]

/-- Without strong arrows on the left. -/
theorem algo_weak {ts ss : Fin m → Ty} {as bs : Fin k → Ty} {as' bs' : Fin l → Ty}
    (ht : ∀ i, (ts i).Static) (hs : ∀ i, (ss i).Static) (h1 : ∀ i, (as i).Static)
    (h2 : ∀ i, (bs i).Static) (h3 : ∀ i, (as' i).Static) (h4 : ∀ i, (bs' i).Static) :
    Sub O (arrows ts ss)
        (.or (unionAll fun j => .arr1 (as j) (bs j)) (unionAll fun j => .sarr (as' j) (bs' j))) ↔
      (∃ j, Sub O (arrows ts ss) (.arr1 (as j) (bs j))) ∨
        ∃ j, Sub O (arrows ts ss) (.sarr (as' j) (bs' j)) :=
  sub_union (static_arrows ht hs) (mem_arrows_sem ht) h1 h2 h3 h4

/-- Corollary "One-strong target". -/
theorem one_strong {t s a b c d : Ty} (ht : t.Static) (hs : s.Static) (ha : a.Static)
    (hb : b.Static) (hc : c.Static) (hd : d.Static) :
    Sub O (.and (.arr1 t s) (.sarr c d)) (.sarr a b) ↔
      Sub O a (.or t c) ∧ Sub O (.and s d) b ∧ (Sub O .top t ∨ Sub O d b) := by
  have h := strong_strong (O := O) (m := 1) (ts := fun _ => t) (ss := fun _ => s)
    (fun _ => ht) (fun _ => hs) ha hb hc hd
  have e0 : Sub O (.and (.arr1 t s) (.sarr c d)) (.sarr a b) ↔
      Sub O (.and (arrows (m := 1) (fun _ => t) fun _ => s) (.sarr c d)) (.sarr a b) := by
    refine forall_congr' fun p => forall_congr' fun x => ?_
    rw [mem_and, mem_and]
    refine imp_congr (and_congr ?_ Iff.rfl) Iff.rfl
    rw [mem_arr1]
    simp only [arrows, mem_arrs, List.forall_mem_map, List.mem_finRange, true_implies]
    exact ⟨fun ⟨R, e, h⟩ => ⟨R, e, fun r hr _ k => h r hr (k 0)⟩,
      fun ⟨R, e, h⟩ => ⟨R, e, fun r hr k => h r hr 0 fun i => by
        rw [Fin.fin_one_eq_zero i]; exact k⟩⟩
  rw [e0, h]
  simp only [Sub, mem_or, mem_and, mem_unionAll, mem_unionOn, mem_interOff, exists_const]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun p x hx => h1 p x hx, fun p x hx => ?_, ?_⟩
    · exact ((h2 fun _ => false).resolve_left fun k => by
        obtain ⟨_, e, _⟩ := k p x mem_top; cases e) p x ⟨fun _ _ => hx.1, hx.2⟩
    · exact (h2 fun _ => true).imp (fun k p x hx => (k p x hx).choose_spec.2)
        fun k p x hx => k p x ⟨fun _ e => (by cases e), hx⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun J => ?_⟩
    cases e : J 0 with
    | true =>
      exact h3.imp (fun k p x hx => ⟨0, e, k p x hx⟩) fun k p x hx => k p x hx.2
    | false => exact .inr fun p x hx => h2 p x ⟨hx.1 0 e, hx.2⟩

/-! ### Set containment and the algorithm on types, for any arity -/

/-- Φ'_n on types. -/
def PhiTy (O : Type) {n : Nat} : List (Arrow n) → (Fin n → Bool × Ty) → Bool × Ty → Prop
  | [], ts, t => (∃ i, (ts i).1 = true ∧ Sub O (ts i).2 .bot) ∨ (t.1 = true ∧ Sub O t.2 .bot)
  | f :: P, ts, t => PhiTy O P ts (true, .and t.2 f.2) ∧
      ∀ j, PhiTy O P (upd ts j (true, .diff (ts j).2 (f.1 j))) t

/-- The arrow of sets given by an arrow of types. -/
def semArr (O : Type) {n : Nat} (f : Arrow n) : NArr O n := (fun i => sem O (f.1 i), sem O f.2)

theorem sub_bot {t : Ty} (h : t.Static) : Sub O t .bot ↔ ∀ d, ¬ sem O t d := by
  rw [sub_static h (show Ty.bot.Static from ⟨trivial, trivial⟩)]
  exact forall_congr' fun d => ⟨fun h m => mem_bot (h m), fun h m => (h m).elim⟩

theorem phiTy_iff {n : Nat} : ∀ (P : List (Arrow n)) (ts : Fin n → Bool × Ty) (t : Bool × Ty),
    (∀ f ∈ P, (∀ i, (f.1 i).Static) ∧ f.2.Static) → (∀ i, (ts i).2.Static) → t.2.Static →
    (PhiTy O P ts t ↔
      Phi' (P.map (semArr O)) (fun i => ((ts i).1, sem O (ts i).2)) (t.1, sem O t.2))
  | [], ts, t, _, hts, ht => by
    simp only [PhiTy, List.map_nil, Phi', sub_bot (hts _), sub_bot ht]
  | f :: P, ts, t, hP, hts, ht => by
    simp only [List.forall_mem_cons] at hP
    simp only [PhiTy, List.map_cons, Phi']
    rw [phiTy_iff P ts _ hP.2 hts (stAnd ht hP.1.2)]
    refine and_congr (iff_of_eq ?_) (forall_congr' fun j => ?_)
    · congr 2; funext d; exact propext mem_and
    · rw [phiTy_iff P _ t hP.2 (fun i => ?_) ht]
      · refine iff_of_eq ?_
        congr 1; funext i; simp only [upd]; split
        · congr 1; funext d
          simp only [sem, semArr, mem_diff, mem_static _ (hP.1.1 j) (!true) true]
        · rfl
      · simp only [upd]; split
        · exact stAnd (hts j) (hP.1.1 j)
        · exact hts i

theorem mem_arrs_sem {n : Nat} {P : List (Arrow n)} (hP : ∀ f ∈ P, ∀ i, (f.1 i).Static) :
    Den n (prN n) (.arrs P) fun r => ∀ f ∈ P, Fib (semArr O f).1 (semArr O f).2 r := fun d => by
  rw [mem_arrs]
  refine exists_congr fun R => and_congr Iff.rfl (forall_congr' fun r => forall_congr' fun _ =>
    forall_congr' fun f => forall_congr' fun hf => ?_)
  simp only [Fib, semArr, sem, prN, fun i => mem_static (O := O) (f.1 i) (hP f hf i) (!true) true]
theorem mem_arrN_sem {n : Nat} {ts : Fin n → Ty} {t : Ty} (hts : ∀ i, (ts i).Static) :
    Den n (prN n) (.arr ts t) (Fib (fun i => sem O (ts i)) (sem O t)) := fun d => by
  simp only [mem, Fib, sem, prN, fun i => mem_static (O := O) (ts i) (hts i) (!true) true]

/-- Theorem "Multi-arity Set-Containment" on types. -/
theorem arrs_containment {n : Nat} {P : Fin m → Arrow n} {N : Fin k → Arrow n}
    (hP : ∀ i, (∀ l, ((P i).1 l).Static) ∧ (P i).2.Static)
    (hN : ∀ j, (∀ l, ((N j).1 l).Static) ∧ (N j).2.Static) :
    Sub O (.arrs ((List.finRange m).map P)) (unionAll fun j => .arr (N j).1 (N j).2) ↔
      ∃ j, Contained (fun i l => sem O ((P i).1 l)) (fun i => sem O (P i).2)
        (fun l => sem O ((N j).1 l)) (sem O (N j).2) := by
  rw [sub_pairs pr_liN (static_arrs (by simp only [List.forall_mem_map]; exact fun i _ => hP i))
    (fun j => stArrN (hN j).1 (hN j).2)
    (mem_arrs_sem (by simp only [List.forall_mem_map]; exact fun i _ => (hP i).1))
    fun j => mem_arrN_sem (hN j).1]
  simp only [← contained_iff, List.forall_mem_map, List.mem_finRange, true_implies, semArr]

/-- **Theorem "arity-decide" on types**: Φ'_n decides ⋀P ≤ (t₁, …, t_n) → t. -/
theorem phiTy_decides {n : Nat} {P : List (Arrow n)} {ts : Fin n → Ty} {t : Ty}
    (hP : ∀ f ∈ P, (∀ i, (f.1 i).Static) ∧ f.2.Static) (hts : ∀ i, (ts i).Static) (ht : t.Static) :
    Sub O (.arrs P) (.arr ts t) ↔ PhiTy O P (fun i => (beta O, ts i)) (false, .neg t) := by
  have e : sem O (.neg t) = fun d => ¬ sem O t d := funext fun d => propext (by
    simp only [sem, mem_neg, mem_static t ht (!true) true])
  rw [phiTy_iff P _ (false, .neg t) hP hts ht, e, ← phi'_decides,
    sub_pairsN pr_liN (static_arrs hP) (stArrN hts ht) (mem_arrs_sem fun f hf => (hP f hf).1)
      (mem_arrN_sem hts)]
  simp only [List.forall_mem_map]
  constructor
  · exact fun h R hR r hr => h r fun f hf => hR f hf r hr
  · intro h r hr
    exact h [r] (fun f hf r' hr' => by rw [List.mem_singleton.1 hr']; exact hr f hf) r (by simp)

/-! ### The two interpretations (Remark "Lanvin's interpretation") -/

/-- int → int ≤ 𝟘 → bool holds without ℧ only. -/
theorem two_models : Sub Empty (.arr1 .int .int) (.arr1 .bot .bool) ∧
    ¬ Sub Unit (.arr1 .int .int) (.arr1 .bot .bool) := by
  constructor
  · intro p d m
    rw [mem_arr1] at m ⊢
    obtain ⟨R, rfl, _⟩ := m
    refine ⟨R, rfl, fun r _ k => ?_⟩
    match h : r.1 0, k with
    | .inl u, _ => exact u.elim
    | .inr d, k => exact (mem_bot k).elim
  · intro h
    have := h true (.fn 1 [(fun _ => .inl (), some (.cst (.int 1)))]) (by
      rw [mem_arr1]; exact ⟨_, rfl, by simp [out, mem]⟩)
    rw [mem_arr1] at this
    obtain ⟨R, e, k⟩ := this; cases e
    obtain ⟨c, e, h⟩ := k (fun _ => .inl (), some (.cst (.int 1))) (by simp) trivial
    cases e; exact h

/-- ? → ? ≤ ? → 𝟘 holds without ℧ only. -/
theorem two_models_dyn : Sub Empty (.arr1 .dyn .dyn) (.arr1 .dyn .bot) ∧
    ¬ Sub Unit (.arr1 .dyn .dyn) (.arr1 .dyn .bot) := by
  refine ⟨fun p d m => ?_, fun h => ?_⟩
  · rw [mem_arr1] at m ⊢
    obtain ⟨R, rfl, h⟩ := m
    refine ⟨R, rfl, fun r hr k => ?_⟩
    have := h r hr k
    match hu : r.1 0, ho : r.2 with
    | .inl u, _ => exact u.elim
    | .inr d, none => rw [ho] at this; exact this.elim
    | .inr d, some e =>
      rw [hu] at k; rw [ho] at this
      cases p with
      | true => simp [inp] at k
      | false => simp [out] at this
  have := h true (.fn 1 [(fun _ => .inl (), some (.cst (.int 1)))]) (by
    rw [mem_arr1]; exact ⟨_, rfl, by simp [out]⟩)
  rw [mem_arr1] at this
  obtain ⟨R, e, k⟩ := this; cases e
  exact mem_bot (k (fun _ => .inl (), some (.cst (.int 1))) (by simp) trivial)

end Types
end CoreElixir
