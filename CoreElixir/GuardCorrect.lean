import CoreElixir.GuardEnv
/-!
# Correctness of the guard analysis (Appendix "Correctness of Guard Analysis")

The paper states the lemmas for a judgment v ⊩ t on values. Here v ⊩ t is read as: all the
points of a family of points of v belong to t (`Pts.In`). One point is either in a type or in
its negation, so only the easy part of Lemma "Hulls" is needed (environments decrease), and not
its corollary on dichotomy.
-/
namespace CoreElixir
variable {O : Type}

/-! ### The order on types -/

theorem PV.comp_eq {v : Tm} {d : D O} (h : PV v d) : comp O d = rank v := by
  cases h with
  | @cst c => cases c <;> rfl
  | lam | tup => rfl

/-- t <type s implies v <term w, and not w <term v. -/
theorem TyLt.sound {t s : Ty} {v w : Tm} {d d' : D O} (h : TyLt O t s) (hv : PV v d)
    (hw : PV w d') (m : mem true t d) (m' : mem true s d') : TermLt v w ∧ ¬ TermLt w v := by
  obtain ⟨b, b', ⟨c, hb⟩, ⟨c', hb'⟩, l⟩ := h
  have h1 := hb d m
  have h2 := hb' d' m'
  rw [hv.comp_eq] at h1; rw [hw.comp_eq] at h2
  have low : rank v < rank w → TermLt v w ∧ ¬ TermLt w v := fun r => by
    refine ⟨.rank r, fun k => ?_⟩
    cases k <;> simp only [rank] at * <;> omega
  by_cases r : rank v < rank w
  · exact low r
  cases c with
  | int | fn | atomTok | tupTok => 
    cases c' <;> simp only [Bound.lt, Bound.comp] at l h1 h2 <;> omega
  | @atom a _ ha hm =>
    cases c' with
    | @atom a' _ _ hm' =>
      simp only [Bound.lt, Bound.comp] at l h1 h2
      cases hv with
      | lam | tup => simp only [rank] at h1; omega
      | @cst c =>
        cases hw with
        | lam | tup => simp only [rank] at r h1; cases c <;> simp only [rank] at * <;> omega
        | @cst c' =>
          cases c <;> cases c' <;> simp only [rank] at h1 h2 r <;> try omega
          next x y =>
          have e := hm x m
          have e' := hm' y m'
          simp only [ite_true] at e
          simp only [Bool.false_eq_true, ite_false] at e'
          have key : x < y ∧ ¬ y < x := by grind
          refine ⟨.atom key.1, fun k => ?_⟩
          cases k with
          | rank k => simp [rank] at k
          | atom k => exact key.2 k
    | _ => simp only [Bound.lt, Bound.comp] at l h1 h2; omega
  | @tup n _ ha hm =>
    cases c' with
    | @tup n' _ _ hm' =>
      simp only [Bound.lt, Bound.comp] at l h1 h2
      cases hw with
      | lam => simp only [rank] at h2; omega
      | @cst c => cases c <;> simp only [rank] at h2 <;> omega
      | @tup k' ws ds' _ =>
        cases hv with
        | lam => simp only [rank] at r; omega
        | @cst c => cases c <;> simp only [rank] at r <;> omega
        | @tup k vs ds _ =>
          have e := hm k ⟨_, m⟩
          have e' := hm' k' ⟨_, m'⟩
          simp only [ite_true] at e
          simp only [Bool.false_eq_true, ite_false] at e'
          refine ⟨.tupLen (by omega), fun q => ?_⟩
          cases q with
          | rank q => simp [rank] at q
          | tupLen q => omega
          | tup => omega
    | _ => simp only [Bound.lt, Bound.comp] at l h1 h2; omega

/-! ### Atoms and tests -/

section
variable {σ : List Tm} {δ : List (D O)} (hσ : PVs σ δ)
include hσ

/-- Lemma "Atoms": a typed atom evaluates to a value of its type. -/
theorem AType.eval {Θ : List Ty} {q : Bool} (hl : Θ.length = δ.length) (m : EnvMem q Θ δ)
    {a s} (h : AType O Θ a s) : ∃ w, ∃ d : D O, AEval σ a w ∧ PV w d ∧ mem q s d := by
  induction h with
  | @cst c => exact ⟨_, .cst c, .cst, .cst, by simp [mem]⟩
  | @var i t h =>
    have hi : i < δ.length := hl ▸ lt_of_get h
    have hi' : i < σ.length := hσ.1 ▸ hi
    refine ⟨_, _, .var (List.getElem?_eq_getElem hi'), hσ.2 i _ _ (List.getElem?_eq_getElem hi')
      (List.getElem?_eq_getElem hi), ?_⟩
    have := m i _ (List.getElem?_eq_getElem hi)
    rwa [h] at this
  | tup _ ih =>
    have c := fun i => Classical.choose_spec (Classical.choose_spec (ih i))
    exact ⟨_, _, .tup fun i => (c i).1, .tup fun i => (c i).2.1, by
      rw [mem]; exact ⟨_, rfl, fun i => (c i).2.2⟩⟩
  | @proj i a n ts K _ _ ih1 ih2 =>
    obtain ⟨v, d, ev, pv, mv⟩ := ih1
    obtain ⟨w, d', ew, pw, mw⟩ := ih2
    simp only [indices, mem_bigOr, List.mem_map] at mv
    obtain ⟨_, ⟨k, hk, rfl⟩, mv⟩ := mv
    simp only [mem] at mv; subst mv
    rw [mem] at mw
    obtain ⟨n', ds, l, rfl, mw⟩ := mw
    cases pv; cases pw with
    | tup pw =>
      exact ⟨_, _, .proj (k.castLE l) ev ew, pw _,
        mem_bigOr.2 ⟨_, List.mem_map_of_mem hk, mw k⟩⟩
  | size _ ih =>
    obtain ⟨w, d', ew, pw, mw⟩ := ih
    simp only [mem] at mw; obtain ⟨n, ds, rfl⟩ := mw
    cases pw with
    | tup pw => exact ⟨_, _, .size ew, .cst, by simp [mem]⟩
  | sub _ s ih => obtain ⟨w, d, e, p, m⟩ := ih; exact ⟨w, d, e, p, s q d m⟩

/-- An atom whose type is a test evaluates in the test. -/
theorem AType.evalT {Θ : List Ty} {q : Bool} (hl : Θ.length = δ.length) (m : EnvMem q Θ δ)
    {a} {τ : Test} (h : AType O Θ a τ.ty) : ∃ w, AEval σ a w ∧ τ.Has w := by
  obtain ⟨w, d, e, p, m⟩ := h.eval hσ hl m; exact ⟨w, e, (PV.test τ q p).2 m⟩

end

theorem has_topT {v : Tm} : topT.Has v := by simp only [topT, Test.Has]; exact Classical.em _
theorem has_tupTop {v : Tm} : Test.tupTop.Has v ↔ ∃ (n : Nat) (vs : Fin n → Tm), v = .tup vs := by
  simp [Test.Has]
theorem has_tupN {i : Nat} {n : Nat} {vs : Fin n → Tm} : (tupN i).Has (.tup vs) ↔ n = i := by
  simp only [tupN, Test.Has]
  constructor
  · rintro ⟨_, e, _⟩; cases e; rfl
  · rintro rfl; exact ⟨vs, rfl, fun _ => has_topT⟩
theorem has_tupGt {i : Nat} {v : Tm} : (tupGt i).Has v ↔
    ∃ (n : Nat) (vs : Fin n → Tm), v = .tup vs ∧ i < n := by
  simp only [tupGt, Test.Has]
  constructor
  · rintro ⟨n, vs, l, e, _⟩; exact ⟨n, vs, e, l⟩
  · rintro ⟨n, vs, e, l⟩; exact ⟨n, vs, l, e, fun _ => has_topT⟩
theorem has_tupAt {i : Nat} {τ : Test} {n : Nat} {vs : Fin n → Tm} (l : i < n) :
    (tupAt i τ).Has (.tup vs) ↔ τ.Has (vs ⟨i, l⟩) := by
  simp only [tupAt, Test.Has]
  constructor
  · rintro ⟨n, vs', l', e, h⟩; cases e
    have := h ⟨i, Nat.lt_succ_self i⟩
    simpa using this
  · refine fun h => ⟨n, vs, l, rfl, fun j => ?_⟩
    split
    · next e => have : j.castLE l = ⟨i, l⟩ := Fin.ext e
                rw [this]; exact h
    · exact has_topT

/-- Equality with a constant is the test of the constant. -/
theorem IsConst.veq {c : Test} (hc : IsConst c) : ∀ {u w : Tm}, c.Has u → IsVal w →
    (VEq u w ↔ c.Has w) := by
  induction hc with
  | @cst c =>
    intro u w h hw
    simp only [Test.Has] at h ⊢; subst h
    cases hw <;> simp [VEq, strip, eq_comm]
  | @tup n τs _ ih =>
    intro u w h hw
    simp only [Test.Has] at h ⊢
    obtain ⟨us, rfl, h⟩ := h
    cases hw with
    | cst | lam => simp [VEq, strip]
    | @tup k ws hws =>
      constructor
      · intro e
        simp only [VEq, strip, Tm.tup.injEq] at e
        obtain ⟨rfl, e⟩ := e
        have e := eq_of_heq e
        exact ⟨ws, rfl, fun i => (ih i (h i) (hws i)).1 (congrFun e i)⟩
      · rintro ⟨ws', e, k⟩; cases e
        simp only [VEq, strip]; congr 1; funext i
        exact (ih i (h i) (hws i)).2 (k i)

theorem VEq.symm {v w : Tm} : VEq v w ↔ VEq w v := ⟨Eq.symm, Eq.symm⟩

/-! ### Evaluation of tests and comparisons -/

section
variable {σ : List Tm}
theorem isOf_true {a : GAtom} {τ : Test} : GEval σ (.isOf a τ) true ↔ ∃ v, AEval σ a v ∧ τ.Has v :=
  ⟨fun h => by cases h with | isOf h k => exact ⟨_, h, k.1 rfl⟩,
   fun ⟨_, h, k⟩ => .isOf h (by simp [k])⟩
theorem isOf_ev {a : GAtom} {τ : Test} : (∃ b, GEval σ (.isOf a τ) b) ↔ ∃ v, AEval σ a v := by
  classical
  exact ⟨fun ⟨_, h⟩ => by cases h with | isOf h _ => exact ⟨_, h⟩,
    fun ⟨v, h⟩ => ⟨decide (τ.Has v), .isOf h (by simp)⟩⟩
theorem cmp_true {o : Cmp} {a a' : GAtom} : GEval σ (.cmp o a a') true ↔
    ∃ v w, AEval σ a v ∧ AEval σ a' w ∧ o.Holds v w :=
  ⟨fun h => by cases h with | cmp h h' k => exact ⟨_, _, h, h', k.1 rfl⟩,
   fun ⟨_, _, h, h', k⟩ => .cmp h h' (by simp [k])⟩
theorem cmp_ev {o : Cmp} {a a' : GAtom} : (∃ b, GEval σ (.cmp o a a') b) ↔
    (∃ v, AEval σ a v) ∧ ∃ w, AEval σ a' w := by
  classical
  exact ⟨fun ⟨_, h⟩ => by cases h with | cmp h h' _ => exact ⟨⟨_, h⟩, _, h'⟩,
    fun ⟨⟨v, h⟩, w, h'⟩ => ⟨decide (o.Holds v w), .cmp h h' (by simp)⟩⟩
end

/-! ### Safe and success environments -/

/-- Points of the captured values, for a match v/p = σ. -/
def Adm (p : Pat) (σ : List Tm) (δ : List (D O)) : Prop := PVs σ δ ∧ ∃ d, p.DMatch d δ

/-- A non-empty family of points, each with the materialization in which it is considered. It
plays the role of v/p ⊩ Γ: the points of a generator of the value. -/
structure Fam (O : Type) (p : Pat) (σ : List Tm) where
  P : Bool → List (D O) → Prop
  ne : ∃ q δ, P q δ
  adm : ∀ q δ, P q δ → Adm p σ δ

/-- All the points of the family are in Γ. -/
def In {p σ} (F : Fam O p σ) (Γ : List Ty) : Prop := ∀ q δ, F.P q δ → EnvMem q Γ δ
/-- Some point is in Γ⇑. -/
def W (O : Type) (p : Pat) (σ : List Tm) (Γ : List Ty) : Prop :=
  ∃ δ : List (D O), Adm p σ δ ∧ EnvMem true Γ δ

theorem In.up {p σ} {F : Fam O p σ} {Γ : List Ty} (h : In F Γ) : W O p σ Γ := by
  obtain ⟨q, δ, k⟩ := F.ne; exact ⟨δ, F.adm q δ k, (h q δ k).up⟩

theorem W.fam {p σ} {Γ : List Ty} (h : W O p σ Γ) : ∃ F : Fam O p σ, In F Γ := by
  obtain ⟨δ, a, m⟩ := h
  exact ⟨⟨fun q δ' => q = true ∧ δ' = δ, ⟨true, δ, rfl, rfl⟩, fun _ _ h => h.2 ▸ a⟩,
    fun q δ' h => by obtain ⟨rfl, rfl⟩ := h; exact m⟩

theorem W.mono {p σ} {Γ Γ' : List Ty} (h : W O p σ Γ)
    (k : ∀ δ : List (D O), Adm p σ δ → EnvMem true Γ δ → EnvMem true Γ' δ) : W O p σ Γ' := by
  obtain ⟨δ, a, m⟩ := h; exact ⟨δ, a, k δ a m⟩

/-- Lemma "Safe/Success environments", (G1)-(G4). (G1) and (G3) choose one environment for a
whole family of points; for (G2) and (G4) one point suffices. `mono` and `smono` are the parts
of Lemma "Hulls" that are needed: the environments of the result are below Γ. -/
structure Correct (O : Type) (p : Pat) (σ : List Tm) (Γ : List Ty) (g : Guard) (R : GRes) :
    Prop where
  g1 : ∀ q : Fam O p σ, In q Γ → (∃ b, GEval σ g b) → ∃ Φ b S, R = .ok Φ b S ∧ In q Φ
  g2 : ∀ Φ S, R = .ok Φ true S → W O p σ Φ → ∃ b, GEval σ g b
  g3 : ∀ q : Fam O p σ, In q Γ → GEval σ g true → ∃ x ∈ R.succ, In q x.1
  g4 : ∀ x ∈ R.succ, x.2 = true → W O p σ x.1 → GEval σ g true
  mono : ∀ Φ b S, R = .ok Φ b S → Φ.length = p.vars ∧ (W O p σ Φ → W O p σ Γ)
  smono : ∀ x ∈ R.succ, x.1.length = p.vars ∧ (W O p σ x.1 → W O p σ Γ)

theorem AType.evalW {p σ} {Γ : List Ty} (hl : Γ.length = p.vars) (m : W O p σ Γ) {a s}
    (h : AType O Γ a s) : ∃ w, ∃ d : D O, AEval σ a w ∧ PV w d ∧ mem true s d := by
  obtain ⟨δ, ⟨hσ, d, hd⟩, m⟩ := m; exact h.eval hσ (hl.trans hd.length.symm) m
theorem AType.evalTW {p σ} {Γ : List Ty} (hl : Γ.length = p.vars) (m : W O p σ Γ) {a}
    {τ : Test} (h : AType O Γ a τ.ty) : ∃ w, AEval σ a w ∧ τ.Has w := by
  obtain ⟨δ, ⟨hσ, d, hd⟩, m⟩ := m; exact h.evalT hσ (hl.trans hd.length.symm) m

namespace Correct
variable {p : Pat} {σ : List Tm} {Γ Φ Φ₀ Δ : List Ty} {g g₁ g₂ : Guard} {R : GRes}

/-- Results {(Γ, true); …} whose success environment, if any, is Γ. -/
theorem same (hl : Γ.length = p.vars) {S : List (List Ty × Bool)} (hS : ∀ x ∈ S, x.1 = Γ)
    (h2 : W O p σ Γ → ∃ b, GEval σ g b)
    (h3 : W O p σ Γ → GEval σ g true → S ≠ [])
    (h4 : ∀ x ∈ S, x.2 = true → W O p σ Γ → GEval σ g true) :
    Correct O p σ Γ g (.ok Γ true S) where
  g1 q m _ := ⟨_, _, _, rfl, m⟩
  g2 _ _ e m := by cases e; exact h2 m
  g3 q m h := by
    obtain ⟨x, l, rfl⟩ := List.exists_cons_of_ne_nil (h3 m.up h)
    exact ⟨x, by simp [GRes.succ], by rw [hS x (by simp)]; exact m⟩
  g4 x hx e m := h4 x hx e (by rwa [hS x hx] at m)
  mono _ _ _ e := by cases e; exact ⟨hl, id⟩
  smono x hx := by rw [hS x hx]; exact ⟨hl, id⟩

/-- Same evaluation, same result. -/
theorem congr (h : Correct O p σ Γ g₁ R)
    (e1 : W O p σ Γ → ((∃ b, GEval σ g₁ b) ↔ ∃ b, GEval σ g b))
    (e2 : W O p σ Γ → (GEval σ g₁ true ↔ GEval σ g true)) : Correct O p σ Γ g R where
  g1 q m k := h.g1 q m ((e1 m.up).2 k)
  g2 Φ S e m := (e1 ((h.mono _ _ _ e).2 m)).1 (h.g2 Φ S e m)
  g3 q m k := h.g3 q m ((e2 m.up).2 k)
  g4 x hx e m := (e2 ((h.smono x hx).2 m)).1 (h.g4 x hx e m)
  mono := h.mono
  smono := h.smono

/-- A test that `g` needs in order not to fail is analyzed first. -/
theorem seq {b₀ b₁ b : Bool} {S : List (List Ty × Bool)} {Φ₁ : List Ty}
    (h1 : Correct O p σ Γ g₁ (.ok Φ₀ b₀ [(Φ, b)])) (h2 : Correct O p σ Φ g₂ (.ok Φ₁ b₁ S))
    (e1 : W O p σ Γ → ((∃ b, GEval σ g b) ↔ GEval σ g₁ true))
    (e2 : W O p σ Γ → (GEval σ g true ↔ GEval σ g₂ true)) :
    Correct O p σ Γ g (.ok Φ b S) := by
  have up := h1.smono (Φ, b) (by simp [GRes.succ])
  have g3 : ∀ q : Fam O p σ, In q Γ → GEval σ g₁ true → In q Φ := fun q m k => by
    obtain ⟨x, hx, m⟩ := h1.g3 q m k
    simp only [GRes.succ, List.mem_singleton] at hx; subst hx; exact m
  exact {
    g1 := fun q m k => ⟨_, _, _, rfl, g3 q m ((e1 m.up).1 k)⟩
    g2 := fun _ _ e m => by
      cases e; exact (e1 (up.2 m)).2 (h1.g4 _ (List.mem_singleton.2 rfl) rfl m)
    g3 := fun q m k => h2.g3 q (g3 q m ((e1 m.up).1 ⟨_, k⟩)) ((e2 m.up).1 k)
    g4 := fun x hx e m => (e2 (up.2 ((h2.smono x hx).2 m))).2 (h2.g4 x hx e m)
    mono := fun _ _ _ e => by cases e; exact up
    smono := fun x hx => ⟨(h2.smono x hx).1, fun m => up.2 ((h2.smono x hx).2 m)⟩ }

/-- Approximation: two tests analyzed in sequence, no exact success environment. -/
theorem approx2 {b₀ b₁ b c B : Bool} {Φ₁ : List Ty}
    (h1 : Correct O p σ Γ g₁ (.ok Φ₀ b₀ [(Φ, b)])) (h2 : Correct O p σ Φ g₂ (.ok Φ₁ b₁ [(Δ, c)]))
    (e1 : (∃ b, GEval σ g b) → GEval σ g₁ true ∧ GEval σ g₂ true)
    (e2 : B = true → b = true ∧ c = true ∧
      (GEval σ g₁ true → GEval σ g₂ true → ∃ b, GEval σ g b)) :
    Correct O p σ Γ g (.ok Δ B [(Δ, false)]) := by
  have up := h1.smono (Φ, b) (by simp [GRes.succ])
  have up' := h2.smono (Δ, c) (by simp [GRes.succ])
  have key : ∀ q : Fam O p σ, In q Γ → (∃ b, GEval σ g b) → In q Δ := fun q m k => by
    obtain ⟨x, hx, m⟩ := h1.g3 q m (e1 k).1
    simp only [GRes.succ, List.mem_singleton] at hx; subst hx
    obtain ⟨x, hx, m⟩ := h2.g3 q m (e1 k).2
    simp only [GRes.succ, List.mem_singleton] at hx; subst hx; exact m
  exact {
    g1 := fun q m k => ⟨_, _, _, rfl, key q m k⟩
    g2 := fun _ _ e m => by
      cases e
      obtain ⟨rfl, rfl, k⟩ := e2 rfl
      exact k (h1.g4 _ (List.mem_singleton.2 rfl) rfl (up'.2 m)) (h2.g4 _ (List.mem_singleton.2 rfl) rfl m)
    g3 := fun q m k => ⟨(Δ, false), by simp [GRes.succ], key q m ⟨_, k⟩⟩
    g4 := fun x hx e m => by
      simp only [GRes.succ, List.mem_singleton] at hx; subst hx; simp at e
    mono := fun _ _ _ e => by cases e; exact ⟨up'.1, fun m => up.2 (up'.2 m)⟩
    smono := fun x hx => by
      simp only [GRes.succ, List.mem_singleton] at hx; subst hx
      exact ⟨up'.1, fun m => up.2 (up'.2 m)⟩ }

/-- A guard that needs a test whose analysis fails can only fail. -/
theorem omega (h : W O p σ Γ → ¬ ∃ b, GEval σ g b) : Correct O p σ Γ g .omega where
  g1 q m k := (h m.up k).elim
  g2 _ _ e := by cases e
  g3 q m k := (h m.up ⟨_, k⟩).elim
  g4 x hx := by simp [GRes.succ] at hx
  mono _ _ _ e := by cases e
  smono x hx := by simp [GRes.succ] at hx

theorem not_true (h : Correct O p σ Γ g₁ R) (hR : R.Fails) (m : W O p σ Γ) :
    ¬ GEval σ g₁ true := fun k => by
  obtain ⟨F, m⟩ := m.fam
  obtain ⟨x, hx, _⟩ := h.g3 F m k
  cases R with
  | omega => simp [GRes.succ] at hx
  | ok Φ b S => simp only [GRes.Fails] at hR; subst hR; simp [GRes.succ] at hx
end Correct

theorem EnvEq.mem {Φ Γ : List Ty} {q : Bool} {δ : List (D O)} (h : EnvEq O Φ Γ)
    (m : EnvMem q Γ δ) : EnvMem q Φ δ := fun k x e => by
  have := m k x e
  cases ht : Φ[k]? with
  | none => simp
  | some t =>
    have hk : k < Γ.length := h.1 ▸ lt_of_get ht
    have hs := List.getElem?_eq_getElem hk
    rw [hs] at this
    exact (h.2 k t _ ht hs).2 q x this

theorem safe_iff {Γ : List Ty} {R : GRes} (h : R.safe O Γ = true) :
    ∃ Φ S, R = .ok Φ true S ∧ EnvEq O Φ Γ := by
  cases R with
  | omega => simp [GRes.safe] at h
  | ok Φ b S =>
    simp only [GRes.safe, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h; exact ⟨Φ, S, rfl, h⟩

theorem and_ev {σ : List Tm} {g h : Guard} : (∃ b, GEval σ (.and g h) b) ↔
    GEval σ g false ∨ (GEval σ g true ∧ ∃ b, GEval σ h b) := by
  constructor
  · rintro ⟨b, k⟩; cases k with
    | andT h1 h2 => exact .inr ⟨h1, _, h2⟩
    | andF h => exact .inl h
  · rintro (h | ⟨h1, _, h2⟩)
    · exact ⟨_, .andF h⟩
    · exact ⟨_, .andT h1 h2⟩
theorem and_true' {σ : List Tm} {g h : Guard} : GEval σ (.and g h) true ↔
    GEval σ g true ∧ GEval σ h true :=
  ⟨fun k => by cases k with | andT h1 h2 => exact ⟨h1, h2⟩, fun ⟨h1, h2⟩ => .andT h1 h2⟩
theorem or_ev {σ : List Tm} {g h : Guard} : (∃ b, GEval σ (.or g h) b) ↔
    GEval σ g true ∨ (GEval σ g false ∧ ∃ b, GEval σ h b) := by
  constructor
  · rintro ⟨b, k⟩; cases k with
    | orT h => exact .inl h
    | orF h1 h2 => exact .inr ⟨h1, _, h2⟩
  · rintro (h | ⟨h1, _, h2⟩)
    · exact ⟨_, .orT h⟩
    · exact ⟨_, .orF h1 h2⟩
theorem or_true' {σ : List Tm} {g h : Guard} : GEval σ (.or g h) true ↔
    GEval σ g true ∨ (GEval σ g false ∧ GEval σ h true) := by
  constructor
  · intro k; cases k with
    | orT h => exact .inl h
    | orF h1 h2 => exact .inr ⟨h1, h2⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact .orT h
    · exact .orF h1 h2
theorem ev_cases {σ : List Tm} {g : Guard} (h : ∃ b, GEval σ g b) :
    GEval σ g true ∨ GEval σ g false := by
  obtain ⟨b, h⟩ := h; cases b
  · exact .inr h
  · exact .inl h

/-- Lemma "Safe/Success environments". -/
theorem GA.correct {p : Pat} {v : Tm} {σ} (hv : IsVal v) (hm : p.Match v σ) {Γ g R}
    (h : GA O p Γ g R) : Γ.length = p.vars → Correct O p σ Γ g R := by
  have vals := hm.vals hv
  have aval : ∀ {a w}, AEval σ a w → IsVal w := fun h => (by
    induction h with
    | cst => exact .cst
    | var h => exact vals _ (List.mem_of_getElem? h)
    | tup _ ih => exact .tup ih
    | proj j _ _ _ ih => cases ih with | tup h => exact h j
    | size => exact .cst)
  induction h with
  | true_ h =>
    intro hl
    have k := fun m : W O p σ _ => h.evalTW hl m
    exact .same hl (by simp) (fun m => isOf_ev.2 ((k m).imp fun _ k => k.1)) (by simp)
      fun _ _ _ m => isOf_true.2 (k m)
  | @false_ Γ a s τ h he =>
    intro hl
    have k := fun m : W O p σ _ => h.evalW hl m
    refine .same hl (by simp) (fun m => ?_) (fun m t => ?_) (by simp)
    · obtain ⟨w, _, e, _⟩ := k m; exact isOf_ev.2 ⟨w, e⟩
    · obtain ⟨w, d, e, pw, mw⟩ := k m
      obtain ⟨w', e', t⟩ := isOf_true.1 t
      obtain rfl := e.det e'
      exact (mem_bot (he.1 true d (mem_and.2 ⟨mw, (PV.test τ true pw).1 t⟩))).elim
  | @var Γ x t τ hx _ _ =>
    intro hl
    have hxl := lt_of_get hx
    have hx' : x < σ.length := by rw [hm.length, ← hl]; exact hxl
    have tst : ∀ q (δ : List (D O)), Adm p σ δ →
        (GEval σ (.isOf (.var x) τ) true ↔ ∀ y, δ[x]? = some y → mem q τ.ty y) := by
      intro q δ ⟨hσ, _⟩
      have hx'' : x < δ.length := hσ.1 ▸ hx'
      have pv := hσ.2 x _ _ (List.getElem?_eq_getElem hx') (List.getElem?_eq_getElem hx'')
      rw [isOf_true]
      constructor
      · rintro ⟨w, ew, t⟩ y e
        cases ew with
        | var ew =>
          rw [List.getElem?_eq_getElem hx'] at ew; cases ew
          rw [List.getElem?_eq_getElem hx''] at e; cases e
          exact (PV.test τ q pv).1 t
      · intro k
        exact ⟨_, .var (List.getElem?_eq_getElem hx'),
          (PV.test τ q pv).2 (k _ (List.getElem?_eq_getElem hx''))⟩
    exact {
      g1 := fun q m _ => ⟨_, _, _, rfl, m⟩
      g2 := fun _ _ _ _ => isOf_ev.2 ⟨_, .var (List.getElem?_eq_getElem hx')⟩
      g3 := fun F m t => ⟨_, by simp [GRes.succ]; rfl, fun q δ k => by
        have a := F.adm q δ k
        obtain ⟨d, hd⟩ := a.2
        exact (envMem_updEnv hd hxl).2 ⟨m q δ k, (tst q δ a).1 t⟩⟩
      g4 := fun y hy _ m => by
        simp only [GRes.succ, List.mem_singleton] at hy; subst hy
        obtain ⟨δ, a, m⟩ := m
        obtain ⟨d, hd⟩ := a.2
        exact (tst true δ a).2 ((envMem_updEnv hd hxl).1 m).2
      mono := fun _ _ _ e => by cases e; exact ⟨hl, id⟩
      smono := fun y hy => by
        simp only [GRes.succ, List.mem_singleton] at hy; subst hy
        exact ⟨tyEnv_length, fun m => m.mono fun δ ⟨_, _, hd⟩ m =>
          ((envMem_updEnv hd hxl).1 m).1⟩ }
  | size i _ _ ih1 ih2 =>
    intro hl
    have h1 := ih1 hl
    refine h1.seq (ih2 (h1.smono _ (List.mem_singleton.2 rfl)).1) (fun _ => ?_) (fun _ => ?_)
    · rw [isOf_ev, isOf_true]; constructor
      · rintro ⟨_, h⟩; cases h with | size h => exact ⟨_, h, has_tupTop.2 ⟨_, _, rfl⟩⟩
      · rintro ⟨_, h, t⟩; obtain ⟨n, vs, rfl⟩ := has_tupTop.1 t; exact ⟨_, .size h⟩
    · rw [isOf_true, isOf_true]; constructor
      · rintro ⟨_, h, t⟩; cases h with
        | size h =>
          simp only [Test.Has, Tm.cst.injEq, Cst.int.injEq] at t
          exact ⟨_, h, has_tupN.2 (by omega)⟩
      · rintro ⟨w, h, t⟩
        obtain ⟨vs, rfl, _⟩ := id t
        exact ⟨_, .size h, by simp [Test.Has]⟩
  | @proj Γ a' a Φ₀ b₀ Φ b τ Φ₁ b₁ S i ha _ _ ih1 ih2 =>
    intro hl
    have h1 := ih1 hl
    have hi : W O p σ Γ → AEval σ a' (.cst (.int i)) := fun m => by
      obtain ⟨w, d, e, pw, m⟩ := ha.evalW hl m
      simp only [mem] at m; subst m; cases pw; exact e
    have pj : W O p σ Γ → ∀ {w}, AEval σ (.proj a' a) w ↔
        ∃ (n : Nat) (vs : Fin n → Tm) (l : i < n), AEval σ a (.tup vs) ∧ w = vs ⟨i, l⟩ := by
      intro m w; constructor
      · intro h; cases h with
        | @proj _ _ n vs j h h' =>
          have := (hi m).det h
          simp only [Tm.cst.injEq, Cst.int.injEq] at this
          obtain rfl : i = j.val := by omega
          exact ⟨n, vs, j.isLt, h', rfl⟩
      · rintro ⟨n, vs, l, h, rfl⟩; exact .proj ⟨i, l⟩ (hi m) h
    refine h1.seq (ih2 (h1.smono _ (List.mem_singleton.2 rfl)).1) (fun m => ?_) (fun m => ?_)
    · rw [isOf_ev, isOf_true]; constructor
      · rintro ⟨_, h⟩; obtain ⟨n, vs, l, h', _⟩ := (pj m).1 h
        exact ⟨_, h', has_tupGt.2 ⟨n, vs, rfl, l⟩⟩
      · rintro ⟨_, h, t⟩; obtain ⟨n, vs, rfl, l⟩ := has_tupGt.1 t
        exact ⟨_, (pj m).2 ⟨n, vs, l, h, rfl⟩⟩
    · rw [isOf_true, isOf_true]; constructor
      · rintro ⟨_, h, t⟩; obtain ⟨n, vs, l, h', rfl⟩ := (pj m).1 h
        exact ⟨_, h', (has_tupAt l).2 t⟩
      · rintro ⟨w, h, t⟩
        obtain ⟨n, vs, l, rfl, _⟩ := id t
        exact ⟨_, (pj m).2 ⟨n, vs, l, h, rfl⟩, (has_tupAt l).1 t⟩
  | eq1 hc ha _ ih =>
    intro hl
    have k := fun m : W O p σ _ => ha.evalTW hl m
    refine (ih hl).congr (fun m => ?_) (fun m => ?_) <;> obtain ⟨u, eu, tu⟩ := k m
    · rw [isOf_ev, cmp_ev]; exact ⟨fun h => ⟨⟨u, eu⟩, h⟩, fun h => h.2⟩
    · rw [isOf_true, cmp_true]; constructor
      · rintro ⟨w, ew, t⟩; exact ⟨u, w, eu, ew, (hc.veq tu (aval ew)).2 t⟩
      · rintro ⟨u', w, eu', ew, t⟩; cases eu.det eu'; exact ⟨w, ew, (hc.veq tu (aval ew)).1 t⟩
  | eq2 hc ha _ ih =>
    intro hl
    have k := fun m : W O p σ _ => ha.evalTW hl m
    refine (ih hl).congr (fun m => ?_) (fun m => ?_) <;> obtain ⟨u, eu, tu⟩ := k m
    · rw [isOf_ev, cmp_ev]; exact ⟨fun h => ⟨h, u, eu⟩, fun h => h.1⟩
    · rw [isOf_true, cmp_true]; constructor
      · rintro ⟨w, ew, t⟩; exact ⟨w, u, ew, eu, VEq.symm.1 ((hc.veq tu (aval ew)).2 t)⟩
      · rintro ⟨w, u', ew, eu', t⟩; cases eu.det eu'
        exact ⟨w, ew, (hc.veq tu (aval ew)).1 (VEq.symm.1 t)⟩
  | neq1 hc ha _ ih =>
    intro hl
    have k := fun m : W O p σ _ => ha.evalTW hl m
    refine (ih hl).congr (fun m => ?_) (fun m => ?_) <;> obtain ⟨u, eu, tu⟩ := k m
    · rw [isOf_ev, cmp_ev]; exact ⟨fun h => ⟨⟨u, eu⟩, h⟩, fun h => h.2⟩
    · rw [isOf_true, cmp_true]; constructor
      · rintro ⟨w, ew, t⟩; exact ⟨u, w, eu, ew, fun e => t ((hc.veq tu (aval ew)).1 e)⟩
      · rintro ⟨u', w, eu', ew, t⟩; cases eu.det eu'
        exact ⟨w, ew, fun e => t ((hc.veq tu (aval ew)).2 e)⟩
  | neq2 hc ha _ ih =>
    intro hl
    have k := fun m : W O p σ _ => ha.evalTW hl m
    refine (ih hl).congr (fun m => ?_) (fun m => ?_) <;> obtain ⟨u, eu, tu⟩ := k m
    · rw [isOf_ev, cmp_ev]; exact ⟨fun h => ⟨h, u, eu⟩, fun h => h.1⟩
    · rw [isOf_true, cmp_true]; constructor
      · rintro ⟨w, ew, t⟩
        exact ⟨w, u, ew, eu, fun e => t ((hc.veq tu (aval ew)).1 (VEq.symm.1 e))⟩
      · rintro ⟨w, u', ew, eu', t⟩; cases eu.det eu'
        exact ⟨w, ew, fun e => t (VEq.symm.1 ((hc.veq tu (aval ew)).2 e))⟩
  | lt h0 h1 _ _ hlt =>
    intro hl
    have k0 := fun m : W O p σ _ => h0.evalW hl m
    have k1 := fun m : W O p σ _ => h1.evalW hl m
    have t : W O p σ _ → GEval σ (.cmp .lt _ _) true := fun m => by
      obtain ⟨u, d, eu, pu, mu⟩ := k0 m
      obtain ⟨w, d', ew, pw, mw⟩ := k1 m
      exact cmp_true.2 ⟨u, w, eu, ew, (hlt.sound pu pw mu mw).1⟩
    exact .same hl (by simp) (fun m => ⟨_, t m⟩) (by simp) fun _ _ _ m => t m
  | ltMaybe h0 h1 _ _ _ _ =>
    intro hl
    have k0 := fun m : W O p σ _ => h0.evalW hl m
    have k1 := fun m : W O p σ _ => h1.evalW hl m
    exact .same hl (by simp) (fun m => cmp_ev.2 ⟨(k0 m).imp fun _ ⟨_, h⟩ => h.1,
      (k1 m).imp fun _ ⟨_, h⟩ => h.1⟩) (by simp) (by simp)
  | ltFalse h0 h1 _ _ hlt =>
    intro hl
    have k0 := fun m : W O p σ _ => h0.evalW hl m
    have k1 := fun m : W O p σ _ => h1.evalW hl m
    refine .same hl (by simp) (fun m => cmp_ev.2 ⟨(k0 m).imp fun _ ⟨_, h⟩ => h.1,
      (k1 m).imp fun _ ⟨_, h⟩ => h.1⟩) (fun m t => ?_) (by simp)
    obtain ⟨u, d, eu, pu, mu⟩ := k0 m
    obtain ⟨w, d', ew, pw, mw⟩ := k1 m
    obtain ⟨u', w', eu', ew', t⟩ := cmp_true.1 t
    cases eu.det eu'; cases ew.det ew'
    exact ((hlt.sound pw pu mw mu).2 t).elim
  | @and Γ g₁ Φ b g₂ S R _ _ _ ih1 ih2 =>
    intro hl
    have h1 := ih1 hl
    have h2 := fun i => ih2 i (h1.smono _ (List.get_mem S i)).1
    exact {
      g1 := fun q m k => by
        obtain ⟨_, _, _, e, m⟩ := h1.g1 q m ((and_ev.1 k).elim (fun h => ⟨_, h⟩) fun h => ⟨_, h.1⟩)
        cases e; exact ⟨_, _, _, rfl, m⟩
      g2 := fun Φ' S' e m => by
        simp only [GRes.ok.injEq, Bool.and_eq_true, List.all_eq_true] at e
        obtain ⟨rfl, ⟨rfl, hs⟩, _⟩ := e
        refine and_ev.2 ((ev_cases (h1.g2 _ _ rfl m)).symm.imp id fun t => ⟨t, ?_⟩)
        obtain ⟨F, m⟩ := ((h1.mono _ _ _ rfl).2 m).fam
        obtain ⟨x, hx, mx⟩ := h1.g3 F m t
        have mx := mx.up
        obtain ⟨i, rfl⟩ := List.get_of_mem hx
        obtain ⟨Φ', S', e, eq⟩ := safe_iff (hs i (List.mem_finRange i))
        exact (h2 i).g2 _ _ e (mx.mono fun _ _ => eq.mem)
      g3 := fun q m t => by
        obtain ⟨t1, t2⟩ := and_true'.1 t
        obtain ⟨x, hx, mx⟩ := h1.g3 q m t1
        obtain ⟨i, rfl⟩ := List.get_of_mem hx
        obtain ⟨y, hy, my⟩ := (h2 i).g3 q mx t2
        exact ⟨_, List.mem_flatMap.2 ⟨i, List.mem_finRange i, List.mem_map.2 ⟨y, hy, rfl⟩⟩, my⟩
      g4 := fun x hx e m => by
        obtain ⟨i, _, hx⟩ := List.mem_flatMap.1 hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        simp only [Bool.and_eq_true] at e
        exact and_true'.2 ⟨h1.g4 _ (List.get_mem S i) e.1 (((h2 i).smono y hy).2 m),
          (h2 i).g4 y hy e.2 m⟩
      mono := fun _ _ _ e => by cases e; exact h1.mono _ _ _ rfl
      smono := fun x hx => by
        obtain ⟨i, _, hx⟩ := List.mem_flatMap.1 hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        have := (h2 i).smono y hy
        exact ⟨this.1, fun m => (h1.smono _ (List.get_mem S i)).2 (this.2 m)⟩ }
  | @or Γ g₁ Φ b Γ' g₂ R S _ _ hΓ' _ ih1 ih2 =>
    intro hl
    have h1 := ih1 hl
    have h2 := ih2 (by rw [hΓ']; exact tyEnv_length)
    have down : W O p σ Γ' → W O p σ Φ := fun m => m.mono fun δ ⟨_, _, hd⟩ => by
      rw [hΓ']; exact tyEnv_le hd.length fun d m => (mem_diff.1 m).1
    have claim : GEval σ g₁ false → ∀ q (δ : List (D O)), Adm p σ δ → EnvMem q Φ δ →
        EnvMem q Γ' δ := fun f q δ a m => by
      obtain ⟨d, hd⟩ := a.2
      rw [hΓ']
      refine envMem_tyEnv (d := d) (mem_diff.2 ⟨mem_acc.2 ⟨δ, hd, m⟩, ?_⟩) hd
      simp only [mem_bigOr, List.mem_map, List.mem_filter]
      rintro ⟨_, ⟨x, ⟨hx, e⟩, rfl⟩, k⟩
      rw [Ty.up, mem_mat] at k
      obtain ⟨δ', hd', k⟩ := mem_acc.1 k
      cases hd.det hd'
      have := (h1.g4 x hx e ⟨δ, a, k⟩).det f
      simp at this
    have hsucc : ∀ {x}, x ∈ (GRes.ok Φ (b && R.safe O Γ')
        (S ++ R.succ.map fun x => (x.1, x.2 && b))).succ ↔
        x ∈ S ∨ ∃ y ∈ R.succ, (y.1, y.2 && b) = x := by
      intro x; simp only [GRes.succ, List.mem_append, List.mem_map]
    have g1 : ∀ q : Fam O p σ, In q Γ → (∃ b, GEval σ g₁ b) → In q Φ := fun q m k => by
      obtain ⟨_, _, _, e, m⟩ := h1.g1 q m k; cases e; exact m
    exact {
      g1 := fun q m k => ⟨_, _, _, rfl,
        g1 q m ((or_ev.1 k).elim (fun h => ⟨_, h⟩) fun h => ⟨_, h.1⟩)⟩
      g2 := fun Φ' S' e m => by
        simp only [GRes.ok.injEq, Bool.and_eq_true] at e
        obtain ⟨rfl, ⟨rfl, hs⟩, _⟩ := e
        refine or_ev.2 ((ev_cases (h1.g2 _ _ rfl m)).imp id fun f => ⟨f, ?_⟩)
        obtain ⟨Φ', S', e, eq⟩ := safe_iff hs
        exact h2.g2 _ _ e ((m.mono fun δ a => claim f true δ a).mono fun _ _ => eq.mem)
      g3 := fun q m t => by
        rcases or_true'.1 t with t | ⟨f, t⟩
        · obtain ⟨x, hx, mx⟩ := h1.g3 q m t; exact ⟨x, hsucc.2 (.inl hx), mx⟩
        · obtain ⟨y, hy, my⟩ := h2.g3 q (fun q' δ k => claim f q' δ (q.adm _ _ k) (g1 q m ⟨_, f⟩ q' δ k)) t
          exact ⟨_, hsucc.2 (.inr ⟨y, hy, rfl⟩), my⟩
      g4 := fun x hx e m => by
        rcases hsucc.1 hx with hx | ⟨y, hy, rfl⟩
        · exact .orT (h1.g4 x hx e m)
        · simp only [Bool.and_eq_true] at e
          obtain ⟨e, rfl⟩ := e
          exact or_true'.2 ((ev_cases (h1.g2 _ _ rfl (down ((h2.smono y hy).2 m)))).imp id
            fun f => ⟨f, h2.g4 y hy e m⟩)
      mono := fun _ _ _ e => by cases e; exact h1.mono _ _ _ rfl
      smono := fun x hx => by
        rcases hsucc.1 hx with hx | ⟨y, hy, rfl⟩
        · exact h1.smono x hx
        · exact ⟨(h2.smono y hy).1, fun m =>
            (h1.mono _ _ _ rfl).2 (down ((h2.smono y hy).2 m))⟩ }
  | projA _ _ ih1 ih2 =>
    intro hl
    have h1 := ih1 hl
    refine h1.approx2 (ih2 (h1.smono _ (List.mem_singleton.2 rfl)).1) ?_ (by simp)
    rintro k
    obtain ⟨_, h⟩ := isOf_ev.1 k
    cases h with
    | proj j h h' => exact ⟨isOf_true.2 ⟨_, h, _, rfl⟩, isOf_true.2 ⟨_, h', has_tupTop.2 ⟨_, _, rfl⟩⟩⟩
  | eqA _ _ _ ih1 ih2 | ltA _ _ ih1 ih2 =>
    intro hl
    have h1 := ih1 hl
    refine h1.approx2 (ih2 (h1.smono _ (List.mem_singleton.2 rfl)).1) (fun k => ?_) fun e => ?_
    · obtain ⟨⟨_, h⟩, _, h'⟩ := cmp_ev.1 k
      exact ⟨isOf_true.2 ⟨_, h, has_topT⟩, isOf_true.2 ⟨_, h', has_topT⟩⟩
    · simp only [Bool.and_eq_true] at e
      refine ⟨e.1, e.2, fun h h' => cmp_ev.2 ⟨?_, ?_⟩⟩
      · exact (isOf_true.1 h).imp fun _ h => h.1
      · exact (isOf_true.1 h').imp fun _ h => h.1
  | @sizeA Γ a Φ₀ b₀ Δ c τ _ _ ih =>
    intro hl
    have h1 := ih hl
    have e : (∃ b, GEval σ (.isOf (.size a) τ) b) ↔ GEval σ (.isOf a .tupTop) true := by
      rw [isOf_ev, isOf_true]; constructor
      · rintro ⟨_, h⟩; cases h with | size h => exact ⟨_, h, has_tupTop.2 ⟨_, _, rfl⟩⟩
      · rintro ⟨_, h, t⟩; obtain ⟨n, vs, rfl⟩ := has_tupTop.1 t; exact ⟨_, .size h⟩
    have key : ∀ q : Fam O p σ, In q Γ → (∃ b, GEval σ (.isOf (.size a) τ) b) → In q Δ :=
      fun q m k => by
        obtain ⟨x, hx, m⟩ := h1.g3 q m (e.1 k)
        simp only [GRes.succ, List.mem_singleton] at hx; subst hx; exact m
    have up := h1.smono (Δ, c) (by simp [GRes.succ])
    exact {
      g1 := fun q m k => ⟨_, _, _, rfl, key q m k⟩
      g2 := fun _ _ e' m => by cases e'; exact e.2 (h1.g4 _ (List.mem_singleton.2 rfl) rfl m)
      g3 := fun q m k => ⟨(Δ, false), by simp [GRes.succ], key q m ⟨_, k⟩⟩
      g4 := fun x hx e m => by
        simp only [GRes.succ, List.mem_singleton] at hx; subst hx; simp at e
      mono := fun _ _ _ e => by cases e; exact up
      smono := fun x hx => by
        simp only [GRes.succ, List.mem_singleton] at hx; subst hx; exact up }
  | @approx Γ g =>
    intro hl
    exact {
      g1 := fun q m k => ⟨_, _, _, rfl, m⟩
      g2 := fun _ _ e m => by cases e
      g3 := fun q m k => ⟨(Γ, false), by simp [GRes.succ], m⟩
      g4 := fun x hx e m => by
        simp only [GRes.succ, List.mem_singleton] at hx; subst hx; simp at e
      mono := fun _ _ _ e => by cases e; exact ⟨hl, id⟩
      smono := fun x hx => by
        simp only [GRes.succ, List.mem_singleton] at hx; subst hx; exact ⟨hl, id⟩ }
  | sizeOm _ hF ih =>
    intro hl
    refine .omega fun m k => (ih hl).not_true hF m ?_
    obtain ⟨_, h⟩ := isOf_ev.1 k
    cases h with | size h => exact isOf_true.2 ⟨_, h, has_tupTop.2 ⟨_, _, rfl⟩⟩
  | eqOmL _ _ hF ih | ltOmL _ hF ih =>
    intro hl
    refine .omega fun m k => (ih hl).not_true hF m ?_
    obtain ⟨⟨_, h⟩, _⟩ := cmp_ev.1 k
    exact isOf_true.2 ⟨_, h, has_topT⟩
  | eqOmR _ _ hF ih | ltOmR _ hF ih =>
    intro hl
    refine .omega fun m k => (ih hl).not_true hF m ?_
    obtain ⟨_, _, h⟩ := cmp_ev.1 k
    exact isOf_true.2 ⟨_, h, has_topT⟩
  | projOmT _ hF ih =>
    intro hl
    refine .omega fun m k => (ih hl).not_true hF m ?_
    obtain ⟨_, h⟩ := isOf_ev.1 k
    cases h with | proj j h h' => exact isOf_true.2 ⟨_, h', has_tupTop.2 ⟨_, _, rfl⟩⟩
  | projOmI _ hF ih =>
    intro hl
    refine .omega fun m k => (ih hl).not_true hF m ?_
    obtain ⟨_, h⟩ := isOf_ev.1 k
    cases h with | proj j h h' => exact isOf_true.2 ⟨_, h, _, rfl⟩
  | boundOm i ha _ hF ih =>
    intro hl
    refine .omega fun m k => (ih hl).not_true hF m ?_
    obtain ⟨w, d, e, pw, mw⟩ := ha.evalW hl m
    simp only [mem] at mw; subst mw; cases pw
    obtain ⟨_, h⟩ := isOf_ev.1 k
    cases h with
    | @proj _ _ n vs j h h' =>
      have := e.det h
      simp only [Tm.cst.injEq, Cst.int.injEq] at this
      exact isOf_true.2 ⟨_, h', has_tupGt.2 ⟨n, vs, rfl, by omega⟩⟩
  | @orF Γ g₁ Φ b g₂ R _ _ ih1 ih2 =>
    intro hl
    have h1 := ih1 hl
    have up := h1.mono _ _ _ rfl
    have h2 := ih2 up.1
    have nt : W O p σ Γ → ¬ GEval σ g₁ true := h1.not_true rfl
    have g1 : ∀ q : Fam O p σ, In q Γ → (∃ b, GEval σ g₁ b) → In q Φ := fun q m k => by
      obtain ⟨_, _, _, e, m⟩ := h1.g1 q m k; cases e; exact m
    have hsucc : ∀ {x}, x ∈ (R.flag b).succ ↔ ∃ y ∈ R.succ, (y.1, b && y.2) = x := by
      intro x; cases R <;> simp [GRes.flag, GRes.succ]
    have hok : ∀ {Φ' b' S'}, R.flag b = .ok Φ' b' S' → ∃ c T, R = .ok Φ' c T ∧ b' = (b && c) := by
      intro Φ' b' S' e; cases R with
      | omega => cases e
      | ok => cases e; exact ⟨_, _, rfl, rfl⟩
    exact {
      g1 := fun q m k => by
        obtain ⟨f, k⟩ := (or_ev.1 k).resolve_left (nt m.up)
        obtain ⟨Φ', b', S', rfl, m⟩ := h2.g1 q (g1 q m ⟨_, f⟩) k
        exact ⟨_, _, _, rfl, m⟩
      g2 := fun Φ' S' e m => by
        obtain ⟨c, T, rfl, e'⟩ := hok e
        obtain ⟨rfl, rfl⟩ := Bool.and_eq_true_iff.1 e'.symm
        have m' := (h2.mono _ _ _ rfl).2 m
        have f := (ev_cases (h1.g2 _ _ rfl m')).resolve_left (nt (up.2 m'))
        exact or_ev.2 (.inr ⟨f, h2.g2 _ _ rfl m⟩)
      g3 := fun q m t => by
        obtain ⟨f, t⟩ := (or_true'.1 t).resolve_left (nt m.up)
        obtain ⟨y, hy, my⟩ := h2.g3 q (g1 q m ⟨_, f⟩) t
        exact ⟨_, hsucc.2 ⟨y, hy, rfl⟩, my⟩
      g4 := fun x hx e m => by
        obtain ⟨y, hy, rfl⟩ := hsucc.1 hx
        obtain ⟨rfl, e⟩ := Bool.and_eq_true_iff.1 e
        have m' := (h2.smono y hy).2 m
        have f := (ev_cases (h1.g2 _ _ rfl m')).resolve_left (nt (up.2 m'))
        exact .orF f (h2.g4 y hy e m)
      mono := fun Φ' _ _ e => by
        obtain ⟨c, T, rfl, _⟩ := hok e
        have := h2.mono _ _ _ rfl
        exact ⟨this.1, fun m => up.2 (this.2 m)⟩
      smono := fun x hx => by
        obtain ⟨y, hy, rfl⟩ := hsucc.1 hx
        have := h2.smono y hy
        exact ⟨this.1, fun m => up.2 (this.2 m)⟩ }
  | orOm _ ih =>
    intro hl
    refine .omega fun m k => ?_
    obtain ⟨F, m⟩ := m.fam
    obtain ⟨_, _, _, e, _⟩ :=
      (ih hl).g1 F m ((or_ev.1 k).elim (fun h => ⟨_, h⟩) fun h => ⟨_, h.1⟩)
    cases e
  | @andF Γ g₁ F g₂ _ hF ih =>
    intro hl
    have h1 := ih hl
    have nt := h1.not_true hF
    have ns : ∀ x, x ∉ F.succ := by
      intro x hx; cases F with
      | omega => simp [GRes.succ] at hx
      | ok => simp only [GRes.Fails] at hF; subst hF; simp [GRes.succ] at hx
    exact {
      g1 := fun q m k => h1.g1 q m ((and_ev.1 k).elim (fun h => ⟨_, h⟩) fun h => ⟨_, h.1⟩)
      g2 := fun _ _ e m => and_ev.2 (.inl ((ev_cases (h1.g2 _ _ e m)).resolve_left
        (nt ((h1.mono _ _ _ e).2 m))))
      g3 := fun q m t => (nt m.up (and_true'.1 t).1).elim
      g4 := fun x hx => (ns x hx).elim
      mono := h1.mono
      smono := fun x hx => (ns x hx).elim }

/-! ### Pairs and sequences -/

/-- A non-empty family of points of a value (with their materializations). -/
structure Pts (O : Type) (v : Tm) where
  P : Bool → D O → Prop
  ne : ∃ q d, P q d
  pv : ∀ q d, P q d → PV v d

/-- All the points are in t: this is v ⊩ t. -/
def Pts.In {v : Tm} (F : Pts O v) (t : Ty) : Prop := ∀ q d, F.P q d → mem q t d

section
variable {v : Tm} (hv : IsVal v)
include hv

/-- Lemma "Surely accepted types are sufficient". -/
theorem Accepted.sufficient {t p g A} {d : D O} (pv : PV v d) (h : Accepted O t p g A) {x}
    (hx : x ∈ A) (e : x.2 = true) (m : mem true x.1 d) : ∃ σ, Accepts v p g σ := by
  cases h with
  | fail => simp only [List.mem_singleton] at hx; subst hx; exact (mem_bot m).elim
  | accept _ h =>
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨δ, hd, me⟩ := mem_acc.1 (mem_and.1 m).2
    obtain ⟨σ, hm⟩ := hd.value pv
    obtain ⟨δ', hd', hσ⟩ := hm.point pv
    cases hd.det hd'
    exact ⟨σ, hm, (h.correct hv hm tyEnv_length).g4 y hy e ⟨δ, ⟨hσ, d, hd⟩, me⟩⟩

/-- Lemma "Possibly accepted types are necessary", for one pair. -/
theorem Accepted.necessary {t p g A} {F : Pts O v} {σ} (h : Accepted O t p g A) (m : F.In t)
    (a : Accepts v p g σ) : ∃ x ∈ A, F.In x.1 := by
  let G : Fam O p σ := {
    P := fun q δ => ∃ d, F.P q d ∧ p.DMatch d δ
    ne := by
      obtain ⟨q, d, k⟩ := F.ne
      obtain ⟨δ, hd, _⟩ := a.1.point (F.pv q d k)
      exact ⟨q, δ, d, k, hd⟩
    adm := fun q δ ⟨d, k, hd⟩ => by
      obtain ⟨δ', hd', hσ⟩ := a.1.point (F.pv q d k)
      cases hd.det hd'; exact ⟨hσ, d, hd⟩ }
  have me : CoreElixir.In G (tyEnv O t p) := fun q δ ⟨d, k, hd⟩ => envMem_tyEnv (m q d k) hd
  cases h with
  | accept _ h =>
    obtain ⟨x, hx, mx⟩ := (h.correct hv a.1 tyEnv_length).g3 G me a.2
    refine ⟨_, List.mem_map_of_mem hx, fun q d k => ?_⟩
    obtain ⟨δ, hd, _⟩ := a.1.point (F.pv q d k)
    refine mem_and.2 ⟨?_, mem_acc.2 ⟨δ, hd, mx q δ ⟨d, k, hd⟩⟩⟩
    rw [Ty.up, mem_mat]
    have := m q d k
    cases q
    · exact mem_le _ _ this
    · exact this
  | fail h hF => exact ((h.correct hv a.1 tyEnv_length).not_true hF me.up a.2).elim

/-- Lemma "Exclusion". -/
theorem SeqAcc.exclusion {n : Nat} {t p g} {A : Fin n → List (Ty × Bool)} (h : SeqAcc O t p g A)
    {q : Bool} {d : D O} (pv : PV v d) (m : mem q t d) :
    ∀ k, (∀ i : Fin n, i.val < k → ∀ σ, ¬ Accepts v (p i) (g i) σ) → mem q (resid t A k) d
  | 0, _ => m
  | k + 1, hk => by
    have ih := SeqAcc.exclusion h pv m k fun i hi => hk i (Nat.lt_succ_of_lt hi)
    simp only [resid]; split
    · next l =>
      refine mem_diff.2 ⟨ih, fun hs => ?_⟩
      simp only [sureTy, mem_bigOr, List.mem_map, List.mem_filter] at hs
      obtain ⟨_, ⟨x, ⟨hx, e⟩, rfl⟩, mx⟩ := hs
      have mx : mem true x.1 d := by
        cases q
        · exact mx
        · exact mem_le _ _ mx
      obtain ⟨σ, a⟩ := (h ⟨k, l⟩).sufficient hv pv hx e mx
      exact hk ⟨k, l⟩ (Nat.lt_succ_self k) σ a
    · exact ih

/-- Lemma "Possibly accepted types are necessary", for the first pair that accepts v. -/
theorem SeqAcc.necessary {n : Nat} {t p g} {A : Fin n → List (Ty × Bool)} (h : SeqAcc O t p g A)
    {F : Pts O v} (m : F.In t) {i : Fin n} {σ} (a : Accepts v (p i) (g i) σ)
    (hi : ∀ j, j < i → ∀ σ, ¬ Accepts v (p j) (g j) σ) : ∃ x ∈ A i, F.In x.1 :=
  (h i).necessary hv (fun q d k => h.exclusion hv (F.pv q d k) (m q d k) i.val hi) a

/-- Lemma "Exhaustiveness". -/
theorem SeqAcc.exhaustive {n : Nat} {t p g} {A : Fin n → List (Ty × Bool)} (h : SeqAcc O t p g A)
    {d : D O} (pv : PV v d) (m : mem true (unionAll fun i => sureTy (A i)) d) :
    ∃ i σ, Accepts v (p i) (g i) σ := by
  simp only [unionAll, mem_bigOr, List.mem_map] at m
  obtain ⟨_, ⟨i, _, rfl⟩, m⟩ := m
  simp only [sureTy, mem_bigOr, List.mem_map, List.mem_filter] at m
  obtain ⟨_, ⟨x, ⟨hx, e⟩, rfl⟩, m⟩ := m
  exact ⟨i, (h i).sufficient hv pv hx e m⟩
end

/-- Lemma "Analysis and environments" (2): an analysis always exists. -/
theorem SeqAcc.exist (O : Type) {n : Nat} (t : Ty) (p : Fin n → Pat) (g : Fin n → Guard) :
    ∃ A, SeqAcc O t p g A := by
  let step (u : Ty) (i : Fin n) : List (Ty × Bool) := [(.and u.up (acc (p i) (tyEnv O u (p i))), false)]
  let r : Nat → Ty := fun k => Nat.rec t (fun k u => if h : k < n then .diff u (sureTy (step u ⟨k, h⟩)) else u) k
  have hr : ∀ k, resid t (fun i => step (r i.val) i) k = r k := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => simp only [resid, ih]; rfl
  exact ⟨fun i => step (r i.val) i, fun i => by rw [hr]; exact .accept (S := [_]) (by simp) .approx⟩

end CoreElixir
