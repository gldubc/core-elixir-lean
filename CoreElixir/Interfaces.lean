import CoreElixir.Determinism
/-!
# Interfaces play no role at run time

Used in Section 5 (Remark "Inference"): expressions that differ only in their interfaces have the
same outcome, up to interfaces. An abstraction without annotation has the interface ε, `[]`.
-/
namespace CoreElixir

theorem strip_strip : ∀ e : Tm, strip (strip e) = strip e
  | .var _ | .cst _ => rfl
  | .lam _ e => by simp only [strip, strip_strip e]
  | .app f as => by simp only [strip, strip_strip f, fun i => strip_strip (as i)]
  | .proj a b | .add a b => by simp only [strip, strip_strip a, strip_strip b]
  | .tup es => by simp only [strip, fun i => strip_strip (es i)]
  | .case e _ es | .gcase e _ _ es => by
    simp only [strip, strip_strip e, fun i => strip_strip (es i)]
  | .size e => by simp only [strip, strip_strip e]

theorem closedAt_strip : ∀ {e : Tm} {k : Nat}, ClosedAt k (strip e) ↔ ClosedAt k e
  | .var _, _ | .cst _, _ => Iff.rfl
  | .lam _ e, _ => closedAt_strip (e := e)
  | .app _ as, _ => and_congr closedAt_strip (forall_congr' fun i => closedAt_strip (e := as i))
  | .proj _ _, _ | .add _ _, _ => and_congr closedAt_strip closedAt_strip
  | .tup es, _ => forall_congr' fun i => closedAt_strip (e := es i)
  | .case _ _ es, _ => and_congr closedAt_strip (forall_congr' fun i => closedAt_strip (e := es i))
  | .size e, _ => closedAt_strip (e := e)
  | .gcase _ _ _ es, _ => and_congr closedAt_strip
      (forall_congr' fun i => and_congr Iff.rfl (closedAt_strip (e := es i)))

theorem strip_subst {v : Tm} : ∀ (e : Tm) (k : Nat),
    strip (subst k v e) = subst k (strip v) (strip e)
  | .var i, k => by
    simp only [subst, strip]
    split
    · rfl
    · split <;> rfl
  | .cst _, _ => rfl
  | .lam _ e, k => by simp only [subst, strip, strip_subst e]
  | .app f as, k => by
    simp only [subst, strip, strip_subst f, fun i => strip_subst (v := v) (as i) k]
  | .proj a b, k | .add a b, k => by simp only [subst, strip, strip_subst a, strip_subst b]
  | .tup es, k => by simp only [subst, strip, fun i => strip_subst (v := v) (es i) k]
  | .case e _ es, k => by
    simp only [subst, strip, strip_subst e, fun i => strip_subst (v := v) (es i) k]
  | .size e, k => by simp only [subst, strip, strip_subst e]
  | .gcase e p _ es, k => by
    simp only [subst, strip, strip_subst e, fun i => strip_subst (v := v) (es i) ((p i).vars + k)]

theorem strip_substs : ∀ (σ : List Tm) (e : Tm) (k : Nat),
    strip (substs k σ e) = substs k (σ.map strip) (strip e)
  | [], _, _ => rfl
  | v :: σ, e, k => by simp only [substs, List.map_cons, strip_subst, strip_substs σ e]

theorem strip_upd {n : Nat} (es : Fin n → Tm) (i : Fin n) (e : Tm) :
    (fun j => strip (upd es i e j)) = upd (fun j => strip (es j)) i (strip e) := by
  funext j; simp only [upd]; split <;> rfl

theorem IsVal.strip {v : Tm} (h : IsVal v) : IsVal (strip v) := by
  induction h with
  | cst => exact .cst
  | lam => exact .lam
  | tup _ ih => exact .tup ih

/-! ### Inversion of `strip` -/

theorem strip_cst {v : Tm} {c} : strip v = .cst c ↔ v = .cst c := by
  cases v <;> simp [strip]
theorem strip_tup {v : Tm} {n : Nat} {ws : Fin n → Tm} (h : strip v = .tup ws) :
    ∃ vs : Fin n → Tm, v = .tup vs ∧ ∀ i, strip (vs i) = ws i := by
  cases v <;> simp only [strip, reduceCtorEq] at h
  cases h; exact ⟨_, rfl, fun _ => rfl⟩
theorem strip_lam {v : Tm} {n : Nat} {I : List (Arrow n)} {e : Tm} (h : strip v = .lam I e) :
    ∃ (J : List (Arrow n)) (e' : Tm), v = .lam J e' := by
  cases v <;> simp only [strip, reduceCtorEq] at h
  cases h; exact ⟨_, _, rfl⟩

/-! ### Tests, patterns and guards -/

theorem has_strip : ∀ {τ : Test} {v : Tm}, τ.Has (strip v) ↔ τ.Has v
  | .int, v | .bool, v | .atom, v | .cst _, v => by simp only [Test.Has, strip_cst]
  | .func, v => by
    simp only [Test.Has]; constructor
    · rintro ⟨_, _, _, h⟩; obtain ⟨_, _, h⟩ := strip_lam h; exact ⟨_, _, _, h⟩
    · rintro ⟨_, _, _, rfl⟩; exact ⟨_, _, _, rfl⟩
  | .funN n, v => by
    simp only [Test.Has]; constructor
    · rintro ⟨_, _, h⟩; exact strip_lam h
    · rintro ⟨_, _, rfl⟩; exact ⟨_, _, rfl⟩
  | .tupTop, v => by
    simp only [Test.Has]; constructor
    · rintro ⟨_, _, h⟩; obtain ⟨_, h, _⟩ := strip_tup h; exact ⟨_, _, h⟩
    · rintro ⟨_, _, rfl⟩; exact ⟨_, _, rfl⟩
  | .tup τs, v => by
    simp only [Test.Has]; constructor
    · rintro ⟨ws, h, k⟩; obtain ⟨vs, rfl, e⟩ := strip_tup h
      exact ⟨vs, rfl, fun i => has_strip.1 (e i ▸ k i)⟩
    · rintro ⟨vs, rfl, k⟩; exact ⟨_, rfl, fun i => has_strip.2 (k i)⟩
  | .otup τs, v => by
    simp only [Test.Has]; constructor
    · rintro ⟨n, ws, l, h, k⟩; obtain ⟨vs, rfl, e⟩ := strip_tup h
      exact ⟨n, vs, l, rfl, fun i => has_strip.1 (e _ ▸ k i)⟩
    · rintro ⟨n, vs, l, rfl, k⟩; exact ⟨n, _, l, rfl, fun i => has_strip.2 (k i)⟩
  | .or _ _, _ => by simp only [Test.Has, has_strip]
  | .neg _, _ => by simp only [Test.Has, has_strip]

theorem Pat.Match.strip : ∀ {p : Pat} {v σ}, p.Match v σ →
    p.Match (CoreElixir.strip v) (σ.map CoreElixir.strip)
  | .cst _, _, _, h => by obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | .var, _, _, h => by simp only [Pat.Match] at h; subst h; rfl
  | .tup ps, _, _, h => by
    obtain ⟨vs, σs, rfl, h, rfl⟩ := h
    exact ⟨_, _, rfl, fun i => (h i).strip, by rw [List.map_flatMap]⟩
  | .and p q, _, _, h => by
    obtain ⟨_, _, h1, h2, rfl⟩ := h
    exact ⟨_, _, h1.strip, h2.strip, List.map_append⟩

theorem Pat.Match.unstrip : ∀ {p : Pat} {v : Tm} {σ}, p.Match (CoreElixir.strip v) σ →
    ∃ σ', p.Match v σ' ∧ σ'.map CoreElixir.strip = σ
  | .cst _, _, _, h => ⟨[], ⟨strip_cst.1 h.1, rfl⟩, h.2.symm⟩
  | .var, v, _, h => ⟨[v], rfl, by simp only [Pat.Match] at h; exact h.symm⟩
  | .tup ps, v, _, h => by
    obtain ⟨ws, σs, e, h, rfl⟩ := h
    obtain ⟨vs, rfl, q⟩ := strip_tup e
    have k := fun i => Pat.Match.unstrip (p := ps i) (v := vs i) (σ := σs i) (q i ▸ h i)
    refine ⟨_, ⟨vs, fun i => Classical.choose (k i), rfl,
      fun i => (Classical.choose_spec (k i)).1, rfl⟩, ?_⟩
    rw [List.map_flatMap]; congr 1; funext i; exact (Classical.choose_spec (k i)).2
  | .and p q, _, _, h => by
    obtain ⟨_, _, h1, h2, rfl⟩ := h
    obtain ⟨σ₁, k1, rfl⟩ := h1.unstrip
    obtain ⟨σ₂, k2, rfl⟩ := h2.unstrip
    exact ⟨_, ⟨_, _, k1, k2, rfl⟩, List.map_append⟩

theorem rank_strip (v : Tm) : rank (strip v) = rank v := by
  cases v with
  | cst c => cases c <;> rfl
  | _ => rfl
theorem vEq_strip {v w : Tm} : VEq (strip v) (strip w) ↔ VEq v w := by
  simp only [VEq, strip_strip]

theorem TermLt.strip {v w : Tm} (h : TermLt v w) : TermLt (strip v) (strip w) := by
  induction h with
  | rank h => exact .rank (by rwa [rank_strip, rank_strip])
  | int h => exact .int h
  | atom h => exact .atom h
  | fn h => exact .fn (by simpa only [CoreElixir.strip, strip_strip] using h)
  | tupLen h => exact .tupLen h
  | tup i _ k ih => exact .tup i ih fun j hj => vEq_strip.2 (k j hj)

theorem TermLt.unstrip {a b : Tm} (h : TermLt a b) : ∀ {v w : Tm}, CoreElixir.strip v = a →
    CoreElixir.strip w = b → TermLt v w := by
  induction h with
  | rank h => rintro v w rfl rfl; exact .rank (by rwa [rank_strip, rank_strip] at h)
  | int h => intro v w e e'; rw [strip_cst.1 e, strip_cst.1 e']; exact .int h
  | atom h => intro v w e e'; rw [strip_cst.1 e, strip_cst.1 e']; exact .atom h
  | fn h =>
    intro v w e e'
    rw [← e, ← e', strip_strip, strip_strip] at h
    obtain ⟨_, _, rfl⟩ := strip_lam e; obtain ⟨_, _, rfl⟩ := strip_lam e'
    exact .fn h
  | tupLen h =>
    intro v w e e'
    obtain ⟨_, rfl, _⟩ := strip_tup e; obtain ⟨_, rfl, _⟩ := strip_tup e'
    exact .tupLen h
  | tup i _ k ih =>
    intro v w e e'
    obtain ⟨_, rfl, q⟩ := strip_tup e; obtain ⟨_, rfl, q'⟩ := strip_tup e'
    exact .tup i (ih (q i) (q' i)) fun j hj => vEq_strip.1 (by rw [q j, q' j]; exact k j hj)

theorem holds_strip {o : Cmp} {v w : Tm} : o.Holds (strip v) (strip w) ↔ o.Holds v w := by
  cases o with
  | eq => exact vEq_strip
  | neq => exact not_congr vEq_strip
  | lt => exact ⟨fun h => h.unstrip rfl rfl, TermLt.strip⟩

theorem AEval.strip {σ a v} (h : AEval σ a v) :
    AEval (σ.map CoreElixir.strip) a (CoreElixir.strip v) := by
  induction h with
  | cst => exact .cst
  | var h => exact .var (by rw [List.getElem?_map, h]; rfl)
  | tup _ ih => exact .tup ih
  | @proj _ _ _ vs j _ _ ih1 ih2 => exact .proj (vs := fun i => CoreElixir.strip (vs i)) j ih1 ih2
  | size _ ih => exact .size ih

theorem AEval.unstrip {σ : List Tm} {τ a w} (h : AEval τ a w) : τ = σ.map CoreElixir.strip →
    ∃ v, AEval σ a v ∧ CoreElixir.strip v = w := by
  induction h with
  | cst => intro _; exact ⟨_, .cst, rfl⟩
  | var h =>
    rintro rfl
    rw [List.getElem?_map, Option.map_eq_some_iff] at h
    obtain ⟨v, h, e⟩ := h; exact ⟨v, .var h, e⟩
  | tup _ ih =>
    intro e
    obtain ⟨vs, h⟩ := Classical.axiomOfChoice fun i => ih i e
    exact ⟨_, .tup fun i => (h i).1, by simp only [CoreElixir.strip, fun i => (h i).2]⟩
  | proj j _ _ ih1 ih2 =>
    intro e
    obtain ⟨_, h1, e1⟩ := ih1 e; obtain ⟨_, h2, e2⟩ := ih2 e
    obtain rfl := strip_cst.1 e1
    obtain ⟨_, rfl, q⟩ := strip_tup e2
    exact ⟨_, .proj j h1 h2, q j⟩
  | size _ ih =>
    intro e
    obtain ⟨_, h, e⟩ := ih e
    obtain ⟨_, rfl, _⟩ := strip_tup e
    exact ⟨_, .size h, rfl⟩

theorem GEval.strip {σ g b} (h : GEval σ g b) : GEval (σ.map CoreElixir.strip) g b := by
  induction h with
  | isOf h k => exact .isOf h.strip (k.trans has_strip.symm)
  | cmp h h' k => exact .cmp h.strip h'.strip (k.trans holds_strip.symm)
  | andT _ _ ih1 ih2 => exact .andT ih1 ih2
  | andF _ ih => exact .andF ih
  | orT _ ih => exact .orT ih
  | orF _ _ ih1 ih2 => exact .orF ih1 ih2

theorem GEval.unstrip {σ : List Tm} {g b} (h : GEval (σ.map CoreElixir.strip) g b) :
    GEval σ g b := by
  induction h with
  | isOf h k => obtain ⟨_, l, rfl⟩ := h.unstrip rfl; exact .isOf l (k.trans has_strip)
  | cmp h h' k =>
    obtain ⟨_, l, rfl⟩ := h.unstrip rfl; obtain ⟨_, l', rfl⟩ := h'.unstrip rfl
    exact .cmp l l' (k.trans holds_strip)
  | andT _ _ ih1 ih2 => exact .andT ih1 ih2
  | andF _ ih => exact .andF ih
  | orT _ ih => exact .orT ih
  | orF _ _ ih1 ih2 => exact .orF ih1 ih2

theorem Accepts.strip {v p g σ} (h : Accepts v p g σ) :
    Accepts (CoreElixir.strip v) p g (σ.map CoreElixir.strip) := ⟨h.1.strip, h.2.strip⟩
theorem Accepts.unstrip {v p g σ} (h : Accepts (CoreElixir.strip v) p g σ) :
    ∃ σ', Accepts v p g σ' := by
  obtain ⟨σ', k, rfl⟩ := h.1.unstrip; exact ⟨σ', k, h.2.unstrip⟩

/-! ### Reductions and failures -/

theorem Step.strip {e e' : Tm} (h : Step e e') : Step (strip e) (strip e') := by
  induction h with
  | beta v =>
    rw [strip_substs, List.map_ofFn]; exact .beta fun i => (v i).strip
  | @projTup n vs j v => exact .projTup (vs := fun i => CoreElixir.strip (vs i)) j v.strip
  | @match_ v n τ es j hv h k =>
    exact .match_ (es := fun i => CoreElixir.strip (es i)) j hv.strip (has_strip.2 h)
      fun i hi c => k i hi (has_strip.1 c)
  | plus => exact .plus
  | appL _ ih => exact .appL ih
  | appR i v k _ ih =>
    simp only [CoreElixir.strip, strip_upd]; exact .appR i v.strip (fun j hj => (k j hj).strip) ih
  | projL _ ih => exact .projL ih
  | projR v _ ih => exact .projR v.strip ih
  | tup i k _ ih =>
    simp only [CoreElixir.strip, strip_upd]; exact .tup i (fun j hj => (k j hj).strip) ih
  | case _ ih => exact .case ih
  | addL _ ih => exact .addL ih
  | addR v _ ih => exact .addR v.strip ih
  | sizeTup v => exact .sizeTup v.strip
  | size _ ih => exact .size ih
  | @gmatch v σ n p g es j hv h k =>
    rw [strip_substs]
    exact .gmatch (es := fun i => CoreElixir.strip (es i)) j hv.strip h.strip fun i hi _ c => by
      obtain ⟨σ', c⟩ := c.unstrip; exact k i hi σ' c
  | gcase _ ih => exact .gcase ih

theorem Err.strip {e : Tm} {ω} (h : Err e ω) : Err (strip e) ω := by
  induction h with
  | app v vs h =>
    refine .app v.strip (fun i => (vs i).strip) fun I e k => ?_
    obtain ⟨J, e', k⟩ := strip_lam k; exact h J e' k
  | range v v' h => exact .range v.strip v'.strip fun j k => h j (strip_cst.1 k)
  | notTuple v v' h => exact .notTuple v.strip v'.strip fun n vs k =>
      have ⟨_, k, _⟩ := strip_tup k; (h _ _ k).elim
  | match_ v h => exact .match_ v.strip fun i k => h i (has_strip.1 k)
  | plus v v' h =>
    refine .plus v.strip v'.strip fun ⟨m, n, k, k'⟩ =>
      (h ⟨m, n, strip_cst.1 k, strip_cst.1 k'⟩).elim
  | appL _ ih => exact .appL ih
  | appR i v k _ ih => exact .appR i v.strip (fun j hj => (k j hj).strip) ih
  | projL _ ih => exact .projL ih
  | projR v _ ih => exact .projR v.strip ih
  | tup i k _ ih => exact .tup i (fun j hj => (k j hj).strip) ih
  | case _ ih => exact .case ih
  | addL _ ih => exact .addL ih
  | addR v _ ih => exact .addR v.strip ih
  | sizeV v h => exact .sizeV v.strip fun n vs k =>
      have ⟨_, k, _⟩ := strip_tup k; (h _ _ k).elim
  | size _ ih => exact .size ih
  | gmatch v h => exact .gmatch v.strip fun i σ k =>
      have ⟨σ', k⟩ := k.unstrip; h i σ' k
  | gcase _ ih => exact .gcase ih

/-- An outcome without its interfaces. -/
def Outcome.strip : Outcome → Outcome
  | .value v => .value (CoreElixir.strip v)
  | r => r

theorem Has.strip {e : Tm} {r} (h : Has e r) : Has (strip e) r.strip := by
  have steps : ∀ {e e'}, Steps e e' → Steps (CoreElixir.strip e) (CoreElixir.strip e') := by
    intro e e' s
    induction s with
    | refl => exact .refl
    | head s _ ih => exact .head s.strip ih
  cases r with
  | value v => exact ⟨steps h.1, h.2.strip⟩
  | failure ω => obtain ⟨e', s, k⟩ := h; exact ⟨_, steps s, k.strip⟩
  | divergence =>
    obtain ⟨f, rfl, h⟩ := h; exact ⟨fun n => CoreElixir.strip (f n), rfl, fun n => (h n).strip⟩

/-- Expressions that differ only in their interfaces have the same outcome, up to interfaces. -/
theorem Has.interfaces {e e' : Tm} {r r'} (s : CoreElixir.strip e = CoreElixir.strip e') (h : Has e r) (h' : Has e' r') :
    r.strip = r'.strip := h.strip.unique (s ▸ h'.strip)

end CoreElixir
