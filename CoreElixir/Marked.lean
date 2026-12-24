import CoreElixir.Generators
/-!
# Marked expressions and the enriched static system (Appendix "Static safety")

Marked expressions are a separate syntax, `MTm`, used only in proofs and in the conclusions
about values that contain abstractions. `erase` removes the marks.
-/
namespace CoreElixir

inductive MTm where
  | var (i : Nat)
  | cst (c : Cst)
  | lam {n : Nat} (m : Bool) (I : List (Arrow n)) (e : MTm)
  | app {n : Nat} (f : MTm) (as : Fin n → MTm)
  | tup {n : Nat} (es : Fin n → MTm)
  | proj (i e : MTm)
  | case {n : Nat} (e : MTm) (τ : Fin n → Test) (es : Fin n → MTm)
  | add (a b : MTm)
  | size (e : MTm)
  | gcase {n : Nat} (e : MTm) (p : Fin n → Pat) (g : Fin n → Guard) (es : Fin n → MTm)

def erase : MTm → Tm
  | .var i => .var i
  | .cst c => .cst c
  | .lam _ I e => .lam I (erase e)
  | .app f as => .app (erase f) fun i => erase (as i)
  | .tup es => .tup fun i => erase (es i)
  | .proj i e => .proj (erase i) (erase e)
  | .case e τ es => .case (erase e) τ fun i => erase (es i)
  | .add a b => .add (erase a) (erase b)
  | .size e => .size (erase e)
  | .gcase e p g es => .gcase (erase e) p g fun i => erase (es i)

/-- An expression as a marked expression without marks. -/
def embed : Tm → MTm
  | .var i => .var i
  | .cst c => .cst c
  | .lam I e => .lam false I (embed e)
  | .app f as => .app (embed f) fun i => embed (as i)
  | .tup es => .tup fun i => embed (es i)
  | .proj i e => .proj (embed i) (embed e)
  | .case e τ es => .case (embed e) τ fun i => embed (es i)
  | .add a b => .add (embed a) (embed b)
  | .size e => .size (embed e)
  | .gcase e p g es => .gcase (embed e) p g fun i => embed (es i)

theorem erase_embed : ∀ e : Tm, erase (embed e) = e
  | .var _ | .cst _ => rfl
  | .lam _ e => by simp only [embed, erase, erase_embed e]
  | .app f as => by simp only [embed, erase, erase_embed f, fun i => erase_embed (as i)]
  | .proj a b | .add a b => by simp only [embed, erase, erase_embed a, erase_embed b]
  | .tup es => by simp only [embed, erase, fun i => erase_embed (es i)]
  | .case e τ es | .gcase e _ _ es => by
    simp only [embed, erase, erase_embed e, fun i => erase_embed (es i)]
  | .size e => by simp only [embed, erase, erase_embed e]

/-- The marking of a value: marks the abstractions that are not inside an abstraction. -/
def mark : MTm → MTm
  | .lam _ I e => .lam true I e
  | .tup es => .tup fun i => mark (es i)
  | e => e

theorem erase_mark : ∀ e : MTm, erase (mark e) = erase e
  | .lam _ _ _ | .var _ | .cst _ | .app _ _ | .proj _ _ | .add _ _ | .case _ _ _
  | .size _ | .gcase _ _ _ _ => rfl
  | .tup es => by simp only [mark, erase, fun i => erase_mark (es i)]

def msubst (k : Nat) (v : MTm) : MTm → MTm
  | .var i => if i < k then .var i else if i = k then v else .var (i - 1)
  | .cst c => .cst c
  | .lam (n := n) m I e => .lam m I (msubst (n + k) v e)
  | .app f as => .app (msubst k v f) fun i => msubst k v (as i)
  | .proj i e => .proj (msubst k v i) (msubst k v e)
  | .add a b => .add (msubst k v a) (msubst k v b)
  | .tup es => .tup fun i => msubst k v (es i)
  | .case e τ es => .case (msubst k v e) τ fun i => msubst k v (es i)
  | .size e => .size (msubst k v e)
  | .gcase e p g es => .gcase (msubst k v e) p g fun i => msubst ((p i).vars + k) v (es i)

def msubsts (k : Nat) : List MTm → MTm → MTm
  | [], e => e
  | v :: σ, e => msubst k v (msubsts (k + 1) σ e)

theorem erase_msubst {v : MTm} : ∀ (e : MTm) (k : Nat),
    erase (msubst k v e) = subst k (erase v) (erase e)
  | .var i, k => by
    simp only [msubst, erase, subst]
    split
    · rfl
    · split <;> rfl
  | .cst _, _ => rfl
  | .lam _ _ e, k => by simp only [msubst, erase, subst, erase_msubst e]
  | .app f as, k => by
    simp only [msubst, erase, subst, erase_msubst f, fun i => erase_msubst (v := v) (as i) k]
  | .proj a b, k | .add a b, k => by
    simp only [msubst, erase, subst, erase_msubst a, erase_msubst b]
  | .tup es, k => by simp only [msubst, erase, subst, fun i => erase_msubst (v := v) (es i) k]
  | .case e τ es, k => by
    simp only [msubst, erase, subst, erase_msubst e, fun i => erase_msubst (v := v) (es i) k]
  | .size e, k => by simp only [msubst, erase, subst, erase_msubst e]
  | .gcase e p g es, k => by
    simp only [msubst, erase, subst, erase_msubst e,
      fun i => erase_msubst (v := v) (es i) ((p i).vars + k)]

theorem erase_msubsts : ∀ (σ : List MTm) (e : MTm) (k : Nat),
    erase (msubsts k σ e) = substs k (σ.map erase) (erase e)
  | [], _, _ => rfl
  | v :: σ, e, k => by
    simp only [msubsts, List.map_cons, substs, erase_msubst, erase_msubsts σ e]

/-- Matching of a marked value: the captured values keep their marks. -/
def Pat.MMatch : Pat → MTm → List MTm → Prop
  | .cst c, v, σ => v = .cst c ∧ σ = []
  | .var, v, σ => σ = [v]
  | .tup (n := n) ps, v, σ => ∃ (vs : Fin n → MTm) (σs : Fin n → List MTm), v = .tup vs ∧
      (∀ i, (ps i).MMatch (vs i) (σs i)) ∧ σ = (List.finRange n).flatMap σs
  | .and p q, v, σ => ∃ σ₁ σ₂, p.MMatch v σ₁ ∧ q.MMatch v σ₂ ∧ σ = σ₁ ++ σ₂

theorem Pat.MMatch.erase : ∀ {p : Pat} {v σ}, p.MMatch v σ →
    p.Match (CoreElixir.erase v) (σ.map CoreElixir.erase)
  | .cst _, _, _, h => by obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | .var, _, _, h => by simp only [Pat.MMatch] at h; subst h; rfl
  | .tup ps, _, _, h => by
    obtain ⟨vs, σs, rfl, h, rfl⟩ := h
    exact ⟨_, _, rfl, fun i => (h i).erase, by rw [List.map_flatMap]⟩
  | .and p q, _, _, h => by
    obtain ⟨σ₁, σ₂, h1, h2, rfl⟩ := h
    exact ⟨_, _, h1.erase, h2.erase, List.map_append⟩

theorem Pat.Match.lift : ∀ {p : Pat} {v : MTm} {σ}, p.Match (CoreElixir.erase v) σ →
    ∃ σ', p.MMatch v σ' ∧ σ'.map CoreElixir.erase = σ
  | .cst _, v, _, h => by
    obtain ⟨h, rfl⟩ := h
    cases v <;> simp only [CoreElixir.erase, reduceCtorEq, Tm.cst.injEq] at h
    subst h; exact ⟨[], ⟨rfl, rfl⟩, rfl⟩
  | .var, v, _, h => by simp only [Pat.Match] at h; subst h; exact ⟨[v], rfl, rfl⟩
  | .tup ps, v, _, h => by
    obtain ⟨vs, σs, e, h, rfl⟩ := h
    cases v <;> simp only [CoreElixir.erase, reduceCtorEq] at e
    cases e
    have k := fun i => (h i).lift
    refine ⟨_, ⟨_, fun i => Classical.choose (k i), rfl,
      fun i => (Classical.choose_spec (k i)).1, rfl⟩, ?_⟩
    rw [List.map_flatMap]; congr 1; funext i; exact (Classical.choose_spec (k i)).2
  | .and p q, v, _, h => by
    obtain ⟨_, _, h1, h2, rfl⟩ := h
    obtain ⟨σ₁, k1, rfl⟩ := h1.lift
    obtain ⟨σ₂, k2, rfl⟩ := h2.lift
    exact ⟨_, ⟨_, _, k1, k2, rfl⟩, List.map_append⟩

/-- Reduction of marked expressions: that of expressions, except that β marks the argument. -/
inductive MStep : MTm → MTm → Prop
  | beta {n : Nat} {I : List (Arrow n)} {vs : Fin n → MTm} : (∀ i, IsVal (erase (vs i))) →
      MStep (.app (.lam m I e) vs) (msubsts 0 (List.ofFn fun i => mark (vs i)) e)
  | projTup {n : Nat} {vs : Fin n → MTm} (j : Fin n) : IsVal (erase (.tup vs)) →
      MStep (.proj (.cst (.int (j.val : Int))) (.tup vs)) (vs j)
  | match_ {n : Nat} {τ : Fin n → Test} {es : Fin n → MTm} (j : Fin n) : IsVal (erase v) →
      (τ j).Has (erase v) → (∀ i, i < j → ¬ (τ i).Has (erase v)) → MStep (.case v τ es) (es j)
  | plus : MStep (.add (.cst (.int a)) (.cst (.int b))) (.cst (.int (a + b)))
  | appL {n : Nat} {as : Fin n → MTm} : MStep f f' → MStep (.app f as) (.app f' as)
  | appR {n : Nat} {as : Fin n → MTm} (i : Fin n) : IsVal (erase f) →
      (∀ j, j < i → IsVal (erase (as j))) → MStep (as i) a' → MStep (.app f as) (.app f (upd as i a'))
  | projL : MStep i i' → MStep (.proj i e) (.proj i' e)
  | projR : IsVal (erase i) → MStep e e' → MStep (.proj i e) (.proj i e')
  | tup {n : Nat} {es : Fin n → MTm} (i : Fin n) : (∀ j, j < i → IsVal (erase (es j))) →
      MStep (es i) e' → MStep (.tup es) (.tup (upd es i e'))
  | case {n : Nat} {τ : Fin n → Test} {es : Fin n → MTm} :
      MStep e e' → MStep (.case e τ es) (.case e' τ es)
  | addL : MStep a a' → MStep (.add a b) (.add a' b)
  | addR : IsVal (erase a) → MStep b b' → MStep (.add a b) (.add a b')
  | sizeTup {n : Nat} {vs : Fin n → MTm} : IsVal (erase (.tup vs)) →
      MStep (.size (.tup vs)) (.cst (.int n))
  | size : MStep e e' → MStep (.size e) (.size e')
  | gmatch {n : Nat} {p : Fin n → Pat} {g : Fin n → Guard} {es : Fin n → MTm} (j : Fin n) :
      IsVal (erase v) → (p j).MMatch v σ → GEval (σ.map erase) (g j) true →
      (∀ i, i < j → ∀ σ', ¬ Accepts (erase v) (p i) (g i) σ') →
      MStep (.gcase v p g es) (msubsts 0 σ (es j))
  | gcase {n : Nat} {p : Fin n → Pat} {g : Fin n → Guard} {es : Fin n → MTm} :
      MStep e e' → MStep (.gcase e p g es) (.gcase e' p g es)

theorem erase_upd {n : Nat} (es : Fin n → MTm) (i : Fin n) (e : MTm) :
    (fun j => erase (upd es i e j)) = upd (fun j => erase (es j)) i (erase e) := by
  funext j; simp only [upd]; split <;> rfl

/-- Reductions of the erasure lift to marked expressions. -/
theorem lift_step : ∀ (m : MTm) {e' : Tm}, Step (erase m) e' → ∃ m', MStep m m' ∧ erase m' = e'
  | .var _, _, s | .cst _, _, s | .lam _ _ _, _, s => by cases s
  | .app f as, e', s => by
    simp only [erase] at s
    generalize hf : erase f = f' at s
    cases s with
    | appL s => subst hf; obtain ⟨m, k, rfl⟩ := lift_step f s; exact ⟨_, .appL k, rfl⟩
    | appR i v hj s =>
      subst hf; obtain ⟨m, k, rfl⟩ := lift_step (as i) s
      exact ⟨_, .appR i v hj k, by simp only [erase, erase_upd]⟩
    | beta v =>
      cases f <;> simp only [erase, reduceCtorEq] at hf
      cases hf
      exact ⟨_, .beta v, by
        rw [erase_msubsts, List.map_ofFn]; congr 2; funext i; exact erase_mark _⟩
  | .proj i e, e', s => by
    simp only [erase] at s
    generalize hi : erase i = i' at s
    generalize he : erase e = e0 at s
    cases s with
    | projL s => subst hi he; obtain ⟨m, k, rfl⟩ := lift_step i s; exact ⟨_, .projL k, rfl⟩
    | projR v s => subst hi he; obtain ⟨m, k, rfl⟩ := lift_step e s; exact ⟨_, .projR v k, rfl⟩
    | projTup j v =>
      cases i <;> simp only [erase, reduceCtorEq, Tm.cst.injEq] at hi
      subst hi
      cases e <;> simp only [erase, reduceCtorEq] at he
      cases he
      exact ⟨_, .projTup j v, rfl⟩
  | .add a b, e', s => by
    simp only [erase] at s
    generalize ha : erase a = a' at s
    generalize hb : erase b = b' at s
    cases s with
    | addL s => subst ha hb; obtain ⟨m, k, rfl⟩ := lift_step a s; exact ⟨_, .addL k, rfl⟩
    | addR v s => subst ha hb; obtain ⟨m, k, rfl⟩ := lift_step b s; exact ⟨_, .addR v k, rfl⟩
    | plus =>
      cases a <;> simp only [erase, reduceCtorEq, Tm.cst.injEq] at ha
      cases b <;> simp only [erase, reduceCtorEq, Tm.cst.injEq] at hb
      subst ha hb
      exact ⟨_, .plus, rfl⟩
  | .tup es, e', s => by
    simp only [erase] at s
    cases s with
    | tup i v s =>
      obtain ⟨m, k, rfl⟩ := lift_step (es i) s
      exact ⟨_, .tup i v k, by simp only [erase, erase_upd]⟩
  | .case e τ es, e', s => by
    simp only [erase] at s
    cases s with
    | case s => obtain ⟨m, k, rfl⟩ := lift_step e s; exact ⟨_, .case k, rfl⟩
    | match_ j v h h' => exact ⟨_, .match_ j v h h', rfl⟩
  | .size e, e', s => by
    simp only [erase] at s
    generalize he : erase e = e0 at s
    cases s with
    | size s => subst he; obtain ⟨m, k, rfl⟩ := lift_step e s; exact ⟨_, .size k, rfl⟩
    | sizeTup v =>
      cases e <;> simp only [erase, reduceCtorEq] at he
      cases he
      exact ⟨_, .sizeTup v, rfl⟩
  | .gcase e p g es, e', s => by
    simp only [erase] at s
    cases s with
    | gcase s => obtain ⟨m, k, rfl⟩ := lift_step e s; exact ⟨_, .gcase k, rfl⟩
    | gmatch j v h h' =>
      obtain ⟨σ, hσ, rfl⟩ := h.1.lift
      exact ⟨_, .gmatch j v hσ h.2 h', erase_msubsts _ _ _⟩

/-- Definition "Enriched static system", Γ ⊢s¬ e : t; `om` allows the ω-rules. -/
inductive SE (O : Type) (om : Bool) : List Ty → MTm → Ty → Prop
  | cst : SE O om Γ (.cst c) (.cst c)
  | var : Γ[i]? = some t → SE O om Γ (.var i) t
  | tup {n : Nat} {es : Fin n → MTm} {ts : Fin n → Ty} :
      (∀ i, SE O om Γ (es i) (ts i)) → SE O om Γ (.tup es) (.tup ts)
  | lam {n : Nat} {I : List (Arrow n)} : I ≠ [] → (∀ x ∈ I, SE O om (List.ofFn x.1 ++ Γ) e x.2) → Separated O I →
      SE O om Γ (.lam false I e) (.arrs I)
  | lamNeg {n : Nat} {I : List (Arrow n)} (H : List Ty) : I ≠ [] →
      (∀ x ∈ I, SE O om (List.ofFn x.1 ++ Γ) e x.2) → Separated O I →
      (∀ a ∈ H, Atom a ∧ ¬ Sub O (Ty.arrs I).up a) →
      SE O om Γ (.lam true I e) (.and (Ty.arrs I).up (.bigAnd (H.map .neg)))
  | app {n : Nat} {as : Fin n → MTm} {ts : Fin n → Ty} : SE O om Γ f (.arr ts s) →
      (∀ i, SE O om Γ (as i) (ts i)) → (∀ i, (ts i).Static) → SE O om Γ (.app f as) s
  | case {n : Nat} {τ : Fin n → Test} {es : Fin n → MTm} : SE O om Γ e t →
      (∀ i, ¬ Sub O (region t τ i) .bot → SE O om Γ (es i) s) → Sub O t (tests τ) →
      SE O om Γ (.case e τ es) s
  | proj {n : Nat} {ts : Fin (n + 1) → Ty} (K : List (Fin (n + 1))) :
      SE O om Γ i (indices K) → SE O om Γ e (.otup ts) → SE O om Γ (.proj i e) (.bigOr (K.map ts))
  | add : SE O om Γ a .int → SE O om Γ b .int → SE O om Γ (.add a b) .int
  | size : SE O om Γ e .tupTop → SE O om Γ (.size e) .int
  | gcase {n : Nat} {p : Fin n → Pat} {g : Fin n → Guard} {es : Fin n → MTm}
      {B : Fin n → List (Ty × Bool)} : SE O om Γ e t → SeqAcc O t p g B →
      (∀ i, ∀ x ∈ B i, ¬ Sub O x.1 .bot → SE O om (tyEnv O x.1 (p i) ++ Γ) (es i) s) →
      Sub O t (unionAll fun i => sureTy (B i)) → SE O om Γ (.gcase e p g es) s
  | gcaseOm {n : Nat} {p : Fin n → Pat} {g : Fin n → Guard} {es : Fin n → MTm}
      {B : Fin n → List (Ty × Bool)} : om = true → SE O om Γ e t → SeqAcc O t p g B →
      (∀ i, ∀ x ∈ B i, ¬ Sub O x.1 .bot → SE O om (tyEnv O x.1 (p i) ++ Γ) (es i) s) →
      Sub O t (unionAll fun i => possTy (B i)) → SE O om Γ (.gcase e p g es) s
  | sub : SE O om Γ e t → Sub O t s → SE O om Γ e s
  | and : SE O om Γ e t → SE O om Γ e s → SE O om Γ e (.and t s)
  | projOm {n : Nat} {ts : Fin (n + 1) → Ty} : om = true → SE O om Γ i .int →
      SE O om Γ e (.tup ts) → SE O om Γ (.proj i e) (unionAll ts)
  | projTopOm : om = true → SE O om Γ i .int → SE O om Γ e .tupTop → SE O om Γ (.proj i e) .top

theorem Typing.toSE {O : Type} {dyn om : Bool} (h : Typing O dyn om Γ e t) :
    dyn = false → SE O om Γ (embed e) t := by
  induction h with
  | cst => intro _; exact .cst
  | var h => intro _; exact .var h
  | tup _ ih => intro g; exact .tup fun i => ih i g
  | lam n _ s ih => intro g; exact .lam n (fun x hx => ih x hx g) s
  | app _ _ s ih1 ih2 => intro g; exact .app (ih1 g) (fun i => ih2 i g) s
  | case _ _ s ih1 ih2 => intro g; exact .case (ih1 g) (fun i r => ih2 i r g) s
  | proj K _ _ ih1 ih2 => intro g; exact .proj K (ih1 g) (ih2 g)
  | add _ _ ih1 ih2 => intro g; exact .add (ih1 g) (ih2 g)
  | size _ ih => intro g; exact .size (ih g)
  | gcase _ b _ s ih1 ih2 =>
    intro g; exact .gcase (ih1 g) b (fun i x hx r => ih2 i x hx r g) s
  | gcaseOm w _ b _ s ih1 ih2 =>
    intro g; exact .gcaseOm w (ih1 g) b (fun i x hx r => ih2 i x hx r g) s
  | sub _ s ih => intro g; exact .sub (ih g) s
  | projOm w _ _ ih1 ih2 => intro g; exact .projOm w (ih1 g) (ih2 g)
  | projTopOm w _ _ ih1 ih2 => intro g; exact .projTopOm w (ih1 g) (ih2 g)
  | lamDyn d | lamStar d | appDyn d | appStar d | projDyn d | projStar d | caseStar d
  | addStar d | sizeStar d | gcaseStar d => intro g; rw [d] at g; cases g

variable {O : Type} {om : Bool}

theorem SE.ctx (h : SE O om Γ e t) : ∀ {k : Nat} {Γ' : List Ty}, ClosedAt k (erase e) →
    (∀ i, i < k → Γ[i]? = Γ'[i]?) → SE O om Γ' e t := by
  have ext : ∀ {Γ Γ' : List Ty} {k n : Nat} (ts : Fin n → Ty), (∀ i, i < k → Γ[i]? = Γ'[i]?) →
      ∀ i, i < n + k → (List.ofFn ts ++ Γ)[i]? = (List.ofFn ts ++ Γ')[i]? :=
    fun ts h i hi => ctx_append h _ i (by rwa [List.length_ofFn])
  induction h with
  | cst => intros; exact .cst
  | var h => intro k Γ' c g; exact .var (by rw [← g _ c]; exact h)
  | tup _ ih => intro k Γ' c g; exact .tup fun i => ih i (c i) g
  | lam n _ s ih => intro k Γ' c g; exact .lam n (fun x hx => ih x hx c (ext _ g)) s
  | lamNeg H n _ s a ih =>
    intro k Γ' c g; exact .lamNeg H n (fun x hx => ih x hx c (ext _ g)) s a
  | app _ _ s ih1 ih2 => intro k Γ' c g; exact .app (ih1 c.1 g) (fun i => ih2 i (c.2 i) g) s
  | case _ _ s ih1 ih2 =>
    intro k Γ' c g; exact .case (ih1 c.1 g) (fun i r => ih2 i r (c.2 i) g) s
  | proj K _ _ ih1 ih2 => intro k Γ' c g; exact .proj K (ih1 c.1 g) (ih2 c.2 g)
  | add _ _ ih1 ih2 => intro k Γ' c g; exact .add (ih1 c.1 g) (ih2 c.2 g)
  | size _ ih => intro k Γ' c g; exact .size (ih (k := k) c g)
  | gcase _ b _ s ih1 ih2 =>
    intro k Γ' c g
    exact .gcase (ih1 c.1 g) b (fun i x hx r => ih2 i x hx r (c.2 i).2
      (by simpa [tyEnv_length] using ctx_append g (tyEnv O x.1 _))) s
  | gcaseOm w _ b _ s ih1 ih2 =>
    intro k Γ' c g
    exact .gcaseOm w (ih1 c.1 g) b (fun i x hx r => ih2 i x hx r (c.2 i).2
      (by simpa [tyEnv_length] using ctx_append g (tyEnv O x.1 _))) s
  | sub _ s ih => intro k Γ' c g; exact .sub (ih c g) s
  | and _ _ ih1 ih2 => intro k Γ' c g; exact .and (ih1 c g) (ih2 c g)
  | projOm w _ _ ih1 ih2 => intro k Γ' c g; exact .projOm w (ih1 c.1 g) (ih2 c.2 g)
  | projTopOm w _ _ ih1 ih2 => intro k Γ' c g; exact .projTopOm w (ih1 c.1 g) (ih2 c.2 g)

/-- Lemma "Static Substitution", for a closed value and the last variable. -/
theorem SE.subst {v : MTm} {s : Ty} (cv : Closed (erase v)) (hv : SE O om [] v s)
    (h : SE O om Γ e t) : ∀ {Δ : List Ty}, Γ = Δ ++ [s] → SE O om Δ (msubst Δ.length v e) t := by
  induction h with
  | cst => intros; exact .cst
  | @var Γ i t h =>
    intro Δ e; subst e
    simp only [msubst]
    split
    · next hi => rw [List.getElem?_append_left hi] at h; exact .var h
    · next hi =>
      rw [List.getElem?_append_right (by omega)] at h
      split
      · next e =>
        subst e; simp at h; subst h
        exact hv.ctx cv fun i hi => absurd hi (Nat.not_lt_zero i)
      · have : i - Δ.length ≠ 0 := by omega
        obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero this
        simp [hj] at h
  | tup _ ih => intro Δ g; exact .tup fun i => ih i g
  | lam n _ s ih => intro Δ g; exact .lam n (fun x hx => by
      have := ih x hx (Δ := List.ofFn x.1 ++ Δ) (by simp [g])
      rwa [List.length_append, List.length_ofFn] at this) s
  | lamNeg H n _ s a ih =>
    intro Δ g; exact .lamNeg H n (fun x hx => by
      have := ih x hx (Δ := List.ofFn x.1 ++ Δ) (by simp [g])
      rwa [List.length_append, List.length_ofFn] at this) s a
  | app _ _ s ih1 ih2 => intro Δ g; exact .app (ih1 g) (fun i => ih2 i g) s
  | case _ _ s ih1 ih2 => intro Δ g; exact .case (ih1 g) (fun i r => ih2 i r g) s
  | proj K _ _ ih1 ih2 => intro Δ g; exact .proj K (ih1 g) (ih2 g)
  | add _ _ ih1 ih2 => intro Δ g; exact .add (ih1 g) (ih2 g)
  | size _ ih => intro Δ g; exact .size (ih g)
  | @gcase _ _ _ _ _ p _ _ _ _ b _ s ih1 ih2 =>
    intro Δ g; exact .gcase (ih1 g) b (fun i x hx r => by
      have := ih2 i x hx r (Δ := tyEnv O x.1 (p i) ++ Δ) (by simp [g])
      rwa [List.length_append, tyEnv_length] at this) s
  | @gcaseOm _ _ _ _ _ p _ _ _ w _ b _ s ih1 ih2 =>
    intro Δ g; exact .gcaseOm w (ih1 g) b (fun i x hx r => by
      have := ih2 i x hx r (Δ := tyEnv O x.1 (p i) ++ Δ) (by simp [g])
      rwa [List.length_append, tyEnv_length] at this) s
  | sub _ s ih => intro Δ g; exact .sub (ih g) s
  | and _ _ ih1 ih2 => intro Δ g; exact .and (ih1 g) (ih2 g)
  | projOm w _ _ ih1 ih2 => intro Δ g; exact .projOm w (ih1 g) (ih2 g)
  | projTopOm w _ _ ih1 ih2 => intro Δ g; exact .projTopOm w (ih1 g) (ih2 g)

/-- Substitution of closed values for the last variables of the environment. -/
theorem SE.substs : ∀ {σ : List MTm} {ts Δ : List Ty} {e t},
    σ.length = ts.length → (∀ v ∈ σ, Closed (erase v)) →
    (∀ (i : Nat) (v : MTm) (s : Ty), σ[i]? = some v → ts[i]? = some s → SE O om [] v s) →
    SE O om (Δ ++ ts) e t → SE O om Δ (msubsts Δ.length σ e) t
  | [], [], _, _, _, _, _, _, h => by simpa [msubsts] using h
  | v :: σ, s :: ts, Δ, e, t, l, c, hv, h => by
    have ih := SE.substs (σ := σ) (ts := ts) (Δ := Δ ++ [s]) (e := e) (t := t)
      (by simpa using l) (fun w hw => c w (by simp [hw]))
      (fun i w u h1 h2 => hv (i + 1) w u (by simpa using h1) (by simpa using h2)) (by simpa using h)
    simp only [List.length_append, List.length_singleton] at ih
    exact SE.subst (c v (by simp)) (hv 0 v s rfl rfl) ih rfl

/-- Substitution of closed values for the parameters of an abstraction. -/
theorem SE.substsFn {n : Nat} {vs : Fin n → MTm} {ts : Fin n → Ty} {e t}
    (c : ∀ i, Closed (erase (vs i))) (hv : ∀ i, SE O om [] (vs i) (ts i))
    (h : SE O om (List.ofFn ts ++ []) e t) : SE O om [] (msubsts 0 (List.ofFn vs) e) t := by
  refine SE.substs (Δ := []) (ts := List.ofFn ts) (by simp)
    (fun v hv => by obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hv; exact c i) (fun i v s h1 h2 => ?_)
    (by simpa using h)
  rw [List.getElem?_ofFn] at h1 h2
  split at h1
  · next hi =>
    rw [dite_eq_left hi] at h2
    cases h1; cases h2; exact hv _
  · cases h1

end CoreElixir
