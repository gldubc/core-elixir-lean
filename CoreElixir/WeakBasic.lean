import CoreElixir.GuardCorrect
import CoreElixir.Typing
/-! # Basic properties of the weak systems: ?-typing, totality, context, substitution -/
namespace CoreElixir
variable {O : Type} {A : Tm → Ty → Prop}

theorem Weak.top (h : Weak O A Γ e t) : Weak O A Γ e .top := .sub h .top

/-- The axioms concern closed abstractions only. -/
def LamAx (A : Tm → Ty → Prop) : Prop := ∀ e t, A e t →
  Closed e ∧ ∃ (n : Nat) (I : List (Arrow n)) (b : Tm), e = .lam I b

/-- Lemma "Static typing implies dynamic typing". -/
theorem Weak.dyn (hA : LamAx A) (h : Weak O A Γ e t) : Weak O A Γ e .dyn := by
  induction h with
  | cst => exact .sub .cst .and_right
  | var h => exact .sub (.var h) .and_right
  | unit => exact .sub (.unit (ts := fun _ => .dyn)) .and_right
  | lamDyn => exact .sub .lamDyn .and_right
  | add a b _ _ => exact .sub (.add a b) .and_right
  | size e _ => exact .sub (.size e) .and_right
  | gcase e b _ _ ih => exact .sub (.gcase e b ih) .and_right
  | @tup _ n _ _ h ih =>
    cases n with
    | zero => exact .sub (.unit (ts := fun _ => .dyn)) .and_right
    | succ n =>
      refine .sub (.tup ih) fun p d m => ?_
      obtain ⟨ds, _, m⟩ := m
      have := m 0
      simpa using this
  | lam _ _ | lamStar _ _ _ _ => exact .sub .lamDyn .and_right
  | app f a _ _ _ => exact .appDyn f.top fun i => (a i).top
  | appDyn f a _ _ => exact .appDyn f a
  | appStar f a _ _ => exact .appDyn f.top a
  | proj K e i _ _ => exact .projTop e.top i.top
  | projInt e i _ _ => exact .projTop e.top i
  | projTop e i _ _ => exact .projTop e i
  | case e _ _ ih => exact .sub (.case e ih) .and_right
  | sub _ _ ih => exact ih
  | and _ _ ih _ => exact ih
  | ax h => obtain ⟨_, _, _, _, rfl⟩ := hA _ _ h; exact .sub .lamDyn .and_right

theorem Weak.andDyn (hA : LamAx A) (h : Weak O A Γ e t) : Weak O A Γ e (.and t .dyn) :=
  .and h (h.dyn hA)

/-- Lemma "Totality". -/
theorem Weak.total : ∀ {e : Tm} {Γ : List Ty}, ClosedAt Γ.length e → Weak O A Γ e .top
  | .var _, _, c => .sub (.var (List.getElem?_eq_getElem c)) .top
  | .cst _, _, _ => .sub .cst .top
  | .lam _ _, _, _ => .sub .lamDyn .top
  | .app _ _, _, c => .sub (.appDyn (total c.1) fun i => total (c.2 i)) .top
  | .proj _ _, _, c => .sub (.projTop (total c.2) (total c.1)) .top
  | .add _ _, _, c => .sub (.add (total c.1) (total c.2)) .top
  | .tup _, _, c => .sub (.tup fun i => total (c i)) .top
  | .case _ _ _, _, c => .sub (.case (total c.1) fun i _ => total (c.2 i)) .top
  | .size e, _, c => .sub (.size (total (e := e) c)) .top
  | .gcase _ p g _, _, c => by
    obtain ⟨B, hB⟩ := SeqAcc.exist O .top p g
    exact .sub (.gcase (total c.1) hB fun i _ _ _ =>
      total (by simpa [tyEnv_length] using (c.2 i).2)) .top

theorem ctx_append {Γ Γ' : List Ty} {k : Nat} (h : ∀ i, i < k → Γ[i]? = Γ'[i]?) (Δ : List Ty) :
    ∀ i, i < Δ.length + k → (Δ ++ Γ)[i]? = (Δ ++ Γ')[i]? := by
  intro i hi
  by_cases l : i < Δ.length
  · rw [List.getElem?_append_left l, List.getElem?_append_left l]
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
    exact h _ (by omega)

/-- Lemma "Context agreement". -/
theorem Weak.ctx (h : Weak O A Γ e t) : ∀ {k : Nat} {Γ' : List Ty}, ClosedAt k e →
    (∀ i, i < k → Γ[i]? = Γ'[i]?) → Weak O A Γ' e t := by
  induction h with
  | cst => intros; exact .cst
  | unit => intros; exact .unit
  | var h => intro k Γ' c g; exact .var (by rw [← g _ c]; exact h)
  | tup _ ih => intro k Γ' c g; exact .tup fun i => ih i (c i) g
  | lam _ ih =>
    intro k Γ' c g
    exact .lam fun x hx => ih x hx c fun i hi => ctx_append g _ i (by rwa [List.length_ofFn])
  | lamDyn => intros; exact .lamDyn
  | lamStar _ _ ih1 ih2 =>
    intro k Γ' c g; exact .lamStar (ih1 c g) (ih2 c (ctx_append g [.dyn]))
  | app _ _ s ih1 ih2 => intro k Γ' c g; exact .app (ih1 c.1 g) (fun i => ih2 i (c.2 i) g) s
  | appDyn _ _ ih1 ih2 => intro k Γ' c g; exact .appDyn (ih1 c.1 g) fun i => ih2 i (c.2 i) g
  | appStar _ _ ih1 ih2 => intro k Γ' c g; exact .appStar (ih1 c.1 g) fun i => ih2 i (c.2 i) g
  | proj K _ _ ih1 ih2 => intro k Γ' c g; exact .proj K (ih1 c.2 g) (ih2 c.1 g)
  | projInt _ _ ih1 ih2 => intro k Γ' c g; exact .projInt (ih1 c.2 g) (ih2 c.1 g)
  | projTop _ _ ih1 ih2 => intro k Γ' c g; exact .projTop (ih1 c.2 g) (ih2 c.1 g)
  | case _ _ ih1 ih2 => intro k Γ' c g; exact .case (ih1 c.1 g) fun i r => ih2 i r (c.2 i) g
  | add _ _ ih1 ih2 => intro k Γ' c g; exact .add (ih1 c.1 g) (ih2 c.2 g)
  | size _ ih => intro k Γ' c g; exact .size (ih (k := k) c g)
  | gcase _ b _ ih1 ih2 =>
    intro k Γ' c g
    exact .gcase (ih1 c.1 g) b fun i x hx r => ih2 i x hx r (c.2 i).2
      (by simpa [tyEnv_length] using ctx_append g (tyEnv O x.1 _))
  | sub _ s ih => intro k Γ' c g; exact .sub (ih c g) s
  | and _ _ ih1 ih2 => intro k Γ' c g; exact .and (ih1 c g) (ih2 c g)
  | ax h => intros; exact .ax h

theorem Weak.weaken (h : Weak O A Γ e t) (c : Closed e) (Γ' : List Ty) : Weak O A Γ' e t :=
  h.ctx c fun i hi => absurd hi (Nat.not_lt_zero i)

/-- Lemma "Substitution", for a closed value and the last variable of the environment. -/
theorem Weak.subst (hA : LamAx A) {v : Tm} {s : Ty} (cv : Closed v) (hv : Weak O A [] v s)
    (h : Weak O A Γ e t) : ∀ {Δ : List Ty}, Γ = Δ ++ [s] →
    Weak O A Δ (CoreElixir.subst Δ.length v e) t := by
  induction h with
  | cst => intros; exact .cst
  | unit => intros; exact .unit
  | @var Γ i t h =>
    intro Δ e; subst e
    simp only [CoreElixir.subst]
    split
    · next hi => rw [List.getElem?_append_left hi] at h; exact .var h
    · next hi =>
      rw [List.getElem?_append_right (by omega)] at h
      split
      · next e =>
        subst e; simp at h; subst h
        exact (hv.andDyn hA).weaken cv Δ
      · have : i - Δ.length ≠ 0 := by omega
        obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero this
        simp [hj] at h
  | tup _ ih => intro Δ g; exact .tup fun i => ih i g
  | lam _ ih =>
    intro Δ g; exact .lam fun x hx => by
      have := ih x hx (Δ := List.ofFn x.1 ++ Δ) (by simp [g])
      rwa [List.length_append, List.length_ofFn] at this
  | lamDyn => intros; exact .lamDyn
  | lamStar _ _ ih1 ih2 =>
    intro Δ g; exact .lamStar (ih1 g) (by
      have := ih2 (Δ := .dyn :: Δ) (by simp [g])
      rwa [List.length_cons, Nat.add_comm] at this)
  | app _ _ s ih1 ih2 => intro Δ g; exact .app (ih1 g) (fun i => ih2 i g) s
  | appDyn _ _ ih1 ih2 => intro Δ g; exact .appDyn (ih1 g) fun i => ih2 i g
  | appStar _ _ ih1 ih2 => intro Δ g; exact .appStar (ih1 g) fun i => ih2 i g
  | proj K _ _ ih1 ih2 => intro Δ g; exact .proj K (ih1 g) (ih2 g)
  | projInt _ _ ih1 ih2 => intro Δ g; exact .projInt (ih1 g) (ih2 g)
  | projTop _ _ ih1 ih2 => intro Δ g; exact .projTop (ih1 g) (ih2 g)
  | case _ _ ih1 ih2 => intro Δ g; exact .case (ih1 g) fun i r => ih2 i r g
  | add _ _ ih1 ih2 => intro Δ g; exact .add (ih1 g) (ih2 g)
  | size _ ih => intro Δ g; exact .size (ih g)
  | @gcase _ _ _ _ _ p _ _ _ _ b _ ih1 ih2 =>
    intro Δ g; exact .gcase (ih1 g) b fun i x hx r => by
      have := ih2 i x hx r (Δ := tyEnv O x.1 (p i) ++ Δ) (by simp [g])
      rwa [List.length_append, tyEnv_length] at this
  | sub _ s ih => intro Δ g; exact .sub (ih g) s
  | and _ _ ih1 ih2 => intro Δ g; exact .and (ih1 g) (ih2 g)
  | ax h => intro Δ g; rw [subst_closed ((hA _ _ h).1.mono (Nat.zero_le _))]; exact .ax h

/-- Substitution of closed values for the last variables of the environment. -/
theorem Weak.substs (hA : LamAx A) : ∀ {σ : List Tm} {ts Δ : List Ty} {e t},
    σ.length = ts.length → (∀ v ∈ σ, Closed v) →
    (∀ (i : Nat) (v : Tm) (s : Ty), σ[i]? = some v → ts[i]? = some s → Weak O A [] v s) →
    Weak O A (Δ ++ ts) e t → Weak O A Δ (CoreElixir.substs Δ.length σ e) t
  | [], [], _, _, _, _, _, _, h => by simpa [CoreElixir.substs] using h
  | v :: σ, s :: ts, Δ, e, t, l, c, hv, h => by
    have ih := Weak.substs hA (σ := σ) (ts := ts) (Δ := Δ ++ [s]) (e := e) (t := t)
      (by simpa using l) (fun w hw => c w (by simp [hw]))
      (fun i w u h1 h2 => hv (i + 1) w u (by simpa using h1) (by simpa using h2)) (by simpa using h)
    simp only [List.length_append, List.length_singleton] at ih
    exact Weak.subst hA (c v (by simp)) (hv 0 v s rfl rfl) ih rfl

/-- Substitution of closed values for the parameters of an abstraction. -/
theorem Weak.substsFn (hA : LamAx A) {n : Nat} {vs : Fin n → Tm} {ts : Fin n → Ty} {e t}
    (c : ∀ i, Closed (vs i)) (hv : ∀ i, Weak O A [] (vs i) (ts i)) (h : Weak O A (List.ofFn ts) e t) :
    Weak O A [] (CoreElixir.substs 0 (List.ofFn vs) e) t := by
  refine Weak.substs hA (Δ := []) (ts := List.ofFn ts) (by simp)
    (fun v hv => by obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hv; exact c i) (fun i v s h1 h2 => ?_) h
  rw [List.getElem?_ofFn] at h1 h2
  split at h1
  · next hi =>
    rw [dite_eq_left hi] at h2
    cases h1; cases h2; exact hv _
  · cases h1

/-- A derivation for `e` uses axioms only on subterms of `e`. -/
theorem Weak.change (h : Weak O A Γ e t) : ∀ {A' : Tm → Ty → Prop},
    (∀ u s, depth u ≤ depth e → A u s → A' u s) → Weak O A' Γ e t := by
  induction h with
  | cst => intros; exact .cst
  | unit => intros; exact .unit
  | var h => intros; exact .var h
  | tup _ ih =>
    intro A' g
    exact .tup fun i => ih i fun u s hu => g u s
      (Nat.le_succ_of_le (Nat.le_trans hu (le_finMax (fun i => depth _) i)))
  | lam _ ih => intro A' g; exact .lam fun x hx => ih x hx fun u s hu => g u s (Nat.le_succ_of_le hu)
  | lamDyn => intros; exact .lamDyn
  | lamStar _ _ ih1 ih2 =>
    intro A' g; exact .lamStar (ih1 g) (ih2 fun u s hu => g u s (Nat.le_succ_of_le hu))
  | @app _ _ _ _ as _ _ _ s ih1 ih2 =>
    intro A' g; exact .app (ih1 fun u s hu => g u s (by simp only [depth]; omega))
      (fun i => ih2 i fun u s hu => g u s (by
        have := le_finMax (fun i => depth (as i)) i; simp only [depth]; omega)) s
  | @appDyn _ _ _ as _ _ ih1 ih2 =>
    intro A' g; exact .appDyn (ih1 fun u s hu => g u s (by simp only [depth]; omega))
      fun i => ih2 i fun u s hu => g u s (by
        have := le_finMax (fun i => depth (as i)) i; simp only [depth]; omega)
  | @appStar _ _ _ _ as _ _ ih1 ih2 =>
    intro A' g; exact .appStar (ih1 fun u s hu => g u s (by simp only [depth]; omega))
      fun i => ih2 i fun u s hu => g u s (by
        have := le_finMax (fun i => depth (as i)) i; simp only [depth]; omega)
  | proj K _ _ ih1 ih2 =>
    intro A' g; exact .proj K (ih1 fun u s hu => g u s (by simp only [depth]; omega))
      (ih2 fun u s hu => g u s (by simp only [depth]; omega))
  | projInt _ _ ih1 ih2 =>
    intro A' g; exact .projInt (ih1 fun u s hu => g u s (by simp only [depth]; omega))
      (ih2 fun u s hu => g u s (by simp only [depth]; omega))
  | projTop _ _ ih1 ih2 =>
    intro A' g; exact .projTop (ih1 fun u s hu => g u s (by simp only [depth]; omega))
      (ih2 fun u s hu => g u s (by simp only [depth]; omega))
  | @case Γ e t s n τ es _ _ ih1 ih2 =>
    intro A' g
    refine .case (ih1 fun u s hu => g u s (by simp only [depth]; omega)) fun i r =>
      ih2 i r fun u s hu => g u s ?_
    have := le_finMax (fun i => depth (es i)) i
    simp only [depth]; omega
  | add _ _ ih1 ih2 =>
    intro A' g; exact .add (ih1 fun u s hu => g u s (by simp only [depth]; omega))
      (ih2 fun u s hu => g u s (by simp only [depth]; omega))
  | size _ ih => intro A' g; exact .size (ih fun u s hu => g u s (Nat.le_succ_of_le hu))
  | @gcase Γ e t s n p gs es B _ b _ ih1 ih2 =>
    intro A' g
    refine .gcase (ih1 fun u s hu => g u s (by simp only [depth]; omega)) b fun i x hx r =>
      ih2 i x hx r fun u s hu => g u s ?_
    have := le_finMax (fun i => depth (es i)) i
    simp only [depth]; omega
  | sub _ s ih => intro A' g; exact .sub (ih g) s
  | and _ _ ih1 ih2 => intro A' g; exact .and (ih1 g) (ih2 g)
  | ax h => intro A' g; exact .ax (g _ _ (Nat.le_refl _) h)

theorem weakN_iff (h : depth e < N) : WeakN O N Γ e t ↔ WeakE O Γ e t := by
  rw [WeakN, WeakE]
  constructor
  · intro k; exact k.change fun u s _ ⟨n, I, b, e, c, _, sd⟩ => ⟨n, I, b, e, c, sd⟩
  · intro k; exact k.change fun u s hu ⟨n, I, b, e, c, sd⟩ => ⟨n, I, b, e, c, by omega, sd⟩

/-- `WeakE` satisfies its intended fixpoint equation. -/
theorem weakE_eq : WeakE O = Weak O fun v t =>
    ∃ (n : Nat) (I : List (Arrow n)) (e : Tm), v = .lam I e ∧ Closed v ∧ Side O (fun Γ s => WeakE O Γ e s) I t := by
  conv => lhs; unfold WeakE
  congr 1; funext v t; apply propext
  constructor
  · rintro ⟨n, I, e, rfl, c, s⟩
    refine ⟨n, I, e, rfl, c, ?_⟩
    simpa only [weakN_iff (O := O) (e := e) (Nat.lt_succ_self _), depth] using s
  · rintro ⟨n, I, e, rfl, c, s⟩
    refine ⟨n, I, e, rfl, c, ?_⟩
    simpa only [weakN_iff (O := O) (e := e) (Nat.lt_succ_self _), depth] using s

/-- The axioms of the enriched system. -/
def EAx (O : Type) (v : Tm) (t : Ty) : Prop :=
  ∃ (n : Nat) (I : List (Arrow n)) (e : Tm), v = .lam I e ∧ Closed v ∧
    Side O (fun Γ s => WeakE O Γ e s) I t
theorem weakE_iff : WeakE O Γ e t ↔ Weak O (EAx O) Γ e t := by
  conv => lhs; rw [weakE_eq]
  exact Iff.rfl
theorem lamAx_E : LamAx (EAx O) := fun _ _ ⟨n, I, e, h, c, _⟩ => ⟨c, n, I, e, h⟩

theorem WeakJ.toE (h : WeakJ O Γ e t) : WeakE O Γ e t :=
  weakE_iff.2 (h.change fun _ _ _ k => k.elim)

end CoreElixir
