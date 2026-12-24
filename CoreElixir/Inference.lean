import CoreElixir.Interfaces
import CoreElixir.StaticSafety
import CoreElixir.Faithful
/-!
# Inference (Section 5 and Remark "Inference")

λ(pᵢ gᵢ → eᵢ)ᵢ is λ^ε x. case x (pᵢ gᵢ → eᵢ)ᵢ, where the interface ε is `[]`. The judgment
`Infer Γ e e' t` is Γ ⊢ e : t with the rules (infer) and (infer⋆), and `e'` is the expression `e`
in which every abstraction without interface has the one that its rule infers. Since `e'` is a part
of the judgment, an abstraction has the same interface wherever the derivation types it: this is the
condition of the remark, and `nested` shows that it is needed.
-/
namespace CoreElixir

/-! ### The accepted types are static -/

/-- Semantically static: t⇑ ≤ t⇓. -/
def SSt (O : Type) (t : Ty) : Prop := ∀ d : D O, mem true t d → mem false t d

theorem SSt.eq {t : Ty} (h : SSt O t) (p q : Bool) (d : D O) : mem p t d ↔ mem q t d := by
  have : mem true t d ↔ mem false t d := ⟨h d, mem_le _ d⟩
  cases p <;> cases q <;> first | exact Iff.rfl | exact this | exact this.symm
theorem SSt.of {t : Ty} (h : ∀ p q (d : D O), mem p t d → mem q t d) : SSt O t := h true false
theorem Ty.Static.sst {t : Ty} (h : t.Static) : SSt O t := fun d m => by
  rwa [mem_static t h false true]
theorem Test.static : ∀ τ : Test, τ.ty.Static
  | .int | .bool | .atom | .func | .tupTop | .cst _ | .funN _ => trivial
  | .tup τs | .otup τs => fun i => (τs i).static
  | .or τ σ => ⟨τ.static, σ.static⟩
  | .neg τ => τ.static

section
variable {O : Type}
theorem SSt.and {t s : Ty} (h : SSt O t) (h' : SSt O s) : SSt O (.and t s) := fun d m =>
  mem_and.2 ⟨h d (mem_and.1 m).1, h' d (mem_and.1 m).2⟩
theorem SSt.diff {t s : Ty} (h : SSt O t) (h' : SSt O s) : SSt O (.diff t s) := fun d m =>
  mem_diff.2 ⟨h d (mem_diff.1 m).1, fun k => (mem_diff.1 m).2 ((h'.eq _ _ d).1 k)⟩
theorem SSt.bigOr {l : List Ty} (h : ∀ t ∈ l, SSt O t) : SSt O (.bigOr l) := fun d m => by
  obtain ⟨t, ht, m⟩ := mem_bigOr.1 m; exact mem_bigOr.2 ⟨t, ht, h t ht d m⟩
theorem SSt.up {t : Ty} : SSt O t.up := (static_mat _ _).sst
theorem SSt.top : SSt O .top := fun _ _ => mem_top

def ESt (O : Type) (Θ : List Ty) : Prop := ∀ t ∈ Θ, SSt O t

theorem ESt.get {Θ : List Ty} (h : ESt O Θ) (i : Nat) : SSt O (Θ[i]?.getD .top) := by
  cases e : Θ[i]? with
  | none => exact .top
  | some t => exact h t (List.mem_of_getElem? e)
theorem ESt.drop {Θ : List Ty} (h : ESt O Θ) (n : Nat) : ESt O (Θ.drop n) :=
  fun t m => h t (List.mem_of_mem_drop m)

theorem sst_acc : ∀ {p : Pat} {Θ : List Ty}, ESt O Θ → SSt O (acc p Θ)
  | .cst _, _, _ => Ty.Static.sst trivial
  | .var, _, h => h.get 0
  | .tup ps, _, h => fun d m => by
    simp only [acc, mem] at m ⊢
    obtain ⟨ds, rfl, m⟩ := m
    exact ⟨ds, rfl, fun i => sst_acc (h.drop _) _ (m i)⟩
  | .and _ _, _, h => .and (sst_acc h) (sst_acc (h.drop _))

theorem sst_envOf : ∀ {p : Pat} {t : Ty}, SSt O t → ESt O (envOf O p t)
  | .cst _, _, _ => fun _ m => by simp [envOf] at m
  | .var, t, h => fun s m => by simp only [envOf, List.mem_singleton] at m; exact m ▸ h
  | .tup ps, t, h => fun s m => by
    simp only [envOf, List.mem_flatMap] at m
    obtain ⟨i, _, m⟩ := m
    refine sst_envOf (p := ps i) (fun d m => ?_) s m
    rw [mem_projTy] at m ⊢
    obtain ⟨ds, e, m⟩ := m; exact ⟨ds, e, h _ m⟩
  | .and p q, t, h => fun s m => by
    simp only [envOf, List.mem_append] at m
    exact m.elim (sst_envOf h s) (sst_envOf h s)

theorem ESt.nil : ESt O [] := fun _ m => by cases m
theorem sst_tyEnv {p : Pat} {t : Ty} (h : SSt O t) : ESt O (tyEnv O t p) :=
  sst_envOf (h.and (sst_acc .nil))
theorem sst_updEnv {p : Pat} {Θ x} {t : Ty} (h : ESt O Θ) (ht : SSt O t) :
    ESt O (updEnv O p Θ x t) := by
  refine sst_tyEnv (sst_acc fun s m => ?_)
  rcases List.mem_or_eq_of_mem_set m with m | rfl
  · exact h s m
  · exact (h.get x).and ht

/-- All the environments of a result are static. -/
def GRes.St (O : Type) : GRes → Prop
  | .omega => True
  | .ok Φ _ S => ESt O Φ ∧ ∀ x ∈ S, ESt O x.1

theorem GRes.St.succ {R : GRes} (h : R.St O) : ∀ x ∈ R.succ, ESt O x.1 := by
  cases R with
  | omega => intro x m; cases m
  | ok => exact h.2

theorem GA.static {p : Pat} {Γ g R} (h : GA O p Γ g R) : ESt O Γ → R.St O := by
  have one : ∀ {Δ : List Ty} {c : Bool}, ESt O Δ → ∀ x ∈ [(Δ, c)], ESt O x.1 :=
    fun h x m => by obtain rfl := List.mem_singleton.1 m; exact h
  have sing : ∀ {Φ Δ : List Ty} {b c}, GRes.St O (.ok Φ b [(Δ, c)]) → ESt O Δ :=
    fun h => h.2 _ (List.mem_singleton.2 rfl)
  induction h with
  | true_ => exact fun h => ⟨h, one h⟩
  | false_ => exact fun h => ⟨h, fun _ m => by cases m⟩
  | @var _ _ _ τ => exact fun h => ⟨h, one (sst_updEnv h τ.static.sst)⟩
  | size _ _ _ ih1 ih2 => intro h; exact ⟨sing (ih1 h), (ih2 (sing (ih1 h))).2⟩
  | proj _ _ _ _ ih1 ih2 => intro h; exact ⟨sing (ih1 h), (ih2 (sing (ih1 h))).2⟩
  | eq1 _ _ _ ih | eq2 _ _ _ ih | neq1 _ _ _ ih | neq2 _ _ _ ih => exact ih
  | lt | ltMaybe => exact fun h => ⟨h, one h⟩
  | @and g₁ Φ b g₂ Γ S R _ _ _ ih1 ih2 =>
    intro h
    refine ⟨(ih1 h).1, fun x m => ?_⟩
    obtain ⟨i, _, m⟩ := List.mem_flatMap.1 m
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 m
    exact (ih2 i ((ih1 h).2 _ (List.get_mem S i))).succ y hy
  | or _ _ e _ ih1 ih2 =>
    intro h
    have h1 := ih1 h
    refine ⟨h1.1, fun x m => ?_⟩
    rcases List.mem_append.1 m with m | m
    · exact h1.2 x m
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 m
      refine (ih2 ?_).succ y hy
      rw [e]
      refine sst_tyEnv ((sst_acc h1.1).diff (.bigOr fun t m => ?_))
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 m; exact .up
  | projA _ _ ih1 ih2 | eqA _ _ _ ih1 ih2 | ltA _ _ ih1 ih2 =>
    intro h; have := sing (ih2 (sing (ih1 h))); exact ⟨this, one this⟩
  | sizeA _ _ ih => intro h; have := sing (ih h); exact ⟨this, one this⟩
  | approx => exact fun h => ⟨h, one h⟩
  | orF _ _ ih1 ih2 =>
    intro h
    have := ih2 (ih1 h).1
    revert this
    cases ‹GRes› with
    | omega => exact id
    | ok =>
      intro k; refine ⟨k.1, fun x m => ?_⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 m; exact k.2 y hy
  | andF _ _ ih => exact ih
  | ltFalse => exact fun h => ⟨h, fun _ m => by cases m⟩
  | _ => intro _; trivial

theorem Accepted.static {t : Ty} {p g A} (h : Accepted O t p g A) (ht : SSt O t) :
    ∀ x ∈ A, SSt O x.1 := by
  intro x m
  cases h with
  | accept _ h =>
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 m
    exact .and .up (sst_acc ((h.static (sst_tyEnv ht)).2 y hy))
  | fail => obtain rfl := List.mem_singleton.1 m; exact fun _ m => (mem_bot m).elim

/-- "the domains t_ij are static", when the initial type is. -/
theorem SeqAcc.static {n : Nat} {t : Ty} {p : Fin n → Pat} {g A} (h : SeqAcc O t p g A)
    (ht : SSt O t) : ∀ i, ∀ x ∈ A i, SSt O x.1 := by
  have : ∀ k, SSt O (resid t A k) := by
    intro k
    induction k with
    | zero => exact ht
    | succ k ih =>
      simp only [resid]; split
      · next l =>
        refine ih.diff (.bigOr fun s m => ?_)
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 m
        exact (h ⟨k, l⟩).static ih x (List.mem_filter.1 hx).1
      · exact ih
  exact fun i => (h i).static (this i.val)

/-- If the initial type is empty, so are the accepted types, for every derivation. -/
theorem Accepted.empty {t : Ty} {p g A} (h : Accepted O t p g A) (ht : Sub O t .bot) :
    ∀ x ∈ A, Sub O x.1 .bot := by
  intro x m
  cases h with
  | accept =>
    obtain ⟨y, _, rfl⟩ := List.mem_map.1 m
    intro q d m
    have := (mem_and.1 m).1
    rw [Ty.up, mem_mat] at this
    exact (mem_bot (ht true d this)).elim
  | fail => obtain rfl := List.mem_singleton.1 m; exact .refl

theorem SeqAcc.empty {n : Nat} {t : Ty} {p : Fin n → Pat} {g A} (h : SeqAcc O t p g A)
    (ht : Sub O t .bot) : ∀ i, ∀ x ∈ A i, Sub O x.1 .bot := by
  have : ∀ k, Sub O (resid t A k) .bot := by
    intro k
    induction k with
    | zero => exact ht
    | succ k ih =>
      simp only [resid]; split
      · exact fun q d m => ih q d (mem_diff.1 m).1
      · exact ih
  exact fun i => (h i).empty (this i.val)

/-! ### Interfaces of the rules -/

/-- Interface of an abstraction with one parameter, given as a list of pairs. -/
def arrows1 (L : List (Ty × Ty)) : List (Arrow 1) := L.map fun x => (fun _ => x.1, x.2)
/-- An empty family is replaced by {𝟘 → 𝟘}. -/
def orBot : List (Ty × Ty) → List (Ty × Ty)
  | [] => [(.bot, .bot)]
  | L => L
/-- ⋁ᵢⱼ tᵢⱼ -/
def doms (L : List (Ty × Ty)) : Ty := .bigOr (L.map (·.1))

/-- The first components of `L` are the accepted types; the empty ones may be omitted. -/
def Family (O : Type) {n : Nat} (A : Fin n → List (Ty × Bool)) (L : List (Ty × Ty)) : Prop :=
  (∀ x ∈ L, ∃ i, ∃ y ∈ A i, x.1 = y.1) ∧
    ∀ i, ∀ y ∈ A i, ¬ Sub O y.1 .bot → ∃ x ∈ L, x.1 = y.1

/-- case x (pᵢ gᵢ → eᵢ)ᵢ, for the parameter x -/
abbrev body {n : Nat} (p : Fin n → Pat) (g : Fin n → Guard) (es : Fin n → Tm) : Tm :=
  .gcase (.var 0) p g es

theorem forall_fin1 {P : Fin 1 → Prop} : (∀ i, P i) ↔ P 0 :=
  ⟨fun h => h 0, fun h i => by rw [Fin.fin_one_eq_zero i]; exact h⟩

theorem mem_arrows1 {L : List (Ty × Ty)} {p : Bool} {d : D O} : mem p (.arrs (arrows1 L)) d ↔
    ∃ R, d = .fn 1 R ∧ ∀ r ∈ R, ∀ x ∈ L, inp (mem (!p) x.1) (r.1 0) → out (mem p x.2) r.2 := by
  simp only [mem_arrs, arrows1, List.forall_mem_map, forall_fin1]; exact Iff.rfl

/-- Rule (case⋆) gives type ? to every case expression typed by (case), (case_ω) or (case⋆). -/
theorem gcase_dyn {om : Bool} {n : Nat} {e : Tm} {p : Fin n → Pat} {g : Fin n → Guard}
    {es : Fin n → Tm} {Γ t} (h : Typing O true om Γ (.gcase e p g es) t) :
    Typing O true om Γ (.gcase e p g es) .dyn := by
  generalize he : Tm.gcase e p g es = e0 at h
  induction h with
  | gcase h a b k =>
    refine .sub (.gcaseStar rfl h a b fun d m => ?_) .and_left
    have := mem_le _ _ (k false d m)
    simp only [unionAll, mem_bigOr, List.mem_map, sureTy, possTy] at this ⊢
    obtain ⟨_, ⟨i, hi, rfl⟩, m⟩ := this
    obtain ⟨_, m1, m⟩ := mem_bigOr.1 m
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 m1
    exact ⟨_, ⟨i, hi, rfl⟩, mem_bigOr.2 ⟨_, List.mem_map_of_mem (List.mem_filter.1 hx).1, m⟩⟩
  | gcaseOm _ h a b k => exact .sub (.gcaseStar rfl h a b fun d m => mem_le _ _ (k false d m)) .and_left
  | gcaseStar _ h a b k => exact .sub (.gcaseStar rfl h a b k) .and_left
  | sub _ _ ih => exact ih he
  | _ => cases he

/-- "No accepted type": the premise of (λ) for {𝟘 → 𝟘}. -/
theorem body_bot {dyn om : Bool} {n : Nat} {p : Fin n → Pat} {g : Fin n → Guard}
    {es : Fin n → Tm} {Γ} : Typing O dyn om (.bot :: Γ) (body p g es) .bot := by
  obtain ⟨A, h⟩ := SeqAcc.exist O .bot p g
  exact .gcase (.var rfl) h (fun i x m k => absurd (h.empty .refl i x m) k)
    fun q d m => (mem_bot m).elim

theorem family_static {n : Nat} {t : Ty} {p : Fin n → Pat} {g A L} (h : SeqAcc O t p g A)
    (ht : SSt O t) (f : Family O A L) : ∀ x ∈ L, SSt O x.1 := fun x hx => by
  obtain ⟨i, y, hy, e⟩ := f.1 x hx; rw [e]; exact h.static ht i y hy

theorem separated_sst {L : List (Ty × Ty)} (h : ∀ x ∈ L, SSt O x.1) :
    Separated O (arrows1 L) := by
  rintro x hx y _ ⟨ds, ⟨m1, m2⟩, _⟩
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
  exact m2 fun i => h z hz _ (m1 i)

theorem orBot_sub {L : List (Ty × Ty)} : Sub O (.arrs (arrows1 (orBot L))) (.arrs (arrows1 L)) := by
  cases L with
  | nil =>
    intro q d m
    obtain ⟨R, e, _⟩ := mem_arrs.1 m; rw [arrows1, List.map_nil, Ty.arrs, mem]; exact ⟨R, e⟩
  | cons => exact .refl

theorem forall_orBot {P : Ty × Ty → Prop} {L} (h : ∀ x ∈ L, P x) (h0 : P (.bot, .bot)) :
    ∀ x ∈ orBot L, P x := by
  cases L with
  | nil => simpa only [orBot, List.forall_mem_singleton] using h0
  | cons => exact h

theorem arrows1_orBot {L : List (Ty × Ty)} : arrows1 (orBot L) ≠ [] := by
  cases L <;> simp [orBot, arrows1]

/-- Rule (λ) for a list of arrows with static domains whose premises hold for the body. -/
theorem lam_family {dyn om : Bool} {n : Nat} {p : Fin n → Pat} {g : Fin n → Guard}
    {es : Fin n → Tm} {Γ} {L : List (Ty × Ty)} (h : ∀ x ∈ L, SSt O x.1)
    (k : ∀ x ∈ L, Typing O dyn om (x.1 :: Γ) (body p g es) x.2) :
    Typing O dyn om Γ (.lam (arrows1 (orBot L)) (body p g es)) (.arrs (arrows1 (orBot L))) := by
  refine .lam arrows1_orBot ?_ (separated_sst (forall_orBot h fun _ m => (mem_bot m).elim))
  simp only [arrows1, List.forall_mem_map]
  exact forall_orBot (P := fun x => Typing O dyn om (x.1 :: Γ) (body p g es) x.2) k body_bot

/-- Rule (λ?), without condition on the domains. -/
theorem lam_family_up {om : Bool} {n : Nat} {p : Fin n → Pat} {g : Fin n → Guard}
    {es : Fin n → Tm} {Γ} {L : List (Ty × Ty)}
    (k : ∀ x ∈ L, Typing O true om (x.1 :: Γ) (body p g es) x.2) :
    Typing O true om Γ (.lam (arrows1 (orBot L)) (body p g es)) (arrsUp (arrows1 L)) := by
  refine .sub (.lamDyn rfl arrows1_orBot ?_) (t := arrsUp (arrows1 (orBot L))) ?_
  · simp only [arrows1, List.forall_mem_map]
    exact forall_orBot (P := fun x => Typing O true om (x.1 :: Γ) (body p g es) x.2) k body_bot
  · cases L with
    | nil =>
      intro q d m
      obtain ⟨R, e, _⟩ := mem_arrs.1 m
      rw [arrows1, List.map_nil, arrsUp, List.map_nil, Ty.arrs, mem]; exact ⟨R, e⟩
    | cons => exact .refl

/-- The interface of (infer⋆): it also contains tᵢⱼ → ? for all i, j. -/
def withDyn (L : List (Ty × Ty)) : List (Ty × Ty) := L ++ L.map fun x => (x.1, .dyn)

/-- ⋀(tᵢⱼ → t'ᵢⱼ) ∧ ⋀(tᵢⱼ → ?) ≤ ⋀(tᵢⱼ → t'ᵢⱼ) ∧ (⋁tᵢⱼ → ?), and 𝟘 → 𝟘 ≤ 𝟘 → ?. -/
theorem withDyn_sub {L : List (Ty × Ty)} : Sub O (.arrs (arrows1 (orBot (withDyn L))))
    (.and (.arrs (arrows1 L)) (.arr1 (doms L) .dyn)) := fun q d m => by
  have m' := orBot_sub q d m
  obtain ⟨R, rfl, k⟩ := mem_arrows1.1 m
  obtain ⟨_, e, k'⟩ := mem_arrows1.1 m'; cases e
  refine mem_and.2 ⟨mem_arrows1.2 ⟨R, rfl, fun r hr x hx =>
    k' r hr x (List.mem_append.2 (.inl hx))⟩, ?_⟩
  rw [mem_arr1]
  refine ⟨R, rfl, fun r hr i => ?_⟩
  cases L with
  | nil =>
    refine out_mono (fun _ m => (mem_bot m).elim) _ (k r hr (.bot, .bot) List.mem_cons_self ?_)
    simpa only [doms, List.map_nil, Ty.bigOr] using i
  | cons a L =>
    have k' : ∀ x ∈ a :: L, inp (mem (!q) x.1) (r.1 0) → out (mem q .dyn) r.2 := fun x hx =>
      k' r hr (x.1, .dyn) (List.mem_append.2 (.inr (List.mem_map.2 ⟨x, hx, rfl⟩)))
    cases hi : r.1 0 with
    | inl => exact k' a List.mem_cons_self (by rw [hi]; trivial)
    | inr e =>
      rw [hi] at i
      obtain ⟨_, m1, m⟩ := mem_bigOr.1 i
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 m1
      exact k' x hx (by rw [hi]; exact m)

/-! ### Typing with inference -/

/-- `Infer O dyn om Γ e e' t`: Γ ⊢ e : t, where `e'` is `e` with the inferred interfaces. The rules
are those of `Typing`, then those of Section 5. The rules do not type unreachable branches, so
only their erasures are related. The type `t₀` is 𝟙, or the domain given by the programmer. -/
inductive Infer (O : Type) (dyn om : Bool) : List Ty → Tm → Tm → Ty → Prop
  | cst : Infer O dyn om Γ (.cst c) (.cst c) (.cst c)
  | var : Γ[i]? = some t → Infer O dyn om Γ (.var i) (.var i) t
  | tup {n : Nat} {es es' : Fin n → Tm} {ts : Fin n → Ty} :
      (∀ i, Infer O dyn om Γ (es i) (es' i) (ts i)) → Infer O dyn om Γ (.tup es) (.tup es') (.tup ts)
  | lam {n : Nat} {I : List (Arrow n)} : I ≠ [] →
      (∀ x ∈ I, Infer O dyn om (List.ofFn x.1 ++ Γ) e e' x.2) → Separated O I →
      Infer O dyn om Γ (.lam I e) (.lam I e') (.arrs I)
  | app {n : Nat} {as as' : Fin n → Tm} {ts : Fin n → Ty} : Infer O dyn om Γ f f' (.arr ts s) →
      (∀ i, Infer O dyn om Γ (as i) (as' i) (ts i)) → (∀ i, (ts i).Static) →
      Infer O dyn om Γ (.app f as) (.app f' as') s
  | case {n : Nat} {τ : Fin n → Test} {es es' : Fin n → Tm} : Infer O dyn om Γ e e' t →
      (∀ i, strip (es i) = strip (es' i)) →
      (∀ i, ¬ Sub O (region t τ i) .bot → Infer O dyn om Γ (es i) (es' i) s) → Sub O t (tests τ) →
      Infer O dyn om Γ (.case e τ es) (.case e' τ es') s
  | proj {n : Nat} {ts : Fin (n + 1) → Ty} (K : List (Fin (n + 1))) :
      Infer O dyn om Γ i i' (indices K) → Infer O dyn om Γ e e' (.otup ts) →
      Infer O dyn om Γ (.proj i e) (.proj i' e') (.bigOr (K.map ts))
  | add : Infer O dyn om Γ a a' .int → Infer O dyn om Γ b b' .int →
      Infer O dyn om Γ (.add a b) (.add a' b') .int
  | size : Infer O dyn om Γ e e' .tupTop → Infer O dyn om Γ (.size e) (.size e') .int
  | gcase {n : Nat} {p : Fin n → Pat} {g : Fin n → Guard} {es es' : Fin n → Tm}
      {B : Fin n → List (Ty × Bool)} : Infer O dyn om Γ e e' t → SeqAcc O t p g B →
      (∀ i, strip (es i) = strip (es' i)) →
      (∀ i, ∀ x ∈ B i, ¬ Sub O x.1 .bot →
        Infer O dyn om (tyEnv O x.1 (p i) ++ Γ) (es i) (es' i) s) →
      Sub O t (unionAll fun i => sureTy (B i)) →
      Infer O dyn om Γ (.gcase e p g es) (.gcase e' p g es') s
  | sub : Infer O dyn om Γ e e' t → Sub O t s → Infer O dyn om Γ e e' s
  | gcaseOm {n : Nat} {p : Fin n → Pat} {g : Fin n → Guard} {es es' : Fin n → Tm}
      {B : Fin n → List (Ty × Bool)} : om = true → Infer O dyn om Γ e e' t → SeqAcc O t p g B →
      (∀ i, strip (es i) = strip (es' i)) →
      (∀ i, ∀ x ∈ B i, ¬ Sub O x.1 .bot →
        Infer O dyn om (tyEnv O x.1 (p i) ++ Γ) (es i) (es' i) s) →
      Sub O t (unionAll fun i => possTy (B i)) →
      Infer O dyn om Γ (.gcase e p g es) (.gcase e' p g es') s
  | projOm {n : Nat} {ts : Fin (n + 1) → Ty} : om = true → Infer O dyn om Γ i i' .int →
      Infer O dyn om Γ e e' (.tup ts) → Infer O dyn om Γ (.proj i e) (.proj i' e') (unionAll ts)
  | projTopOm : om = true → Infer O dyn om Γ i i' .int → Infer O dyn om Γ e e' .tupTop →
      Infer O dyn om Γ (.proj i e) (.proj i' e') .top
  | lamDyn {n : Nat} {I : List (Arrow n)} : dyn = true → I ≠ [] →
      (∀ x ∈ I, Infer O dyn om (List.ofFn x.1 ++ Γ) e e' x.2) →
      Infer O dyn om Γ (.lam I e) (.lam I e') (arrsUp I)
  /-- The abstraction may have an inferred interface. The weak system types the result. -/
  | lamStar {I I' : List (Arrow 1)} : dyn = true →
      Infer O dyn om Γ (.lam I e) (.lam I' e') (.arr1 t s) → WeakJ O (.dyn :: Γ) e' (.and s .dyn) →
      Infer O dyn om Γ (.lam I e) (.lam I' e') (.sarr t s)
  | appDyn {n : Nat} {as as' : Fin n → Tm} {ss : Fin n → Ty} : dyn = true →
      Infer O dyn om Γ f f' t → (∀ i, Infer O dyn om Γ (as i) (as' i) (ss i)) →
      Consist O t (.arr ss .top) → Infer O dyn om Γ (.app f as) (.app f' as') .dyn
  | appStar {as as' : Fin 1 → Tm} : dyn = true → Infer O dyn om Γ f f' (.sarr t s) →
      (∀ i, Infer O dyn om Γ (as i) (as' i) u) → Consist O u t →
      Infer O dyn om Γ (.app f as) (.app f' as') (.and s .dyn)
  | projDyn : dyn = true → Infer O dyn om Γ e e' t → Infer O dyn om Γ i i' s →
      Consist O t .tupTop → Consist O s .int → Infer O dyn om Γ (.proj i e) (.proj i' e') .dyn
  | projStar {n : Nat} {ts : Fin (n + 1) → Ty} : dyn = true → Infer O dyn om Γ e e' (.tup ts) →
      Infer O dyn om Γ i i' s → Consist O s .int →
      Infer O dyn om Γ (.proj i e) (.proj i' e') (.and (unionAll ts) .dyn)
  | caseStar {n : Nat} {τ : Fin n → Test} {es es' : Fin n → Tm} : dyn = true →
      Infer O dyn om Γ e e' t → (∀ i, strip (es i) = strip (es' i)) →
      (∀ i, ¬ Sub O (region t τ i) .bot → Infer O dyn om Γ (es i) (es' i) s) →
      Consist O t (tests τ) → Infer O dyn om Γ (.case e τ es) (.case e' τ es') (.and s .dyn)
  | addStar : dyn = true → Infer O dyn om Γ a a' t → Infer O dyn om Γ b b' s →
      Consist O t .int → Consist O s .int → Infer O dyn om Γ (.add a b) (.add a' b') (.and .int .dyn)
  | sizeStar : dyn = true → Infer O dyn om Γ e e' t → Consist O t .tupTop →
      Infer O dyn om Γ (.size e) (.size e') (.and .int .dyn)
  | gcaseStar {n : Nat} {p : Fin n → Pat} {g : Fin n → Guard} {es es' : Fin n → Tm}
      {B : Fin n → List (Ty × Bool)} : dyn = true → Infer O dyn om Γ e e' t → SeqAcc O t p g B →
      (∀ i, strip (es i) = strip (es' i)) →
      (∀ i, ∀ x ∈ B i, ¬ Sub O x.1 .bot →
        Infer O dyn om (tyEnv O x.1 (p i) ++ Γ) (es i) (es' i) s) →
      Consist O t (unionAll fun i => possTy (B i)) →
      Infer O dyn om Γ (.gcase e p g es) (.gcase e' p g es') (.and .dyn s)
  -- Section 5
  /-- Rule (infer) -/
  | infer {n : Nat} {p : Fin n → Pat} {g : Fin n → Guard} {es es' : Fin n → Tm}
      {B : Fin n → List (Ty × Bool)} (L : List (Ty × Ty)) : t₀.Static → SeqAcc O t₀ p g B →
      Family O B L → (∀ i, strip (es i) = strip (es' i)) →
      (∀ x ∈ L, Infer O dyn om (x.1 :: Γ) (body p g es) (body p g es') x.2) →
      Infer O dyn om Γ (.lam (n := 1) [] (body p g es)) (.lam (arrows1 (orBot L)) (body p g es'))
        (.arrs (arrows1 L))
  /-- Rule (infer⋆) -/
  | inferStar {n : Nat} {p : Fin n → Pat} {g : Fin n → Guard} {es es' : Fin n → Tm}
      {B : Fin n → List (Ty × Bool)} (L : List (Ty × Ty)) : dyn = true → t₀.Static →
      SeqAcc O t₀ p g B → Family O B L → (∀ i, strip (es i) = strip (es' i)) →
      (∀ x ∈ L, Infer O dyn om (x.1 :: Γ) (body p g es) (body p g es') x.2) →
      Infer O dyn om Γ (.lam (n := 1) [] (body p g es))
        (.lam (arrows1 (orBot (withDyn L))) (body p g es'))
        (.and (.arrs (arrows1 L)) (.arr1 (doms L) .dyn))
  /-- Rule (infer) for a given domain that contains ?: the domains of the conclusion are tᵢⱼ⇑. -/
  | inferDyn {n : Nat} {p : Fin n → Pat} {g : Fin n → Guard} {es es' : Fin n → Tm}
      {B : Fin n → List (Ty × Bool)} (L : List (Ty × Ty)) : dyn = true →
      SeqAcc O t₀ p g B → Family O B L → (∀ i, strip (es i) = strip (es' i)) →
      (∀ x ∈ L, Infer O dyn om (x.1 :: Γ) (body p g es) (body p g es') x.2) →
      Infer O dyn om Γ (.lam (n := 1) [] (body p g es)) (.lam (arrows1 (orBot L)) (body p g es'))
        (arrsUp (arrows1 L))

/-- **Inference is sound (1)**: with the inferred interfaces, the expression has the same type by
the rules of Sections 2 and 3. -/
theorem Infer.typing {dyn om : Bool} {Γ e e' t} (h : Infer O dyn om Γ e e' t) :
    Typing O dyn om Γ e' t := by
  induction h with
  | cst => exact .cst
  | var h => exact .var h
  | tup _ ih => exact .tup ih
  | lam h _ s ih => exact .lam h ih s
  | app _ _ s ih1 ih2 => exact .app ih1 ih2 s
  | case _ _ _ s ih1 ih2 => exact .case ih1 ih2 s
  | proj K _ _ ih1 ih2 => exact .proj K ih1 ih2
  | add _ _ ih1 ih2 => exact .add ih1 ih2
  | size _ ih => exact .size ih
  | gcase _ a _ _ s ih1 ih2 => exact .gcase ih1 a ih2 s
  | sub _ s ih => exact .sub ih s
  | gcaseOm w _ a _ _ s ih1 ih2 => exact .gcaseOm w ih1 a ih2 s
  | projOm w _ _ ih1 ih2 => exact .projOm w ih1 ih2
  | projTopOm w _ _ ih1 ih2 => exact .projTopOm w ih1 ih2
  | lamDyn w h _ ih => exact .lamDyn w h ih
  | lamStar w _ k ih => exact .lamStar w ih k
  | appDyn w _ _ c ih1 ih2 => exact .appDyn w ih1 ih2 c
  | appStar w _ _ c ih1 ih2 => exact .appStar w ih1 ih2 c
  | projDyn w _ _ c c' ih1 ih2 => exact .projDyn w ih1 ih2 c c'
  | projStar w _ _ c ih1 ih2 => exact .projStar w ih1 ih2 c
  | caseStar w _ _ _ c ih1 ih2 => exact .caseStar w ih1 ih2 c
  | addStar w _ _ c c' ih1 ih2 => exact .addStar w ih1 ih2 c c'
  | sizeStar w _ c ih => exact .sizeStar w ih c
  | gcaseStar w _ a _ _ c ih1 ih2 => exact .gcaseStar w ih1 a ih2 c
  | infer L s a f _ _ ih => exact .sub (lam_family (family_static a s.sst f) ih) orBot_sub
  | inferStar L w s a f _ _ ih =>
    subst w
    have st := family_static a s.sst f
    refine .sub (lam_family (L := withDyn L) (fun x hx => ?_) fun x hx => ?_) withDyn_sub
    · rcases List.mem_append.1 hx with h | h
      · exact st x h
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h; exact st y hy
    · rcases List.mem_append.1 hx with h | h
      · exact ih x h
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h; exact gcase_dyn (ih y hy)
  | inferDyn L w _ _ _ _ ih => subst w; exact lam_family_up ih

/-- The interfaces are the only difference between `e` and `e'`. -/
theorem Infer.strip {dyn om : Bool} {Γ e e' t} (h : Infer O dyn om Γ e e' t) :
    strip e = strip e' := by
  induction h with
  | cst | var => rfl
  | tup _ ih => simp only [CoreElixir.strip, ih]
  | @lam _ _ _ _ I h _ _ ih | @lamDyn _ _ _ _ I _ h _ ih =>
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil I h
    simp only [CoreElixir.strip, ih x hx]
  | app _ _ _ ih1 ih2 | appDyn _ _ _ _ ih1 ih2 | appStar _ _ _ _ ih1 ih2 =>
    simp only [CoreElixir.strip, ih1, ih2]
  | case _ s _ _ ih1 _ | gcase _ _ s _ _ ih1 _ | gcaseOm _ _ _ s _ _ ih1 _
  | caseStar _ _ s _ _ ih1 _ | gcaseStar _ _ _ s _ _ ih1 _ => simp only [CoreElixir.strip, ih1, s]
  | proj _ _ _ ih1 ih2 | add _ _ ih1 ih2 | projOm _ _ _ ih1 ih2 | projTopOm _ _ _ ih1 ih2
  | projDyn _ _ _ _ _ ih1 ih2 | projStar _ _ _ _ ih1 ih2 | addStar _ _ _ _ _ ih1 ih2 =>
    simp only [CoreElixir.strip, ih1, ih2]
  | size _ ih | sizeStar _ _ _ ih => simp only [CoreElixir.strip, ih]
  | sub _ _ ih => exact ih
  | lamStar _ _ _ ih => exact ih
  | infer _ _ _ _ s _ _ | inferStar _ _ _ _ _ s _ _ | inferDyn _ _ _ _ s _ _ =>
    simp only [CoreElixir.strip, s]

/-- Conversely, the rules of Section 5 are an extension. -/
theorem Typing.infer {dyn om : Bool} {Γ e t} (h : Typing O dyn om Γ e t) :
    Infer O dyn om Γ e e t := by
  induction h with
  | cst => exact .cst
  | var h => exact .var h
  | tup _ ih => exact .tup ih
  | lam h _ s ih => exact .lam h ih s
  | app _ _ s ih1 ih2 => exact .app ih1 ih2 s
  | case _ _ s ih1 ih2 => exact .case ih1 (fun _ => rfl) ih2 s
  | proj K _ _ ih1 ih2 => exact .proj K ih1 ih2
  | add _ _ ih1 ih2 => exact .add ih1 ih2
  | size _ ih => exact .size ih
  | gcase _ a _ s ih1 ih2 => exact .gcase ih1 a (fun _ => rfl) ih2 s
  | sub _ s ih => exact .sub ih s
  | gcaseOm w _ a _ s ih1 ih2 => exact .gcaseOm w ih1 a (fun _ => rfl) ih2 s
  | projOm w _ _ ih1 ih2 => exact .projOm w ih1 ih2
  | projTopOm w _ _ ih1 ih2 => exact .projTopOm w ih1 ih2
  | lamDyn w h _ ih => exact .lamDyn w h ih
  | lamStar w _ k ih => exact .lamStar w ih k
  | appDyn w _ _ c ih1 ih2 => exact .appDyn w ih1 ih2 c
  | appStar w _ _ c ih1 ih2 => exact .appStar w ih1 ih2 c
  | projDyn w _ _ c c' ih1 ih2 => exact .projDyn w ih1 ih2 c c'
  | projStar w _ _ c ih1 ih2 => exact .projStar w ih1 ih2 c
  | caseStar w _ _ c ih1 ih2 => exact .caseStar w ih1 (fun _ => rfl) ih2 c
  | addStar w _ _ c c' ih1 ih2 => exact .addStar w ih1 ih2 c c'
  | sizeStar w _ c ih => exact .sizeStar w ih c
  | gcaseStar w _ a _ c ih1 ih2 => exact .gcaseStar w ih1 a (fun _ => rfl) ih2 c

/-! ### Soundness -/

/-- The value `v` is, up to interfaces, a value that satisfies `P`. -/
def UpTo (P : Tm → Prop) (v : Tm) : Prop := ∃ v', CoreElixir.strip v' = CoreElixir.strip v ∧ P v'

/-- **Inference is sound (2)**: the outcome of `e` is that of `e'`. -/
theorem Infer.outcome {dyn om : Bool} {e e' t r} (h : Infer O dyn om [] e e' t) (c : Closed e)
    (k : Has e' r) : ∃ r', Has e r' ∧ r'.strip = r.strip := by
  obtain ⟨r', k', _⟩ := CoreElixir.outcome c
  exact ⟨r', k', k'.interfaces h.strip k⟩

theorem Infer.closed {dyn om : Bool} {e e' t} (h : Infer O dyn om [] e e' t) (c : Closed e) :
    Closed e' := closedAt_strip.1 (h.strip ▸ closedAt_strip.2 c)

theorem Infer.value {dyn om : Bool} {e e' t v} (h : Infer O dyn om [] e e' t) (c : Closed e)
    (s : Steps e' v) (hv : IsVal v) :
    ∃ w, Steps e w ∧ IsVal w ∧ CoreElixir.strip v = CoreElixir.strip w := by
  obtain ⟨r, k, q⟩ := h.outcome c (r := .value v) ⟨s, hv⟩
  cases r with
  | value w => exact ⟨w, k.1, k.2, by simpa only [Outcome.strip, Outcome.value.injEq] using q.symm⟩
  | failure | divergence => cases q
theorem Infer.failure {dyn om : Bool} {e e' t e'' ω} (h : Infer O dyn om [] e e' t) (c : Closed e)
    (s : Steps e' e'') (k : Err e'' ω) : ∃ e'', Steps e e'' ∧ Err e'' ω := by
  obtain ⟨r, k, q⟩ := h.outcome c (r := .failure ω) ⟨_, s, k⟩
  cases r with
  | failure => cases q; exact k
  | value | divergence => cases q
theorem Infer.diverges {dyn om : Bool} {e e' t} (h : Infer O dyn om [] e e' t) (c : Closed e)
    (k : Diverges e') : Diverges e := by
  obtain ⟨r, k, q⟩ := h.outcome c (r := .divergence) k
  cases r with
  | divergence => exact k
  | value | failure => cases q

/-- Theorem 2.3 with rule (infer), and ⊢s in place of ⊢g. -/
theorem infer_static_soundness {e e' t} (c : Closed e) (h : Infer O false false [] e e' t) :
    (∃ v, Steps e v ∧ IsVal v ∧ UpTo (ValTy O false · t) v) ∨ Diverges e := by
  rcases static_soundness (h.closed c) h.typing with ⟨v, s, hv, k⟩ | k
  · obtain ⟨w, s, hw, q⟩ := h.value c s hv; exact .inl ⟨w, s, hw, v, q, k⟩
  · exact .inr (h.diverges c k)

/-- The theorem with ω-rules. -/
theorem infer_omega_soundness {e e' t} (c : Closed e) (h : Infer O false true [] e e' t) :
    Diverges e ∨ (∃ v, Steps e v ∧ IsVal v ∧ UpTo (ValTy O true · t) v) ∨
      ∃ e', Steps e e' ∧ (Err e' .outOfRange ∨ Err e' .caseClause) := by
  rcases guard_omega_soundness (h.closed c) h.typing with k | ⟨v, s, hv, k⟩ | ⟨_, s, k | k⟩
  · exact .inl (h.diverges c k)
  · obtain ⟨w, s, hw, q⟩ := h.value c s hv; exact .inr (.inl ⟨w, s, hw, v, q, k⟩)
  · obtain ⟨x, s, k⟩ := h.failure c s k; exact .inr (.inr ⟨x, s, .inl k⟩)
  · obtain ⟨x, s, k⟩ := h.failure c s k; exact .inr (.inr ⟨x, s, .inr k⟩)

/-- Theorem 2.5 with rules (infer) and (infer⋆). -/
theorem infer_gradual_soundness {e e' t} (c : Closed e) (h : Infer O true true [] e e' t) :
    Diverges e ∨ (∃ e' ω, Steps e e' ∧ Err e' ω) ∨ ∃ v, Steps e v ∧ IsVal v ∧
      UpTo (fun v' => WeakE O [] v' t ∧ ∀ s, WeakJ O [] v' s → ¬ Sub O (.and s t) .bot) v := by
  have c' := h.closed c
  rcases weak_soundness c' h.typing.toWeak with k | ⟨_, ω, s, k⟩ | ⟨v, s, hv, _, k⟩
  · exact .inl (h.diverges c k)
  · obtain ⟨x, s, k⟩ := h.failure c s k; exact .inr (.inl ⟨x, ω, s, k⟩)
  · obtain ⟨w, sw, hw, q⟩ := h.value c s hv
    have := gradual_soundness_outcome c' h.typing (r := .value v) ⟨s, hv⟩
    exact .inr (.inr ⟨w, sw, hw, v, q, k, this⟩)

/-! ### One interface per abstraction -/

/-- y ? int or y ? bool -/
def gIB : Guard := .or (.isOf (.var 0) .int) (.isOf (.var 0) .bool)

/-- The analysis of λ(y when gIB → e) under a type included in int or in bool is exact. -/
theorem gIB_exact {T : Ty} (h : Sub O T .int ∨ Sub O T .bool) :
    ∃ A : Fin 1 → List (Ty × Bool), SeqAcc O T (fun _ => .var) (fun _ => gIB) A ∧
      Sub O T (unionAll fun i => sureTy (A i)) ∧ ∀ i, ∀ x ∈ A i, Sub O x.1 T.up := by
  have env : ∀ q (d : D O), mem q T d → mem q (.and T.up (acc .var (tyEnv O T .var))) d := by
    intro q d m
    have : mem q T.up d := by
      rw [Ty.up, mem_mat]; cases q
      · exact mem_le _ _ m
      · exact m
    simpa [acc, tyEnv, envOf, this] using m
  have var : ∀ {s : Ty}, Sub O T s → AType O (tyEnv O T .var) (.var 0) s := fun k =>
    .sub (.var rfl) (.trans .and_left k)
  obtain ⟨L, a, k, up⟩ : ∃ L, Accepted O T .var gIB L ∧ Sub O T (sureTy L) ∧
      ∀ x ∈ L, Sub O x.1 T.up := by
    rcases h with h | h
    · refine ⟨_, .accept (by simp) (.or (by simp) (.true_ (var h)) rfl .approx), ?_, ?_⟩
      · intro q d m
        exact mem_bigOr.2 ⟨_, List.mem_map_of_mem (List.mem_filter.2 ⟨List.mem_cons_self, rfl⟩),
          env q d m⟩
      · intro x hx; obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx; exact .and_left
    · have dis : Equiv O (.and .bool .int) .bot := by
        refine ⟨fun q d m => ?_, fun q d m => (mem_bot m).elim⟩
        rw [mem_and] at m; simp only [mem] at m
        obtain ⟨⟨c, rfl, b⟩, n, e⟩ := m; cases e; cases b
      refine ⟨_, .accept (by simp) (.orF (.false_ (τ := .int) (var h) dis)
        (.true_ (τ := .bool) (var h))), ?_, ?_⟩
      · intro q d m
        exact mem_bigOr.2 ⟨_, List.mem_map_of_mem (List.mem_filter.2 ⟨List.mem_cons_self, rfl⟩),
          env q d m⟩
      · intro x hx; obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx; exact .and_left
  refine ⟨fun _ => L, fun i => by rw [Fin.fin_one_eq_zero i]; exact a, ?_, fun _ => up⟩
  exact fun q d m => mem_bigOr.2 ⟨_, List.mem_map_of_mem (List.mem_finRange 0), k q d m⟩

/-- λ(z → y), under the parameter x and the variable y of the pattern -/
def inner (I : List (Arrow 1)) (y : Tm) : Tm :=
  .lam I (body (n := 1) (fun _ => .var) (fun _ => .isOf (.var 0) topT) fun _ => y)
/-- λ(y when y ? int or y ? bool → λ(z → y)), with the interfaces J and I -/
def nested (J I : List (Arrow 1)) : Tm :=
  .lam J (body (n := 1) (fun _ => .var) (fun _ => gIB) fun _ => inner I (.var 2))
/-- (int → (𝟙 → int)) ∧ (bool → (𝟙 → bool)) -/
def nestedTy : Ty := .and (.arr1 .int (.arr1 .top .int)) (.arr1 .bool (.arr1 .top .bool))

/-- The inner abstraction has type 𝟙 → t for y : t, with the interface {𝟙 → t}. -/
theorem inner_typed {Γ : List Ty} {t : Ty} :
    StaticJ O (t :: Γ) (inner [(fun _ => .top, t)] (.var 2)) (.arr1 .top t) := by
  refine .sub (t := .arrs (arrows1 [(.top, t)]))
    (.lam (by simp) ?_ separated_one) fun q d m => ?_
  · simp only [List.forall_mem_singleton]
    refine .gcase (t := .top)
      (B := fun _ => [(.and Ty.top.up (acc .var (tyEnv O .top .var)), true)]) (.var rfl)
      (fun i => ?_) (fun i x _ _ => .var rfl) fun q d _ => ?_
    · obtain rfl := Fin.fin_one_eq_zero i
      refine .accept (S := [(_, true)]) (by simp) (.true_ (.sub (.var rfl) fun q d _ => ?_))
      simp only [topT, Test.ty, mem_or, mem]; exact Classical.em _
    · simp only [unionAll, mem_bigOr, List.mem_map]
      exact ⟨_, ⟨0, List.mem_finRange 0, rfl⟩, by simp [sureTy, acc, tyEnv, envOf, Ty.up, mem_mat]⟩
  · obtain ⟨R, rfl, k⟩ := mem_arrows1.1 m
    rw [mem_arr1]; exact ⟨R, rfl, fun r hr => k r hr _ List.mem_cons_self⟩

/-- The premise of (infer) for the accepted types int and bool of the outer abstraction (more
generally, for T ≤ t), with the interface {𝟙 → t} of the inner one. -/
theorem nested_premise {T t : Ty} {Γ : List Ty} (ht : t = .int ∨ t = .bool) (h : Sub O T t) :
    StaticJ O (T :: Γ) (body (n := 1) (fun _ => .var) (fun _ => gIB)
      fun _ => inner [(fun _ => .top, t)] (.var 2)) (.arr1 .top t) := by
  have hs : t.Static := by rcases ht with rfl | rfl <;> trivial
  obtain ⟨A, a, k, up⟩ := gIB_exact (T := T) (by
    rcases ht with rfl | rfl
    · exact .inl h
    · exact .inr h)
  refine .gcase (.var rfl) a (fun i x hx _ => ?_) k
  -- in the branch, y has a type s ≤ t, and the inner abstraction has type 𝟙 → t
  refine .sub (t := .arrs (arrows1 [(.top, t)])) (.lam (by simp) ?_ separated_one) fun q d m => ?_
  · simp only [List.forall_mem_singleton]
    obtain ⟨B, b⟩ := (⟨fun _ => [(.and Ty.top.up (acc .var (tyEnv O .top .var)), true)], rfl⟩ :
      ∃ B : Fin 1 → List (Ty × Bool), B = fun _ => _)
    refine .gcase (t := .top) (B := B) (.var rfl) (fun i => ?_) (fun i y _ _ => ?_) fun q d _ => ?_
    · subst b
      obtain rfl := Fin.fin_one_eq_zero i
      refine .accept (S := [(_, true)]) (by simp) (.true_ (.sub (.var rfl) fun q d _ => ?_))
      simp only [topT, Test.ty, mem_or, mem]; exact Classical.em _
    · refine .sub (.var rfl) fun q d m => ?_
      have := up _ x hx q d (mem_and.1 m).1
      rw [Ty.up, mem_mat] at this
      rw [mem_static t hs q true]; exact h true d this
    · subst b
      simp only [unionAll, mem_bigOr, List.mem_map]
      exact ⟨_, ⟨0, List.mem_finRange 0, rfl⟩, by simp [sureTy, acc, tyEnv, envOf, Ty.up, mem_mat]⟩
  · obtain ⟨R, rfl, k⟩ := mem_arrows1.1 m
    rw [mem_arr1]; exact ⟨R, rfl, fun r hr => k r hr _ List.mem_cons_self⟩

/-- `nested J I` applied to c returns the inner abstraction, with the same interface I. -/
theorem nested_app {J I : List (Arrow 1)} {c : Cst} (hc : Test.int.Has (.cst c) ∨ Test.bool.Has (.cst c)) :
    Has (.app (n := 1) (nested J I) fun _ => .cst c) (.value (inner I (.cst c))) := by
  refine ⟨.head (.beta fun _ => .cst) (.head (.gmatch (σ := [.cst c]) 0 .cst ⟨rfl, ?_⟩
    fun i h => absurd h (Nat.not_lt_zero i)) .refl), .lam⟩
  have at_ : ∀ {b} {τ : Test}, (b = true ↔ τ.Has (.cst c)) → GEval [.cst c] (.isOf (.var 0) τ) b :=
    fun h => .isOf (.var rfl) h
  rcases hc with h | h
  · exact .orT (at_ (by simp [h]))
  · by_cases k : Test.int.Has (.cst c)
    · exact .orT (at_ (by simp [k]))
    · exact .orF (at_ (b := false) (by simp [k])) (at_ (by simp [h]))

/-- A typing of `inner I c` gives the type of every arrow of I that applies to 0 the value c. -/
theorem inner_result {om : Bool} {I : List (Arrow 1)} {c : Cst} {t : Ty}
    (h : ValTy O om (inner I (.cst c)) (.arr1 .top t)) :
    Sub O (.arrs I) (.arr1 .top t) ∧
      ∀ x ∈ I, mem (O := O) false (x.1 0) (.cst (.int 0)) → mem (O := O) true x.2 (.cst c) := by
  obtain ⟨m, e, h⟩ := h
  cases m <;> simp only [erase, inner, reduceCtorEq] at e
  case lam n m J b =>
  injection e with e1 e2 e3
  subst e1; obtain rfl := eq_of_heq e2
  obtain ⟨hb, _, hle⟩ := canon_arr h
  refine ⟨hle, fun x hx m0 => ?_⟩
  -- the body for the argument 0 has type x.2, and it reduces to c
  have sb : SE O om [] (msubsts 0 (List.ofFn fun _ : Fin 1 => .cst (.int 0)) b) x.2 :=
    SE.substsFn (fun _ => trivial) (fun i => .sub .cst fun q d m => by
      rw [Fin.fin_one_eq_zero i]
      simp only [mem] at m; subst m
      cases q
      · exact m0
      · exact mem_le _ _ m0) (hb x hx)
  have er : erase (msubsts 0 (List.ofFn fun _ : Fin 1 => .cst (.int 0)) b) =
      .gcase (n := 1) (.cst (.int 0)) (fun _ => .var) (fun _ => .isOf (.var 0) topT)
        fun _ => .cst c := by rw [erase_msubsts, e3]; rfl
  have st : Step (.gcase (n := 1) (.cst (.int 0)) (fun _ => .var) (fun _ => .isOf (.var 0) topT)
      fun _ => .cst c) (.cst c) :=
    .gmatch (σ := [.cst (.int 0)]) 0 .cst ⟨rfl, .isOf (.var rfl) (by simp [has_topT])⟩
      fun i h => absurd h (Nat.not_lt_zero i)
  obtain ⟨m', k, e'⟩ := lift_step _ (er ▸ st)
  have sc := static_preservation sb rfl (by rw [er]; exact ⟨trivial, fun _ => ⟨Nat.one_pos, trivial⟩⟩) k
  cases m' <;> simp only [erase, reduceCtorEq] at e'
  cases e'
  obtain ⟨g, hg, hl⟩ := SGen.complete sc rfl .cst
  cases hg
  exact hl true _ (by simp only [mem])

/-- No pair of interfaces gives `nested` the type nestedTy, although its premises in (infer) hold
(`nested_premise`), with a different interface of the inner abstraction for each accepted type. -/
theorem nested_untypable {om : Bool} (J I : List (Arrow 1)) :
    ¬ Typing O false om [] (nested J I) nestedTy := by
  intro h
  have cl : Closed (nested J I) := by
    simp [nested, inner, gIB, ClosedAt, Guard.Scoped, GAtom.Scoped, Pat.vars]
  have key : ∀ {c : Cst} {t : Ty}, (Test.int.Has (.cst c) ∨ Test.bool.Has (.cst c)) →
      Sub O nestedTy (.arr1 t (.arr1 .top t)) → t.Static → Sub O (.cst c) t →
      ValTy O om (inner I (.cst c)) (.arr1 .top t) := by
    intro c t hc hs st ht
    have k := nested_app (J := J) (I := I) hc
    have hT : Typing O false om [] (.app (nested J I) fun _ => .cst c) (.arr1 .top t) :=
      .app (ts := fun _ => t) (.sub h hs) (fun _ => .sub .cst ht) fun _ => st
    rcases static_safety (e := .app (nested J I) fun _ => .cst c) ⟨cl, fun _ => trivial⟩ hT with
      l | ⟨_, e', ω, s, l, _⟩ | ⟨v, s, hv, l⟩
    · cases k.unique (r' := .divergence) l
    · cases k.unique (r' := .failure ω) ⟨e', s, l⟩
    · have := k.unique (r' := .value v) ⟨s, hv⟩
      rw [Outcome.value.injEq] at this; exact this ▸ l
  have h1 := inner_result (key (c := .int 3) (t := .int) (.inl ⟨_, rfl⟩) .and_left trivial
    fun q d m => by simp only [mem] at m ⊢; exact ⟨_, m⟩)
  have h2 := inner_result (key (c := .atom "true") (t := .bool) (.inr ⟨_, rfl, .inl rfl⟩) .and_right
    trivial fun q d m => by simp only [mem] at m ⊢; exact ⟨_, m, .inl rfl⟩)
  have := single_arr (p := true) (h2.1 true) (d0 := fun _ => .cst (.int 0)) (fun _ => mem_top)
    (some (.cst (.int 3))) fun x hx m => h1.2 x hx (m 0)
  simp only [out, mem] at this
  obtain ⟨c, e, b⟩ := this; cases e; exact b

end

end CoreElixir
