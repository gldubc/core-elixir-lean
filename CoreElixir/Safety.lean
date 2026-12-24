import CoreElixir.Generators
/-!
# Subject reduction and gradual soundness (Appendix "Safety of the Gradual System")
-/
namespace CoreElixir
variable {O : Type}

/-- The body of the β case. `d0 i` is a point of a generator of the argument i that decides the
domains of the interface: the premises usable for the body are those whose domains have `d0`. -/
theorem beta_body {n : Nat} {I : List (Arrow n)} {e t} {vs : Fin n → Tm} {K : List (Ty × Ty)}
    (c : Closed (.lam I e)) (cv : ∀ i, Closed (vs i))
    {g : Fin n → Ty} (hg : ∀ i, Gen O (vs i) (g i))
    {d0 : Fin n → D O} (hd0 : ∀ i, mem true (g i) (d0 i))
    (hdec : ∀ i, ∀ s ∈ I.map (fun x => x.1 i),
      (∀ d : D O, mem true (g i) d → mem true s d) ∨ ∀ d : D O, mem true (g i) d → ¬ mem true s d)
    (hK : ∀ k ∈ K, Str O (Bd O e) I k.1 k.2)
    (h : ∀ δ : D O, (∀ x ∈ Io (Bd O e) I, (∀ i, mem true (x.1 i) (d0 i)) → mem true x.2 δ) →
      (∀ k ∈ K, mem true k.2 δ) → mem true t δ) :
    Weak O (EAx O) [] (substs 0 (List.ofFn vs) e) t := by
  classical
  have cl : Closed (substs 0 (List.ofFn vs) e) :=
    closed_substs (fun v hv => by obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hv; exact cv i)
      (by rw [List.length_ofFn]; exact c)
  have hv := fun i => (hg i).sound (cv i)
  let M := ((Io (Bd O e) I).filter fun x => decide (∀ i, mem true (x.1 i) (d0 i))).map Prod.snd ++
    K.map Prod.snd
  have hM : ∀ s ∈ M, Weak O (EAx O) [] (substs 0 (List.ofFn vs) e) s := by
    intro s hs
    rcases List.mem_append.1 hs with hs | hs
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hs
      obtain ⟨hx, hm⟩ := List.mem_filter.1 hx
      have hm : ∀ i, mem true (x.1 i) (d0 i) := of_decide_eq_true hm
      obtain ⟨hb, hI⟩ := Io_spec hx
      refine Weak.substsFn lamAx_E cv (fun i => .sub (hv i) ((hg i).sub ?_)) (weakE_iff.1 hb)
      exact (hdec i (x.1 i) (List.mem_map.2 ⟨x, hI, rfl⟩)).resolve_right
        fun k => k (d0 i) (hd0 i) (hm i)
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hs
      cases hK k hk with
      | mk _ h1 _ _ _ _ hb =>
        subst h1
        exact .sub (Weak.substsFn lamAx_E (ts := fun _ => .dyn) cv (fun i => (hv i).dyn lamAx_E)
          (weakE_iff.1 hb)) .and_left
  refine .sub ((Weak.bigAnd (Weak.total (Γ := []) cl) hM).andDyn lamAx_E) (.of_dyn fun δ m => ?_)
  rw [mem_bigAnd] at m
  refine h δ (fun x hx hm => m _ ?_) fun k hk => m _ ?_
  · exact List.mem_append.2 (.inl (List.mem_map_of_mem (List.mem_filter.2 ⟨hx, decide_eq_true hm⟩)))
  · exact List.mem_append.2 (.inr (List.mem_map_of_mem hk))

/-- The one-pair relation {(d0, δ)} belongs to the positive part of a generator. -/
theorem single_Lk {B} {n : Nat} {I : List (Arrow n)} {K : List (Ty × Ty)} {d0 : Fin n → D O} {δ : D O}
    (hK : ∀ k ∈ K, Str O B I k.1 k.2)
    (h1 : ∀ x ∈ Io B I, (∀ i, mem true (x.1 i) (d0 i)) → mem true x.2 δ)
    (h2 : ∀ k ∈ K, mem true k.2 δ) : Lk O B I K (.fn n [(pt d0, some δ)]) :=
  (Lk_iff fun k hk => (hK k hk).one).2 ⟨_, rfl, fun r hr => by
    obtain rfl := List.mem_singleton.1 hr
    exact ⟨fun x hx k => h1 x hx fun i => by simpa only [pt_val, inp] using k i,
      fun k hk => ⟨fun _ => h2 k hk, .inr (h2 k hk)⟩⟩⟩

/-- A generator of an argument that decides the domains of an interface. -/
theorem arg_gen {v t} (h : Weak O (EAx O) [] v t) (hv : IsVal v) (c : Closed v) (l : List Ty) :
    ∃ g, Gen O v g ∧ (∀ d : D O, mem true g d → mem true t d) ∧ ∀ s ∈ l,
      (∀ d : D O, mem true g d → mem true s d) ∨ ∀ d : D O, mem true g d → ¬ mem true s d := by
  obtain ⟨ga, ha, hla⟩ := Gen.complete h hv c
  obtain ⟨gd, hd, hdec⟩ := decide_list (O := O) hv l
  obtain ⟨g, hg, hsub⟩ := ha.dir hd
  exact ⟨g, hg, fun d m => hla d (hsub d m).1, fun s hs =>
    (hdec s hs).imp (fun k d m => k d (hsub d m).2) (fun k d m => k d (hsub d m).2)⟩

theorem Gen.tup_inv {n : Nat} {vs : Fin n → Tm} {t : Ty} (h : Weak O (EAx O) [] (.tup vs) t)
    (hv : IsVal (.tup vs)) (c : Closed (.tup vs)) :
    ∃ gs : Fin n → Ty, (∀ i, Gen O (vs i) (gs i)) ∧
      ∀ ds : Fin n → D O, (∀ i, mem true (gs i) (ds i)) → mem true t (.tup ds) := by
  obtain ⟨g, hg, hle⟩ := Gen.complete h hv c
  cases hg with
  | tup k => exact ⟨_, k, fun ds m => hle _ (mem_and.2 ⟨by rw [mem]; exact ⟨ds, rfl, m⟩, by simp⟩)⟩

/-- Points of all components, with a chosen one at position `j`. -/
theorem Gen.points {n : Nat} {vs : Fin n → Tm} {gs : Fin n → Ty} (h : ∀ i, Gen O (vs i) (gs i))
    (j : Fin n) {d : D O} (m : mem true (gs j) d) :
    ∃ ds : Fin n → D O, ds j = d ∧ ∀ i, mem true (gs i) (ds i) := by
  refine ⟨upd (fun i => Classical.choose (h i).ne) j d, by simp [upd], fun i => ?_⟩
  simp only [upd]; split
  · next e => subst e; exact m
  · exact Classical.choose_spec (h i).ne

theorem Gen.pv {v g} (h : Gen O v g) : ∀ {d : D O}, mem true g d → PV v d := by
  induction h with
  | cst => intro d m; simp only [mem_and, mem] at m; obtain ⟨rfl, _⟩ := m; exact .cst
  | lam K N _ hN =>
    intro d m
    obtain ⟨R, rfl, _⟩ := mem_arrsUp.1 ((mem_lamGen hN).1 m).1.1; exact .lam
  | tup _ ih =>
    intro d m; simp only [mem_and, mem] at m
    obtain ⟨⟨ds, rfl, m⟩, _⟩ := m; exact .tup fun i => ih i (m i)

/-- The points of a generator, for the lemmas of the guard analysis. -/
def Gen.pts {v g} (h : Gen O v g) : Pts O v where
  P q d := q = true ∧ mem true g d
  ne := let ⟨d, m⟩ := h.ne; ⟨true, d, rfl, m⟩
  pv _ _ k := h.pv k.2

/-- Lemma "Patterns" (6): a captured value has a generator whose points are captured from points
of the generator of the matched value. -/
theorem Gen.capture : ∀ {p : Pat} {v σ g}, Gen O v g → p.Match v σ →
    ∀ {k : Nat} {w}, σ[k]? = some w → ∃ h, Gen O w h ∧ ∀ y : D O, mem true h y →
      ∃ d δ, mem true g d ∧ p.DMatch d δ ∧ δ[k]? = some y
  | .cst _, _, _, _, _, hm, _, _, e => by obtain ⟨_, rfl⟩ := hm; simp at e
  | .var, _, _, g, hg, hm, k, _, e => by
    simp only [Pat.Match] at hm; subst hm
    cases k with
    | zero => simp at e; subst e; exact ⟨g, hg, fun y m => ⟨y, [y], m, rfl, rfl⟩⟩
    | succ => simp at e
  | .tup ps, _, _, _, hg, hm, K, _, e => by
    have full := hm
    obtain ⟨vs, σs, rfl, h, rfl⟩ := hm
    have hK := lt_of_get e
    rw [full.length] at hK
    obtain ⟨i, k, hk, rfl⟩ := fin_cov hK
    rw [fin_get (fun i => (h i).length) i hk] at e
    have hg' := hg
    cases hg with
    | @tup _ _ gs hgs =>
      obtain ⟨t, ht, H⟩ := Gen.capture (hgs i) (h i) e
      refine ⟨t, ht, fun y my => ?_⟩
      obtain ⟨d, δ, md, hd, ey⟩ := H y my
      obtain ⟨ds, rfl, hds⟩ := Gen.points hgs i md
      have mt : mem true (.and (.tup gs) .dyn) (.tup ds) :=
        mem_and.2 ⟨by rw [mem]; exact ⟨ds, rfl, hds⟩, by simp⟩
      obtain ⟨δ', hδ', _⟩ := full.point (hg'.pv mt)
      refine ⟨_, δ', mt, hδ', ?_⟩
      obtain ⟨ds', δs, e', hδs, rfl⟩ := hδ'
      cases e'
      rw [fin_get (fun i => (hδs i).length) i hk, (hδs i).det hd]; exact ey
  | .and p r, _, _, _, hg, hm, k, _, e => by
    have full := hm
    obtain ⟨σ₁, σ₂, h1, h2, rfl⟩ := hm
    by_cases l : k < σ₁.length
    · rw [List.getElem?_append_left l] at e
      obtain ⟨t, ht, H⟩ := Gen.capture hg h1 e
      refine ⟨t, ht, fun y my => ?_⟩
      obtain ⟨d, δ, md, hd, ey⟩ := H y my
      obtain ⟨δ₂, hd2, _⟩ := h2.point (hg.pv md)
      exact ⟨d, _, md, ⟨_, _, hd, hd2, rfl⟩, by
        rw [List.getElem?_append_left (lt_of_get ey)]; exact ey⟩
    · rw [List.getElem?_append_right (by omega)] at e
      obtain ⟨t, ht, H⟩ := Gen.capture hg h2 e
      refine ⟨t, ht, fun y my => ?_⟩
      obtain ⟨d, δ, md, hd, ey⟩ := H y my
      obtain ⟨δ₁, hd1, _⟩ := h1.point (hg.pv md)
      refine ⟨d, _, md, ⟨_, _, hd1, hd, rfl⟩, ?_⟩
      have e1 : δ₁.length = σ₁.length := by rw [hd1.length, h1.length]
      rw [List.getElem?_append_right (by omega), e1]; exact ey

/-- Lemma "Subject Reduction" for the enriched weak system. -/
theorem subject_reduction (h : Weak O (EAx O) Γ e t) : Γ = [] → Closed e →
    ∀ {e'}, Step e e' → Weak O (EAx O) [] e' t := by
  induction h with
  | cst | lam | lamDyn | lamStar => intro _ _ e' s; cases s
  | var => intro _ _ e' s; cases s
  | unit => intro _ _ e' s; cases s with | tup i => exact i.elim0
  | ax h => intro _ _ e' s; obtain ⟨n, I, e, rfl, _⟩ := h; cases s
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
  | @app Γ f s n as ts h1 h2 st ih1 ih2 =>
    intro g c e' r; subst g
    cases r with
    | appL r => exact .app (ih1 rfl c.1 r) h2 st
    | appR i _ _ r =>
      refine .app h1 (fun j => ?_) st
      simp only [upd]; split
      · next e => subst e; exact ih2 _ rfl (c.2 _) r
      · exact h2 j
    | @beta e _ I _ va =>
      obtain ⟨gf, hf, hle⟩ := Gen.complete h1 .lam c.1
      obtain ⟨g, hg⟩ := Classical.axiomOfChoice
        fun i => arg_gen (h2 i) (va i) (c.2 i) (I.map fun x => x.1 i)
      obtain ⟨d0, hd0⟩ := Classical.axiomOfChoice fun i => (hg i).1.ne
      cases hf with
      | lam K N hK hN =>
        have hl := lam_le atomic_arr hK hN hle
        refine beta_body c.1 c.2 (fun i => (hg i).1) hd0 (fun i => (hg i).2.2) hK fun δ k1 k2 => ?_
        have := hl _ (single_Lk hK k1 k2)
        rw [mem] at this
        obtain ⟨R, e, k⟩ := this; cases e
        refine k (pt d0, some δ) (by simp) fun i => ?_
        simp only [pt_val, inp]
        rw [mem_static (ts i) (st i) (!true) true]; exact (hg i).2.1 _ (hd0 i)
  | appDyn h1 h2 ih1 ih2 =>
    intro g c e' r; subst g
    cases r with
    | appL r => exact .appDyn (ih1 rfl c.1 r) h2
    | appR i _ _ r =>
      refine .appDyn h1 fun j => ?_
      simp only [upd]; split
      · next e => subst e; exact ih2 _ rfl (c.2 _) r
      · exact h2 j
    | beta va => exact (Weak.total (Γ := []) ((Step.beta va).closed c)).dyn lamAx_E
  | @appStar Γ f t s as h1 h2 ih1 ih2 =>
    intro g c e' r; subst g
    cases r with
    | appL r => exact .appStar (ih1 rfl c.1 r) h2
    | appR i _ _ r =>
      refine .appStar h1 fun j => ?_
      simp only [upd]; split
      · next e => subst e; exact ih2 _ rfl (c.2 _) r
      · exact h2 j
    | @beta e _ I _ va =>
      obtain ⟨gf, hf, hle⟩ := Gen.complete h1 .lam c.1
      obtain ⟨g, hg⟩ := Classical.axiomOfChoice
        fun i => arg_gen (h2 i) (va i) (c.2 i) (I.map fun x => x.1 i)
      obtain ⟨d0, hd0⟩ := Classical.axiomOfChoice fun i => (hg i).1.ne
      cases hf with
      | lam K N hK hN =>
        have hl := lam_le atomic_sarr hK hN hle
        refine (beta_body c.1 c.2 (fun i => (hg i).1) hd0 (fun i => (hg i).2.2) hK
          fun δ k1 k2 => ?_).andDyn lamAx_E
        have := hl _ (single_Lk hK k1 k2)
        rw [mem] at this
        obtain ⟨R, e, k⟩ := this; cases e
        have := (k (pt d0, some δ) (by simp)).2
        simpa [out] using this
  | @proj Γ e i n ts K h1 h2 ih1 ih2 =>
    intro g c e' r; subst g
    cases r with
    | projL r => exact .proj K h1 (ih2 rfl c.1 r)
    | projR _ r => exact .proj K (ih1 rfl c.2 r) h2
    | projTup j v =>
      obtain ⟨gi, hi, hli⟩ := Gen.complete h2 .cst c.1
      obtain ⟨d, hd⟩ := hi.ne
      have hj : ∃ k ∈ K, k.val = j.val := by
        have m := hli d hd
        cases hi
        simp only [mem_and, mem] at hd
        obtain ⟨rfl, _⟩ := hd
        simp only [indices, mem_bigOr, List.mem_map] at m
        obtain ⟨_, ⟨k, hk, rfl⟩, m⟩ := m
        simp only [mem, D.cst.injEq, Cst.int.injEq] at m
        exact ⟨k, hk, by omega⟩
      obtain ⟨k, hk, hkj⟩ := hj
      obtain ⟨gs, hgs, hle⟩ := Gen.tup_inv h1 v c.2
      refine .sub ((hgs j).sound (c.2 j)) ((hgs j).sub fun d m => ?_)
      obtain ⟨ds, rfl, hds⟩ := Gen.points hgs j m
      have := hle ds hds
      rw [mem] at this
      obtain ⟨n', ds', l, e, H⟩ := this; cases e
      refine mem_bigOr.2 ⟨_, List.mem_map_of_mem hk, ?_⟩
      have e : k.castLE l = j := Fin.ext hkj
      simpa [e] using H k
  | @projInt Γ e i n ts h1 h2 ih1 ih2 =>
    intro g c e' r; subst g
    cases r with
    | projL r => exact .projInt h1 (ih2 rfl c.1 r)
    | projR _ r => exact .projInt (ih1 rfl c.2 r) h2
    | projTup j v =>
      obtain ⟨gs, hgs, hle⟩ := Gen.tup_inv h1 v c.2
      refine .sub ((hgs j).sound (c.2 j)) ((hgs j).sub fun d m => ?_)
      obtain ⟨ds, rfl, hds⟩ := Gen.points hgs j m
      have := hle ds hds
      rw [mem] at this
      obtain ⟨ds', e, H⟩ := this; cases e
      exact mem_bigOr.2 ⟨_, List.mem_map_of_mem (List.mem_finRange j), H j⟩
  | projTop h1 h2 ih1 ih2 =>
    intro g c e' r; subst g
    cases r with
    | projL r => exact .projTop h1 (ih2 rfl c.1 r)
    | projR _ r => exact .projTop (ih1 rfl c.2 r) h2
    | projTup j v => exact (Weak.total (Γ := []) (c.2 j)).dyn lamAx_E
  | @case Γ e t s n τ es h1 h2 ih1 ih2 =>
    intro g c e' r; subst g
    cases r with
    | case r => exact .case (ih1 rfl c.1 r) h2
    | match_ j v hj hi =>
      refine (h2 j fun k => ?_).andDyn lamAx_E
      obtain ⟨g, hg, hle⟩ := Gen.complete h1 v c.1
      obtain ⟨d, hd⟩ := hg.ne
      refine mem_bot (k true d ?_)
      simp only [region, mem_diff, mem_and, mem_bigOr, List.mem_map]
      refine ⟨⟨hle d hd, (Gen.test _ _ hg hd).1 hj⟩, ?_⟩
      rintro ⟨_, ⟨i, hii, rfl⟩, m⟩
      have hlt : i < j := by simpa using (List.mem_filter.1 hii).2
      exact hi i hlt ((Gen.test _ _ hg hd).2 m)
  | add h1 h2 ih1 ih2 =>
    intro g c e' r; subst g
    cases r with
    | addL r => exact .add (ih1 rfl c.1 r) h2
    | addR _ r => exact .add h1 (ih2 rfl c.2 r)
    | plus => 
      refine .sub .cst fun p d m => ?_
      simp only [mem_and, mem] at m ⊢
      exact ⟨⟨_, m.1⟩, m.2⟩

  | size h ih =>
    intro g c e' r; subst g
    cases r with
    | size r => exact .size (ih rfl c r)
    | sizeTup =>
      refine .sub .cst fun p d m => ?_
      simp only [mem_and, mem] at m ⊢
      exact ⟨⟨_, m.1⟩, m.2⟩
  | @gcase Γ e t s n p gs es B h1 b h2 ih1 ih2 =>
    intro g c e' r; subst g
    cases r with
    | gcase r => exact .gcase (ih1 rfl c.1 r) b h2
    | gmatch j v h hi =>
      obtain ⟨g, hg, hle⟩ := Gen.complete h1 v c.1
      obtain ⟨x, hx, mx⟩ := b.necessary v (F := hg.pts) (fun q d k => k.1 ▸ hle d k.2) h hi
      obtain ⟨d, hd⟩ := hg.ne
      refine (Weak.substs lamAx_E (Δ := []) (ts := tyEnv O x.1 (p j))
        (by rw [h.1.length, tyEnv_length]) (h.1.closed c.1) (fun i w s hw hs => ?_)
        (by simpa using h2 j x hx fun k => mem_bot (k _ d (mx true d ⟨rfl, hd⟩)))).andDyn lamAx_E
      obtain ⟨t', ht, H⟩ := hg.capture h.1 hw
      refine .sub (ht.sound (h.1.closed c.1 w (List.mem_of_getElem? hw))) (ht.sub fun y my => ?_)
      obtain ⟨d, δ, md, hd, ey⟩ := H y my
      have := (mem_tyEnv (by rw [← tyEnv_length (O := O) (t := x.1)]; exact lt_of_get hs)).2
        ⟨d, δ, mx true d ⟨rfl, md⟩, hd, ey⟩
      rwa [hs] at this

/-! ### From the gradual to the weak system -/

theorem arrsUp_le {n : Nat} {I : List (Arrow n)} : Sub O (arrsUp I) (.arrs I) := by
  intro p d m
  rw [mem_arrsUp] at m; rw [mem_arrs]
  obtain ⟨R, rfl, h⟩ := m
  refine ⟨R, rfl, fun r hr x hx k => h r hr x hx fun i => inp_mono (fun d m => ?_) _ (k i)⟩
  cases p
  · exact m
  · exact mem_le _ _ m

/-- Lemma "Gradual typing implies strong typing". -/
theorem Typing.toWeak {dyn om : Bool} (h : Typing O dyn om Γ e t) : WeakJ O Γ e t := by
  induction h with
  | cst => exact .sub .cst .and_left
  | var h => exact .sub (.var h) .and_left
  | tup _ ih => exact .tup ih
  | lam _ _ _ ih => exact .sub (.lam ih) arrsUp_le
  | app _ _ s ih1 ih2 => exact .app ih1 ih2 s
  | case _ _ _ ih1 ih2 => exact .sub (.case ih1 ih2) .and_left
  | proj K _ _ ih1 ih2 => exact .proj K ih2 ih1
  | add _ _ ih1 ih2 => exact .sub (.add ih1.top ih2.top) .and_left
  | sub _ s ih => exact .sub ih s
  | projOm _ _ _ ih1 ih2 => exact .projInt ih2 ih1.top
  | projTopOm _ _ _ ih1 ih2 => exact (Weak.projTop ih2.top ih1.top).top
  | lamDyn _ _ _ ih => exact .lam ih
  | lamStar _ _ hw ih => exact .lamStar ih hw
  | appDyn _ _ _ _ ih1 ih2 => exact .appDyn ih1.top fun i => (ih2 i).top
  | appStar _ _ _ _ ih1 ih2 => exact .appStar ih1 fun i => (ih2 i).top
  | projDyn _ _ _ _ _ ih1 ih2 => exact .projTop ih1.top ih2.top
  | projStar _ _ _ _ ih1 ih2 => exact .and (.projInt ih1 ih2.top) (.projTop ih1.top ih2.top)
  | caseStar _ _ _ _ ih1 ih2 => exact .case ih1 ih2
  | addStar _ _ _ _ _ ih1 ih2 => exact .add ih1.top ih2.top
  | size _ ih => exact .sub (.size ih.top) .and_left
  | sizeStar _ _ _ ih => exact .size ih.top
  | gcase _ b _ _ ih1 ih2 => exact .sub (.gcase ih1 b ih2) .and_left
  | gcaseOm _ _ b _ _ ih1 ih2 => exact .sub (.gcase ih1 b ih2) .and_left
  | gcaseStar _ _ b _ _ ih1 ih2 =>
    exact .sub (.gcase ih1 b ih2) fun p d m => mem_and.2 (mem_and.1 m).symm

/-! ### Soundness -/

/-- An expression diverges, or reduces to a stuck expression, along closed terms. -/
theorem trichotomy {P : Tm → Prop} (hP : ∀ e e', P e → Step e e' → P e')
    (hprog : ∀ e, P e → IsVal e ∨ (∃ e', Step e e') ∨ ∃ ω, Err e ω) {e : Tm} (h : P e) :
    Diverges e ∨ (∃ e' ω, Steps e e' ∧ Err e' ω) ∨ ∃ v, Steps e v ∧ IsVal v ∧ P v := by
  classical
  refine Classical.byContradiction fun hc => hc (.inl ?_)
  have ne := fun k => hc (.inr k)
  -- every reduct satisfying P, and reaching no normal form, reduces again
  let T := { e' : Tm // P e' ∧ ∀ e'', Steps e' e'' → ¬ IsVal e'' ∧ ∀ ω, ¬ Err e'' ω }
  have preserve : ∀ {e' e''}, Steps e' e'' → P e' → P e'' := by
    intro e' e'' s; induction s with
    | refl => exact id
    | head s _ ih => exact fun k => ih (hP _ _ k s)
  have start : T := ⟨e, h, fun e'' s =>
    ⟨fun v => ne (.inr ⟨e'', s, v, preserve s h⟩), fun ω k => ne (.inl ⟨e'', ω, s, k⟩)⟩⟩
  have next : ∀ x : T, ∃ y : T, Step x.1 y.1 := by
    intro ⟨e', p, k⟩
    have k0 := k e' .refl
    obtain ⟨e'', s⟩ := ((hprog e' p).resolve_left k0.1).resolve_right fun ⟨ω, h⟩ => k0.2 ω h
    exact ⟨⟨e'', hP _ _ p s, fun _ s' => k _ (.head s s')⟩, s⟩
  let s0 : T := ⟨e, h, fun e'' s =>
    ⟨fun v => ne (.inr ⟨e'', s, v, preserve s h⟩), fun ω k => ne (.inl ⟨e'', ω, s, k⟩)⟩⟩
  let f : Nat → T := fun n => Nat.rec s0 (fun _ x => Classical.choose (next x)) n
  exact ⟨fun n => (f n).1, rfl, fun n => Classical.choose_spec (next (f n))⟩

/-- Theorem "Gradual soundness" of the appendix, for ⊢w¬: the value has the type `t` in the
enriched weak system. -/
theorem weak_soundness_E {e t} (c : Closed e) (h : WeakE O [] e t) :
    Diverges e ∨ (∃ e' ω, Steps e e' ∧ Err e' ω) ∨
      ∃ v, Steps e v ∧ IsVal v ∧ Closed v ∧ WeakE O [] v t := by
  have := trichotomy (P := fun e => Closed e ∧ Weak O (EAx O) [] e t)
    (fun e e' p s => ⟨s.closed p.1, subject_reduction p.2 rfl p.1 s⟩)
    (fun e p => progress p.1) ⟨c, weakE_iff.1 h⟩
  simpa only [weakE_iff] using this

theorem weak_soundness {e t} (c : Closed e) (h : WeakJ O [] e t) :
    Diverges e ∨ (∃ e' ω, Steps e e' ∧ Err e' ω) ∨
      ∃ v, Steps e v ∧ IsVal v ∧ Closed v ∧ WeakE O [] v t := weak_soundness_E c h.toE

/-- **Theorem 2.5 (Gradual Soundness)**, as stated in Section 2, for both models. -/
theorem gradual_soundness {e t} (c : Closed e) (h : GradualJ O [] e t) :
    Diverges e ∨ (∃ e' ω, Steps e e' ∧ Err e' ω) ∨
      ∃ v, Steps e v ∧ IsVal v ∧ ∀ s, WeakJ O [] v s → ¬ Sub O (.and s t) .bot := by
  rcases weak_soundness c h.toWeak with h | h | ⟨v, st, hv, cv, hw⟩
  · exact .inl h
  · exact .inr (.inl h)
  · refine .inr (.inr ⟨v, st, hv, fun s hs k => ?_⟩)
    obtain ⟨g, hg, hle⟩ := Gen.complete (.and (weakE_iff.1 hs.toE) (weakE_iff.1 hw)) hv cv
    obtain ⟨d, hd⟩ := hg.ne
    exact mem_bot (k true d (hle d hd))

/-- The paper's constants, that is, tuples of constants included: values without λ. -/
def LamFree : Tm → Prop
  | .cst _ => True
  | .tup vs => ∀ i, LamFree (vs i)
  | _ => False

theorem Gen.soundJ {v g} (h : Gen O v g) : LamFree v → WeakJ O [] v g := by
  induction h with
  | cst => intro _; exact .cst
  | lam => intro k; exact k.elim
  | tup _ ih => intro k; exact (Weak.tup fun i => ih i (k i)).andDyn fun _ _ h => h.elim

/-- For a constant result, typability in ⊢w¬ is typability in ⊢w. -/
theorem lamFree_weakJ {v t} (hv : IsVal v) (c : Closed v) (l : LamFree v) :
    WeakE O [] v t ↔ WeakJ O [] v t := by
  refine ⟨fun h => ?_, WeakJ.toE⟩
  obtain ⟨g, hg, hle⟩ := Gen.complete (weakE_iff.1 h) hv c
  exact .sub (hg.soundJ l) (hg.sub hle)

end CoreElixir
