import CoreElixir.Safety
/-!
# Determinism of reduction, and safety of applications

Reduction is deterministic, so every closed expression has exactly one outcome. This gives the
two statements of the paper about the functions returned by gradually typed programs: the
paragraph after Theorem 2.5 (`gradual_functions`), and Corollary "app:cor:gradual-functions"
of the appendix (`weak_functions`).
-/
namespace CoreElixir
variable {O : Type}

/-! ### Values, steps and failures are exclusive -/

theorem IsVal.noStep (h : IsVal v) : ∀ {e}, ¬ Step v e := by
  induction h with
  | cst | lam => intro _ k; cases k
  | tup _ ih => intro _ k; cases k with | tup i _ k => exact ih i k

theorem IsVal.noErr (h : IsVal v) : ∀ {ω}, ¬ Err v ω := by
  induction h with
  | cst | lam => intro _ k; cases k
  | tup _ ih => intro _ k; cases k with | tup i _ k => exact ih i k

theorem Step.noErr (h : Step e e') : ∀ {ω}, ¬ Err e ω := by
  induction h with
  | beta va =>
    intro _ k
    cases k with
    | app _ _ hn => exact hn _ _ rfl
    | appL k => exact IsVal.lam.noErr k
    | appR i _ _ k => exact (va i).noErr k
  | projTup j v =>
    intro _ k
    cases k with
    | range _ _ hn => exact hn j rfl
    | notTuple _ _ hn => exact hn _ _ rfl
    | projL k => exact IsVal.cst.noErr k
    | projR _ k => exact v.noErr k
  | match_ j v hj _ =>
    intro _ k
    cases k with
    | match_ _ hn => exact hn j hj
    | case k => exact v.noErr k
  | plus =>
    intro _ k
    cases k with
    | plus _ _ hn => exact hn ⟨_, _, rfl, rfl⟩
    | addL k => exact IsVal.cst.noErr k
    | addR _ k => exact IsVal.cst.noErr k
  | appL s ih =>
    intro _ k
    cases k with
    | app v _ _ => exact v.noStep s
    | appL k => exact ih k
    | appR _ v _ _ => exact v.noStep s
  | appR i v hi s ih =>
    intro _ k
    cases k with
    | app _ v' _ => exact (v' i).noStep s
    | appL k => exact v.noErr k
    | appR j _ hj k =>
      rcases Nat.lt_trichotomy i.val j.val with l | l | l
      · exact (hj i l).noStep s
      · obtain rfl := Fin.ext l; exact ih k
      · exact (hi j l).noErr k
  | projL s ih =>
    intro _ k
    cases k with
    | range v _ _ | notTuple v _ _ | projR v _ => exact v.noStep s
    | projL k => exact ih k
  | projR v s ih =>
    intro _ k
    cases k with
    | range _ v' _ | notTuple _ v' _ => exact v'.noStep s
    | projL k => exact v.noErr k
    | projR _ k => exact ih k
  | tup i hi s ih =>
    intro _ k
    cases k with
    | tup j hj k =>
      rcases Nat.lt_trichotomy i.val j.val with l | l | l
      · exact (hj i l).noStep s
      · obtain rfl := Fin.ext l; exact ih k
      · exact (hi j l).noErr k
  | case s ih =>
    intro _ k
    cases k with
    | match_ v _ => exact v.noStep s
    | case k => exact ih k
  | addL s ih =>
    intro _ k
    cases k with
    | plus v _ _ | addR v _ => exact v.noStep s
    | addL k => exact ih k
  | addR v s ih =>
    intro _ k
    cases k with
    | plus _ v' _ => exact v'.noStep s
    | addL k => exact v.noErr k
    | addR _ k => exact ih k
  | sizeTup v =>
    intro _ k
    cases k with
    | sizeV _ hn => exact hn _ _ rfl
    | size k => exact v.noErr k
  | size s ih =>
    intro _ k
    cases k with
    | sizeV v _ => exact v.noStep s
    | size k => exact ih k
  | gmatch j v h _ =>
    intro _ k
    cases k with
    | gmatch _ hn => exact hn j _ h
    | gcase k => exact v.noErr k
  | gcase s ih =>
    intro _ k
    cases k with
    | gmatch v _ => exact v.noStep s
    | gcase k => exact ih k

/-! ### Determinism of matching and guards -/

theorem Pat.Match.det : ∀ {p : Pat} {v σ σ'}, p.Match v σ → p.Match v σ' → σ = σ'
  | .cst _, _, _, _, h, h' => by rw [h.2, h'.2]
  | .var, _, _, _, h, h' => by simp only [Pat.Match] at h h'; rw [h, h']
  | .tup ps, _, _, _, h, h' => by
    obtain ⟨vs, σs, rfl, h, rfl⟩ := h
    obtain ⟨vs', σs', e, h', rfl⟩ := h'
    cases e
    rw [show σs = σs' from funext fun i => (h i).det (h' i)]
  | .and p q, _, _, _, h, h' => by
    obtain ⟨σ₁, σ₂, h1, h2, rfl⟩ := h
    obtain ⟨σ₁', σ₂', h1', h2', rfl⟩ := h'
    rw [h1.det h1', h2.det h2']

/-! ### Determinism -/

/-- **Reduction is deterministic.** -/
theorem Step.det (h : Step e a) : ∀ {b}, Step e b → a = b := by
  induction h with
  | beta va =>
    intro _ k
    cases k with
    | beta _ => rfl
    | appL k => exact (IsVal.lam.noStep k).elim
    | appR i _ _ k => exact ((va i).noStep k).elim
  | projTup j v =>
    intro _ k
    generalize hx : Tm.cst (.int (j.val : Int)) = x at k
    cases k with
    | projTup j' _ =>
      simp only [Tm.cst.injEq, Cst.int.injEq] at hx
      obtain rfl : j = j' := Fin.ext (by omega)
      rfl
    | projL k => subst hx; exact (IsVal.cst.noStep k).elim
    | projR _ k => exact (v.noStep k).elim
  | match_ j v hj hi =>
    intro _ k
    cases k with
    | match_ j' _ hj' hi' =>
      rcases Nat.lt_trichotomy j.val j'.val with l | l | l
      · exact (hi' j l hj).elim
      · obtain rfl := Fin.ext l; rfl
      · exact (hi j' l hj').elim
    | case k => exact (v.noStep k).elim
  | plus =>
    intro _ k
    cases k with
    | plus => rfl
    | addL k => exact (IsVal.cst.noStep k).elim
    | addR _ k => exact (IsVal.cst.noStep k).elim
  | appL s ih =>
    intro _ k
    cases k with
    | beta _ => exact (IsVal.lam.noStep s).elim
    | appL k => rw [ih k]
    | appR _ v _ _ => exact (v.noStep s).elim
  | appR i v hi s ih =>
    intro _ k
    cases k with
    | beta v' => exact ((v' i).noStep s).elim
    | appL k => exact (v.noStep k).elim
    | appR j _ hj k =>
      rcases Nat.lt_trichotomy i.val j.val with l | l | l
      · exact ((hj i l).noStep s).elim
      · obtain rfl := Fin.ext l; rw [ih k]
      · exact ((hi j l).noStep k).elim
  | projL s ih =>
    intro _ k
    cases k with
    | projTup _ _ => exact (IsVal.cst.noStep s).elim
    | projL k => rw [ih k]
    | projR v _ => exact (v.noStep s).elim
  | projR v s ih =>
    intro _ k
    cases k with
    | projTup _ v' => exact (v'.noStep s).elim
    | projL k => exact (v.noStep k).elim
    | projR _ k => rw [ih k]
  | tup i hi s ih =>
    intro _ k
    cases k with
    | tup j hj k =>
      rcases Nat.lt_trichotomy i.val j.val with l | l | l
      · exact ((hj i l).noStep s).elim
      · obtain rfl := Fin.ext l; rw [ih k]
      · exact ((hi j l).noStep k).elim
  | case s ih =>
    intro _ k
    cases k with
    | match_ _ v _ _ => exact (v.noStep s).elim
    | case k => rw [ih k]
  | addL s ih =>
    intro _ k
    cases k with
    | plus => exact (IsVal.cst.noStep s).elim
    | addL k => rw [ih k]
    | addR v _ => exact (v.noStep s).elim
  | addR v s ih =>
    intro _ k
    cases k with
    | plus => exact (IsVal.cst.noStep s).elim
    | addL k => exact (v.noStep k).elim
    | addR _ k => rw [ih k]
  | sizeTup v =>
    intro _ k
    cases k with
    | sizeTup => rfl
    | size k => exact (v.noStep k).elim
  | size s ih =>
    intro _ k
    cases k with
    | sizeTup v => exact (v.noStep s).elim
    | size k => rw [ih k]
  | gmatch j v h hi =>
    intro _ k
    cases k with
    | gmatch j' _ h' hi' =>
      rcases Nat.lt_trichotomy j.val j'.val with l | l | l
      · exact (hi' j l _ h).elim
      · obtain rfl := Fin.ext l; rw [h.1.det h'.1]
      · exact (hi j' l _ h').elim
    | gcase k => exact (v.noStep k).elim
  | gcase s ih =>
    intro _ k
    cases k with
    | gmatch _ v _ _ => exact (v.noStep s).elim
    | gcase k => rw [ih k]

/-- An expression fails in at most one way. -/
theorem Err.det (h : Err e ω) : ∀ {ω'}, Err e ω' → ω = ω' := by
  induction h with
  | app vf va _ =>
    intro _ k
    cases k with
    | app => rfl
    | appL k => exact (vf.noErr k).elim
    | appR i _ _ k => exact ((va i).noErr k).elim
  | range vi v _ =>
    intro _ k
    cases k with
    | range => rfl
    | notTuple _ _ hn => exact (hn _ _ rfl).elim
    | projL k => exact (vi.noErr k).elim
    | projR _ k => exact (v.noErr k).elim
  | notTuple vi v hn =>
    intro _ k
    cases k with
    | range => exact (hn _ _ rfl).elim
    | notTuple => rfl
    | projL k => exact (vi.noErr k).elim
    | projR _ k => exact (v.noErr k).elim
  | match_ v _ =>
    intro _ k
    cases k with
    | match_ => rfl
    | case k => exact (v.noErr k).elim
  | plus va vb _ =>
    intro _ k
    cases k with
    | plus => rfl
    | addL k => exact (va.noErr k).elim
    | addR _ k => exact (vb.noErr k).elim
  | appL s ih =>
    intro _ k
    cases k with
    | app v _ _ | appR _ v _ _ => exact (v.noErr s).elim
    | appL k => exact ih k
  | appR i v hi s ih =>
    intro _ k
    cases k with
    | app _ v' _ => exact ((v' i).noErr s).elim
    | appL k => exact (v.noErr k).elim
    | appR j _ hj k =>
      rcases Nat.lt_trichotomy i.val j.val with l | l | l
      · exact ((hj i l).noErr s).elim
      · obtain rfl := Fin.ext l; exact ih k
      · exact ((hi j l).noErr k).elim
  | projL s ih =>
    intro _ k
    cases k with
    | range v _ _ | notTuple v _ _ | projR v _ => exact (v.noErr s).elim
    | projL k => exact ih k
  | projR v s ih =>
    intro _ k
    cases k with
    | range _ v' _ | notTuple _ v' _ => exact (v'.noErr s).elim
    | projL k => exact (v.noErr k).elim
    | projR _ k => exact ih k
  | tup i hi s ih =>
    intro _ k
    cases k with
    | tup j hj k =>
      rcases Nat.lt_trichotomy i.val j.val with l | l | l
      · exact ((hj i l).noErr s).elim
      · obtain rfl := Fin.ext l; exact ih k
      · exact ((hi j l).noErr k).elim
  | case s ih =>
    intro _ k
    cases k with
    | match_ v _ => exact (v.noErr s).elim
    | case k => exact ih k
  | addL s ih =>
    intro _ k
    cases k with
    | plus v _ _ | addR v _ => exact (v.noErr s).elim
    | addL k => exact ih k
  | addR v s ih =>
    intro _ k
    cases k with
    | plus _ v' _ => exact (v'.noErr s).elim
    | addL k => exact (v.noErr k).elim
    | addR _ k => exact ih k
  | sizeV v hn =>
    intro _ k
    cases k with
    | sizeV => rfl
    | size k => exact (v.noErr k).elim
  | size s ih =>
    intro _ k
    cases k with
    | sizeV v _ => exact (v.noErr s).elim
    | size k => exact ih k
  | gmatch v _ =>
    intro _ k
    cases k with
    | gmatch => rfl
    | gcase k => exact (v.noErr k).elim
  | gcase s ih =>
    intro _ k
    cases k with
    | gmatch v _ => exact (v.noErr s).elim
    | gcase k => exact ih k

/-! ### Outcomes -/

inductive Outcome where
  | value (v : Tm)
  | failure (ω : Fail)
  | divergence

/-- `e` has the outcome `r`. -/
def Has (e : Tm) : Outcome → Prop
  | .value v => Steps e v ∧ IsVal v
  | .failure ω => ∃ e', Steps e e' ∧ Err e' ω
  | .divergence => Diverges e

/-- A reduction step does not change the outcome. -/
theorem Step.has_iff (s : Step e e') {r} : Has e r ↔ Has e' r := by
  cases r with
  | value v =>
    refine ⟨fun ⟨h, hv⟩ => ?_, fun ⟨h, hv⟩ => ⟨.head s h, hv⟩⟩
    cases h with
    | refl => exact (hv.noStep s).elim
    | head s' h => obtain rfl := s.det s'; exact ⟨h, hv⟩
  | failure ω =>
    refine ⟨fun ⟨x, h, k⟩ => ?_, fun ⟨x, h, k⟩ => ⟨x, .head s h, k⟩⟩
    cases h with
    | refl => exact (s.noErr k).elim
    | head s' h => obtain rfl := s.det s'; exact ⟨x, h, k⟩
  | divergence =>
    constructor
    · rintro ⟨f, rfl, h⟩
      exact ⟨fun n => f (n + 1), (h 0).det s, fun n => h (n + 1)⟩
    · rintro ⟨f, rfl, h⟩
      exact ⟨fun n => Nat.casesOn n e f, rfl, fun n => by
        cases n with
        | zero => exact s
        | succ n => exact h n⟩

/-- The reduction of `e` goes through all its reducts: they have the same outcome. -/
theorem Steps.has_iff (s : Steps e e') {r} : Has e r ↔ Has e' r := by
  induction s with
  | refl => exact Iff.rfl
  | head s _ ih => exact s.has_iff.trans ih

/-- An expression has at most one outcome. -/
theorem Has.unique {r r'} (h : Has e r) (h' : Has e r') : r = r' := by
  have value : ∀ {v r}, IsVal v → Has v r → r = .value v := by
    intro v r hv h
    cases r with
    | value w =>
      obtain ⟨s, _⟩ := h
      cases s with
      | refl => rfl
      | head s _ => exact (hv.noStep s).elim
    | failure ω =>
      obtain ⟨_, s, k⟩ := h
      cases s with
      | refl => exact (hv.noErr k).elim
      | head s _ => exact (hv.noStep s).elim
    | divergence => obtain ⟨f, rfl, k⟩ := h; exact (hv.noStep (k 0)).elim
  have failure : ∀ {e ω r}, Err e ω → Has e r → r = .failure ω := by
    intro e ω r he h
    cases r with
    | value w =>
      obtain ⟨s, hv⟩ := h
      cases s with
      | refl => exact (hv.noErr he).elim
      | head s _ => exact (s.noErr he).elim
    | failure ω' =>
      obtain ⟨_, s, k⟩ := h
      cases s with
      | refl => rw [he.det k]
      | head s _ => exact (s.noErr he).elim
    | divergence => obtain ⟨f, rfl, k⟩ := h; exact ((k 0).noErr he).elim
  cases r with
  | value v => exact (value h.2 (h.1.has_iff.1 h')).symm
  | failure ω => obtain ⟨_, s, k⟩ := h; exact (failure k (s.has_iff.1 h')).symm
  | divergence =>
    cases r' with
    | value v => exact value h'.2 (h'.1.has_iff.1 h)
    | failure ω => obtain ⟨_, s, k⟩ := h'; exact failure k (s.has_iff.1 h)
    | divergence => rfl

/-- Every closed expression, typed or not, has exactly one outcome. -/
theorem outcome {e} (c : Closed e) : ∃ r, Has e r ∧ ∀ r', Has e r' → r' = r := by
  have : ∃ r, Has e r := by
    rcases trichotomy (P := Closed) (fun _ _ c s => s.closed c) (fun _ c => progress c) c with
      h | ⟨e', ω, s, k⟩ | ⟨v, s, hv, _⟩
    · exact ⟨.divergence, h⟩
    · exact ⟨.failure ω, e', s, k⟩
    · exact ⟨.value v, s, hv⟩
  obtain ⟨r, h⟩ := this
  exact ⟨r, h, fun _ h' => h'.unique h⟩

/-! ### Applying the functions returned by gradually typed programs -/

theorem Steps.appL {n : Nat} {as : Fin n → Tm} (s : Steps f f') : Steps (.app f as) (.app f' as) := by
  induction s with
  | refl => exact .refl
  | head s _ ih => exact .head (.appL s) ih

/-- t̄ → s ≤ t̄⇓ → s -/
theorem arr_down {n : Nat} {ts : Fin n → Ty} {s : Ty} :
    Sub O (.arr ts s) (.arr (fun i => (ts i).down) s) := by
  intro p d m
  rw [mem] at m ⊢
  obtain ⟨R, rfl, k⟩ := m
  refine ⟨R, rfl, fun r hr h => k r hr fun i => inp_mono (fun d m => ?_) _ (h i)⟩
  rw [mem_mat] at m
  cases p
  · exact mem_le _ _ m
  · exact m

/-- Theorem 2.5 for the outcome of `e`, which is unique. -/
def Described (O : Type) (t : Ty) : Outcome → Prop
  | .value v => ∀ s, WeakJ O [] v s → ¬ Sub O (.and s t) .bot
  | _ => True

/-- Theorem 2.5, for *the* outcome of `e`. -/
theorem gradual_soundness_outcome {e t r} (c : Closed e) (h : GradualJ O [] e t) (k : Has e r) :
    Described O t r := by
  rcases gradual_soundness c h with h | ⟨e', ω, s, h⟩ | ⟨v, s, hv, h⟩
  · obtain rfl := k.unique (r' := .divergence) h; trivial
  · obtain rfl := k.unique (r' := .failure ω) ⟨e', s, h⟩; trivial
  · obtain rfl := k.unique (r' := .value v) ⟨s, hv⟩; exact h

/-- The paragraph after Theorem 2.5, for any arity: if `e : (t₁, …, t_n) → s` returns `v`, then `v`
can be applied safely to closed arguments of types t₁⇓, …, t_n⇓, and the result is described by s. As in the paper, by
Theorem 2.5 for `e e'`, whose reduction goes through `v e'`. -/
theorem gradual_functions {n : Nat} {as : Fin n → Tm} {ts : Fin n → Ty} {e v s r} (c : Closed e)
    (c' : ∀ i, Closed (as i)) (h : GradualJ O [] e (.arr ts s)) (st : Steps e v)
    (h' : ∀ i, GradualJ O [] (as i) (ts i).down) (k : Has (.app v as) r) : Described O s r :=
  gradual_soundness_outcome (e := .app e as) ⟨c, c'⟩
    (.app (.sub h arr_down) h' fun _ => static_mat _ _) (st.appL.has_iff.2 k)

/-- Corollary "app:cor:gradual-functions", for any arity: a closed value of type (t₁, …, t_n) → s in
the enriched weak system is an abstraction with n parameters, and its applications to values of
types t₁⇓, …, t_n⇓ are safe. -/
theorem weak_functions {n : Nat} {ts : Fin n → Ty} {v s} (hv : IsVal v) (c : Closed v)
    (h : WeakE O [] v (.arr ts s)) :
    (∃ (I : List (Arrow n)) (e : Tm), v = .lam I e) ∧ ∀ vs : Fin n → Tm, (∀ i, IsVal (vs i)) →
      (∀ i, Closed (vs i)) → (∀ i, WeakE O [] (vs i) (ts i).down) →
      Diverges (.app v vs) ∨ (∃ e' ω, Steps (.app v vs) e' ∧ Err e' ω) ∨
        ∃ v', Steps (.app v vs) v' ∧ IsVal v' ∧ Closed v' ∧ WeakE O [] v' s := by
  refine ⟨?_, fun vs _ c' h' => ?_⟩
  · obtain ⟨g, hg, hle⟩ := Gen.complete (weakE_iff.1 h) hv c
    obtain ⟨d, hd⟩ := hg.ne
    refine (Gen.test (.funN n) true hg hd).2 ?_
    have := hle d hd
    simp only [mem] at this
    obtain ⟨R, rfl, _⟩ := this
    simp [Test.ty, mem]
  · exact weak_soundness_E ⟨c, c'⟩
      (weakE_iff.2 (.app (.sub (weakE_iff.1 h) arr_down) (fun i => weakE_iff.1 (h' i))
        fun _ => static_mat _ _))

end CoreElixir
