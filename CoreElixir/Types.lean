/-!
# Types and their set-theoretic interpretation

The types of Section 2 with the functions of Section 4: weak arrows of any arity and unary strong
arrows (no recursive types), interpreted in a domain of finite relations (Appendices E and F).

The parameter `O` is the set written 𝒪 in the paper: `O = Empty` gives the simple
model, `O = Unit` the model of Lanvin, in which relations have the extra input ℧.
-/
namespace CoreElixir

/-- Constants. The empty tuple, a constant in the paper, is the term `tup` of length 0. -/
inductive Cst where
  | int (n : Int)
  | atom (s : String)
deriving DecidableEq

def Cst.isBool : Cst → Prop
  | .int _ => False
  | .atom s => s = "true" ∨ s = "false"

inductive Ty where
  | int | bool | atom | func | tupTop | dyn
  /-- The type function_n of all functions of arity n -/
  | funN (n : Nat)
  | cst (c : Cst)
  /-- (t₁, …, t_n) → s -/
  | arr {n : Nat} (ts : Fin n → Ty) (s : Ty)
  | sarr (t s : Ty)
  | tup {n : Nat} (ts : Fin n → Ty)
  | otup {n : Nat} (ts : Fin n → Ty)
  | or (t s : Ty)
  | neg (t : Ty)

/-- An arrow (t₁, …, t_n) → s of an interface. -/
abbrev Arrow (n : Nat) := (Fin n → Ty) × Ty

/-- Domain. Finite relations are lists of pairs, tagged by their arity; the output `none` is Ω.
The inputs of a relation of arity n are the first n components of a sequence; the others play no
role (Lean does not accept `Fin n → O ⊕ D O` here). -/
inductive D (O : Type) where
  | cst (c : Cst)
  | tup {n : Nat} (ds : Fin n → D O)
  | fn (n : Nat) (R : List ((Nat → O ⊕ D O) × Option (D O)))

namespace Ty

def top : Ty := .or .int (.neg .int)
def bot : Ty := .neg top
def and (t s : Ty) : Ty := .neg (.or (.neg t) (.neg s))
def diff (t s : Ty) : Ty := and t (.neg s)
def bigOr : List Ty → Ty
  | [] => bot
  | t :: ts => .or t (bigOr ts)
def bigAnd : List Ty → Ty
  | [] => top
  | t :: ts => and t (bigAnd ts)
/-- t → s -/
abbrev arr1 (t s : Ty) : Ty := .arr (n := 1) (fun _ => t) s
/-- Intersection of arrows of arity n; the empty intersection is function_n. -/
def arrs {n : Nat} : List (Arrow n) → Ty
  | [] => .funN n
  | q :: I => and (.arr q.1 q.2) (arrs I)

/-- `mat true t` is the maximal materialization t⇑, `mat false t` the minimal one t⇓. -/
def mat (p : Bool) : Ty → Ty
  | .dyn => if p then top else bot
  | .arr ts s => .arr (fun i => mat (!p) (ts i)) (mat p s)
  | .sarr t s => .sarr (mat (!p) t) (mat p s)
  | .tup ts => .tup fun i => mat p (ts i)
  | .otup ts => .otup fun i => mat p (ts i)
  | .or t s => .or (mat p t) (mat p s)
  | .neg t => .neg (mat (!p) t)
  | .int => .int | .bool => .bool | .atom => .atom | .func => .func
  | .tupTop => .tupTop | .cst c => .cst c | .funN n => .funN n

abbrev up (t : Ty) : Ty := mat true t
abbrev down (t : Ty) : Ty := mat false t

/-- No occurrence of `?`. -/
def Static : Ty → Prop
  | .dyn => False
  | .arr ts s => (∀ i, Static (ts i)) ∧ Static s
  | .sarr t s | .or t s => Static t ∧ Static s
  | .tup ts | .otup ts => ∀ i, Static (ts i)
  | .neg t => Static t
  | _ => True

end Ty

section Model
variable {O : Type}

/-- Inputs: ℧ is accepted by every domain. -/
def inp (P : D O → Prop) : O ⊕ D O → Prop
  | .inl _ => True
  | .inr d => P d
/-- Outputs: Ω belongs to no codomain. -/
def out (P : D O → Prop) : Option (D O) → Prop
  | none => False
  | some d => P d

/-- `mem true t` interprets t⇑ and `mem false t` interprets t⇓ (`mem_mat`). -/
def mem (p : Bool) : Ty → D O → Prop
  | .int, d => ∃ n, d = .cst (.int n)
  | .bool, d => ∃ c, d = .cst c ∧ c.isBool
  | .atom, d => ∃ s, d = .cst (.atom s)
  | .func, d => ∃ n R, d = .fn n R
  | .funN n, d => ∃ R, d = .fn n R
  | .tupTop, d => ∃ (n : Nat) (ds : Fin n → D O), d = .tup ds
  | .dyn, _ => p = true
  | .cst c, d => d = .cst c
  | .arr (n := n) ts s, d => ∃ R, d = .fn n R ∧ ∀ q ∈ R,
      (∀ i, inp (mem (!p) (ts i)) (q.1 i)) → out (mem p s) q.2
  | .sarr t s, d => ∃ R, d = .fn 1 R ∧ ∀ q ∈ R,
      (inp (mem (!p) t) (q.1 0) → out (mem p s) q.2) ∧ (q.2 = none ∨ out (mem p s) q.2)
  | .tup (n := n) ts, d => ∃ ds : Fin n → D O, d = .tup ds ∧ ∀ i, mem p (ts i) (ds i)
  | .otup (n := m) ts, d => ∃ (n : Nat) (ds : Fin n → D O) (h : m ≤ n),
      d = .tup ds ∧ ∀ i : Fin m, mem p (ts i) (ds (i.castLE h))
  | .or t s, d => mem p t d ∨ mem p s d
  | .neg t, d => ¬ mem (!p) t d

/-- Gradual subtyping: t⇓ ≤ s⇓ and t⇑ ≤ s⇑. -/
def Sub (O : Type) (t s : Ty) : Prop := ∀ (p : Bool) (d : D O), mem p t d → mem p s d
/-- Consistent subtyping t ≲ s: t⇓ ≤ s⇑. -/
def Consist (O : Type) (t s : Ty) : Prop := ∀ d : D O, mem false t d → mem true s d

variable {p q : Bool} {t s : Ty} {d : D O}

@[simp] theorem mem_top : mem p .top d := by
  simp only [Ty.top, mem]; exact Classical.em _
@[simp] theorem mem_bot : ¬ mem p .bot d := by simp [Ty.bot, mem]
@[simp] theorem mem_or : mem p (.or t s) d ↔ mem p t d ∨ mem p s d := by simp [mem]
@[simp] theorem mem_neg : mem p (.neg t) d ↔ ¬ mem (!p) t d := by simp [mem]
@[simp] theorem mem_and : mem p (.and t s) d ↔ mem p t d ∧ mem p s d := by
  simp [Ty.and, mem, not_or]
@[simp] theorem mem_diff : mem p (.diff t s) d ↔ mem p t d ∧ ¬ mem (!p) s d := by
  simp [Ty.diff]
@[simp] theorem mem_dyn : mem p .dyn d ↔ p = true := by simp [mem]
@[simp] theorem mem_bigOr {l : List Ty} : mem p (.bigOr l) d ↔ ∃ t ∈ l, mem p t d := by
  induction l <;> simp_all [Ty.bigOr]
@[simp] theorem mem_bigAnd {l : List Ty} : mem p (.bigAnd l) d ↔ ∀ t ∈ l, mem p t d := by
  induction l <;> simp_all [Ty.bigAnd]
theorem mem_arr1 : mem p (.arr1 t s) d ↔
    ∃ R, d = .fn 1 R ∧ ∀ r ∈ R, inp (mem (!p) t) (r.1 0) → out (mem p s) r.2 := by
  simp only [mem]
  exact exists_congr fun R => and_congr Iff.rfl (forall_congr' fun r => forall_congr' fun _ =>
    ⟨fun h k => h fun i => by rw [Fin.fin_one_eq_zero i]; exact k, fun h k => h (k 0)⟩)
theorem mem_arrs {n : Nat} {I : List (Arrow n)} : mem p (.arrs I) d ↔ ∃ R, d = .fn n R ∧
    ∀ r ∈ R, ∀ x ∈ I, (∀ i, inp (mem (!p) (x.1 i)) (r.1 i)) → out (mem p x.2) r.2 := by
  induction I with
  | nil => simp [Ty.arrs, mem]
  | cons x I ih =>
    rw [Ty.arrs, mem_and, ih, mem]
    constructor
    · rintro ⟨⟨R, rfl, h⟩, R', e, h'⟩
      cases e
      refine ⟨R, rfl, fun r hr y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact h r hr
      · exact h' r hr y hy
    · rintro ⟨R, rfl, h⟩
      exact ⟨⟨R, rfl, fun r hr => h r hr x (by simp)⟩,
        R, rfl, fun r hr y hy => h r hr y (by simp [hy])⟩

theorem mem_mat : ∀ (t : Ty) (p q : Bool), mem (O := O) q (t.mat p) = mem p t
  | .dyn, p, q => by funext d; cases p <;> simp [Ty.mat]
  | .arr ts s, p, q => by
    funext d; simp only [Ty.mat, mem, fun i => mem_mat (ts i) (!p) (!q), mem_mat s]
  | .sarr t s, p, q => by funext d; simp only [Ty.mat, mem, mem_mat t, mem_mat s]
  | .tup ts, p, q => by funext d; simp only [Ty.mat, mem, fun i => mem_mat (ts i) p q]
  | .otup ts, p, q => by funext d; simp only [Ty.mat, mem, fun i => mem_mat (ts i) p q]
  | .or t s, p, q => by funext d; simp only [Ty.mat, mem, mem_mat t, mem_mat s]
  | .neg t, p, q => by funext d; simp only [Ty.mat, mem, mem_mat t]
  | .int, _, _ | .bool, _, _ | .atom, _, _ | .func, _, _ | .tupTop, _, _ | .cst _, _, _
  | .funN _, _, _ => by
    funext d; simp only [Ty.mat, mem]

theorem static_mat : ∀ (t : Ty) (p : Bool), (t.mat p).Static
  | .dyn, p => by cases p <;> simp [Ty.mat, Ty.top, Ty.bot, Ty.Static]
  | .arr ts s, p => ⟨fun i => static_mat (ts i) _, static_mat s _⟩
  | .sarr t s, p | .or t s, p => ⟨static_mat t _, static_mat s _⟩
  | .tup ts, p | .otup ts, p => fun i => static_mat (ts i) p
  | .neg t, p => static_mat t _
  | .int, _ | .bool, _ | .atom, _ | .func, _ | .tupTop, _ | .cst _, _ | .funN _, _ => trivial

theorem mem_static : ∀ (t : Ty), t.Static → ∀ p q : Bool, mem (O := O) p t = mem q t
  | .dyn, h, _, _ => h.elim
  | .arr ts s, h, p, q => by
    funext d; simp only [mem, fun i => mem_static (ts i) (h.1 i) (!p) (!q), mem_static s h.2 p q]
  | .sarr t s, h, p, q => by
    funext d; simp only [mem, mem_static t h.1 (!p) (!q), mem_static s h.2 p q]
  | .tup ts, h, p, q => by funext d; simp only [mem, fun i => mem_static (ts i) (h i) p q]
  | .otup ts, h, p, q => by funext d; simp only [mem, fun i => mem_static (ts i) (h i) p q]
  | .or t s, h, p, q => by funext d; simp only [mem, mem_static t h.1 p q, mem_static s h.2 p q]
  | .neg t, h, p, q => by funext d; simp only [mem, mem_static t h (!p) (!q)]
  | .int, _, _, _ | .bool, _, _, _ | .atom, _, _, _ | .func, _, _, _ | .tupTop, _, _, _
  | .cst _, _, _, _ | .funN _, _, _, _ => by funext d; simp only [mem]

theorem inp_mono {P Q : D O → Prop} (h : ∀ d, P d → Q d) : ∀ i, inp P i → inp Q i
  | .inl _, _ => trivial
  | .inr d, k => h d k
theorem out_mono {P Q : D O → Prop} (h : ∀ d, P d → Q d) : ∀ o, out P o → out Q o
  | none, k => k
  | some d, k => h d k

/-- t⇓ ≤ t⇑. -/
theorem mem_le : ∀ (t : Ty) (d : D O), mem false t d → mem true t d
  | .dyn, _, _ => by simp
  | .arr ts s, _, ⟨R, e, h⟩ =>
    ⟨R, e, fun q hq k => out_mono (mem_le s) _ (h q hq fun i => inp_mono (mem_le (ts i)) _ (k i))⟩
  | .sarr t s, _, ⟨R, e, h⟩ =>
    ⟨R, e, fun q hq => ⟨fun k => out_mono (mem_le s) _ ((h q hq).1 (inp_mono (mem_le t) _ k)),
      (h q hq).2.imp id (out_mono (mem_le s) _)⟩⟩
  | .tup ts, _, ⟨ds, e, h⟩ => ⟨ds, e, fun i => mem_le (ts i) _ (h i)⟩
  | .otup ts, _, ⟨n, ds, k, e, h⟩ => ⟨n, ds, k, e, fun i => mem_le (ts i) _ (h i)⟩
  | .or t s, d, h => h.imp (mem_le t d) (mem_le s d)
  | .neg t, d, h => fun k => h (mem_le t d k)
  | .int, _, h | .bool, _, h | .atom, _, h | .func, _, h | .tupTop, _, h | .cst _, _, h
  | .funN _, _, h => h

/-- The inputs (d₁, …, d_n) of a pair. -/
def pt {n : Nat} (ds : Fin n → D O) : Nat → O ⊕ D O :=
  fun j => .inr (if h : j < n then ds ⟨j, h⟩ else .fn 0 [])
@[simp] theorem pt_val {n : Nat} (ds : Fin n → D O) (i : Fin n) : pt ds i = .inr (ds i) := by
  simp [pt]

theorem Sub.refl : Sub O t t := fun _ _ h => h
theorem Sub.trans {u : Ty} (h : Sub O t s) (k : Sub O s u) : Sub O t u :=
  fun p d m => k p d (h p d m)
theorem Sub.top : Sub O t .top := fun _ _ _ => mem_top
theorem Sub.and_left : Sub O (.and t s) t := fun _ _ h => (mem_and.1 h).1
theorem Sub.and_right : Sub O (.and t s) s := fun _ _ h => (mem_and.1 h).2
/-- `t ∧ ?` has an empty minimal materialization, so only maximal ones matter. -/
theorem Sub.of_dyn (h : ∀ d : D O, mem true t d → mem true s d) : Sub O (.and t .dyn) s := by
  intro p d k; rw [mem_and] at k
  cases p
  · simp at k
  · exact h d k.1

/-! ### Primality -/

/-- Predicates of the form "a function of arity n all of whose pairs satisfy `Q`". -/
def Atomic (A : D O → Prop) : Prop :=
  ∃ (n : Nat) (Q : ((Nat → O ⊕ D O) × Option (D O)) → Prop),
    ∀ d, A d ↔ ∃ R, d = .fn n R ∧ ∀ r ∈ R, Q r

theorem atomic_arr {n : Nat} {ts : Fin n → Ty} : Atomic (mem (O := O) p (.arr ts s)) :=
  ⟨_, _, fun d => by rw [mem]⟩
theorem atomic_sarr : Atomic (mem (O := O) p (.sarr t s)) := ⟨_, _, fun d => by rw [mem]⟩

/-- Lemma "Primality": an atomic predicate that is included in none of finitely many
atomic predicates is not included in their union. Proof: concatenate the witnesses. -/
theorem primality {L : D O → Prop} (hL : Atomic L) :
    ∀ N : List (D O → Prop), (∀ A ∈ N, Atomic A) → (∀ A ∈ N, ¬ ∀ d, L d → A d) →
      ∃ d, L d ∧ ∀ A ∈ N, ¬ A d := by
  obtain ⟨n, Q, hQ⟩ := hL
  intro N; induction N with
  | nil => intro _ _; exact ⟨.fn n [], (hQ _).2 ⟨[], rfl, by simp⟩, by simp⟩
  | cons A N ih =>
    intro hN hw
    obtain ⟨d, hd, hdN⟩ := ih (fun B hB => hN B (by simp [hB])) (fun B hB => hw B (by simp [hB]))
    obtain ⟨d', hd', hA⟩ : ∃ d, L d ∧ ¬ A d := by
      have := hw A (by simp)
      simpa using this
    obtain ⟨R, rfl, hR⟩ := (hQ d).1 hd
    obtain ⟨R', rfl, hR'⟩ := (hQ d').1 hd'
    refine ⟨.fn n (R ++ R'), (hQ _).2 ⟨_, rfl, ?_⟩, ?_⟩
    · intro q hq; exact (List.mem_append.1 hq).elim (hR q) (hR' q)
    · intro B hB hBd
      have key : ∀ B : D O → Prop, Atomic B → B (.fn n (R ++ R')) → B (.fn n R) ∧ B (.fn n R') := by
        intro B ⟨m, P, hP⟩ h
        obtain ⟨S, hS, hall⟩ := (hP _).1 h; cases hS
        exact ⟨(hP _).2 ⟨R, rfl, fun q hq => hall q (by simp [hq])⟩,
               (hP _).2 ⟨R', rfl, fun q hq => hall q (by simp [hq])⟩⟩
      rcases List.mem_cons.1 hB with rfl | hB'
      · exact hA (key _ (hN _ (by simp)) hBd).2
      · exact hdN B hB' (key _ (hN _ (by simp [hB'])) hBd).1

end Model
end CoreElixir
