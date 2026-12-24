# Technical notes

These notes were written by Claude. `PAPER.md` gives, for every labelled statement of the paper, the
Lean declarations that state it; it is generated from `CoreElixir/Paper.lean`, where Lean checks the
names and the axioms.

## Files

| File | Content | Paper |
| --- | --- | --- |
| `Types.lean` | types with arrows of any arity, domain, interpretation, ⇑/⇓, subtyping, primality | §2, §4, App. E, F |
| `Syntax.lean` | expressions, tests, patterns, guards, matching, order on values, reduction, failures, progress | Fig. 1, 2, §3 (syntax and semantics), App. A, D |
| `GuardAnalysis.lean` | projections, ⟅p⟆, t/p, updates, <type, the rules of the guard analysis, [accept], [fail], [seq] | §3, App. "Guard Analysis" |
| `GuardEnv.lean` | meaning of projections, ⟅p⟆ and t/p, points of values | Lemma "Patterns" |
| `GuardCorrect.lean` | correctness of the analysis: `AType.eval`, `GA.correct` (G1-G4), `SeqAcc.necessary`, `Accepted.sufficient`, `SeqAcc.exclusion`, `SeqAcc.exhaustive`, `SeqAcc.exist` | App. "Correctness of Guard Analysis" |
| `Typing.lean` | static, gradual, weak and enriched weak systems | Fig. 3, 4, 5, Def. "Enriched weak system", App. Fig. "Case Typing Rules" |
| `WeakBasic.lean` | ?-typing, totality, context agreement, substitution | App. "Safety of the Gradual System" |
| `Generators.lean` | weak generators, tests, dichotomy | same |
| `Safety.lean` | subject reduction, ⊢g ⊆ ⊢w, `gradual_soundness` (Theorem 2.5, and its version with guards) | same, App. "Typing with Guards: Safety" |
| `Determinism.lean` | determinism, unique outcome (`outcome`), application of returned functions (`gradual_functions`, `weak_functions`) | §2 after Theorem 2.5, Cor. `app:cor:gradual-functions` |
| `Guards.lean` | the guard reductions of the paper, and their agreement with the evaluation of `Syntax.lean` (`guard_true_iff`, `guard_fail_iff`, `guard_outcome`, `accepts_iff`) | §3, App. A |
| `Marked.lean` | marked expressions, enriched static system, substitution | App. "Static safety" |
| `StaticSafety.lean` | static generators, dichotomy, preservation, `static_soundness` (Theorem 2.3, and its version with guards), `omega_soundness` (Theorem 2.4), `guard_omega_soundness` (the version with guards) | same, App. "Typing with Guards: Safety" |
| `Faithful.lean` | statements of the paper about its definitions, checked for the Lean ones | §2, §4 |
| `Subtyping.lean` | function spaces of any arity, `multi_arity_containment`, Φ_n and Φ'_n (`phi_decides`, `phi'_decides`, `phiS_decides`), the same on types (`arrs_containment`, `phiTy_decides`), strong arrows (`strong_weak`, `strong_strong`, `weak_strong`, `algo_strong`, `one_strong`) | §4, App. E, F |
| `Interfaces.lean` | interfaces play no role at run time: expressions that differ only in their interfaces have the same outcome (`Has.interfaces`) | Remark "Inference" |
| `Inference.lean` | rules (infer) and (infer⋆) (`Infer`), static accepted types (`SeqAcc.static`), reduction to (λ) and (λ?) (`Infer.typing`), soundness (`infer_static_soundness`, `infer_omega_soundness`, `infer_gradual_soundness`), need for one interface per abstraction (`nested_premise`, `nested_untypable`) | §5, Remark "Inference" |
| `GuardCompilation.lean` | FW-Elixir guards and their evaluation, the translations T_G and N_G, `guard_compilation`, totality of the order on values (`termLt_total`) | §6, App. "Guard Compilation" |
| `Corollaries.lean` | statements in the form of the paper: generators, dichotomy, selection, canonical forms, static progress, shape of values, patterns, Remark "Alternative design" | App. "Static safety", "Safety of the Gradual System", "Correctness of Guard Analysis", §2 |
| `Paper.lean` | index of the statements of the paper, with a check of the names and of the axioms | all |
| `Examples.lean` | sanity checks, former counterexamples, functions with several parameters (`curry`) | |

Everything is parametric in `O`: `Empty` is the simple model, `Unit` the model with ℧.

## Differences from the paper

- No recursive types.
- Inference (Section 5) is for functions with one parameter. The judgment `Infer Γ e e' t` also gives
  the expression `e'` with the inferred interfaces, so an abstraction has one interface wherever it
  is typed; this is the condition of Remark "Inference". The conclusions of the soundness theorems
  are about values up to interfaces (`UpTo`).
- "Static" accepted types are semantically static (t⇑ ≤ t⇓): projections are defined with `?`.
- Functions have any arity (extension of Section 4): `λ^I x̄.e`, `e(ē)`, `(t̄) → t`, `function_n`.
  Soundness is proved for the whole calculus. Strong arrows are unary, as in the paper: (λ⋆) and
  (app⋆) are for one parameter.
- A relation of arity n is a list of pairs tagged by n. The inputs of a pair are an infinite sequence
  of which types only read the first n components, because Lean rejects `Fin n → D` there. So several
  elements of the domain represent the same relation; inclusions between types are not affected.
- The theorems on types in `Subtyping.lean` are for static types. Subtyping of gradual types
  reduces to it (`Faithful.sub_iff`).
- Φ_n is a proposition defined by recursion on the arrows. Its base cases are inclusions between
  types, which are not decided here (types other than functions, recursion on types).
- The guard analysis has no environment Γ, only the types of the capture variables (Lemma
  "Analysis and environments"). A sequence with no clause is allowed.
- The correctness of the analysis is proved on points of the domain: v ⊩ t means that a family
  of points of v is in t. So Lemma "Hulls" is only needed in its easy part (environments
  decrease), and its corollary on dichotomy is not needed.
- `omega_soundness` (Theorem 2.4) is for expressions without guarded case (`Plain`); with them,
  a missing clause is also possible (`guard_omega_soundness`).
- Capture variables are numbered from left to right, so patterns are linear. As in Section 3, a
  guard only uses the variables of its own pattern.
- The order ≺ on functions is an opaque relation. Only the guard compilation depends on it: it assumes
  that ≺ is asymmetric and total (`FunOrder`), as part of the paper's assumption that it is a strict
  total order.
- FW-Elixir is represented by its guards only: its expressions are those of Core Elixir. A guard that
  errors is a guard with no result.
- Guards are evaluated directly (`GEval`), since the definition of the paper is circular
  (expressions, guards, atoms); `Guards.lean` proves that this is the reduction of the paper.
- "Static" types are syntactic, as in the paper; subtyping is inclusion in the model.
- `{}` is a tuple of length 0 with its own weak rule (`Weak.unit`), the rule (cst°) of the paper.
  Other tuples of constants are plain tuples.
- Tests include constants, unions and negations (Appendix D), not only those of Figure 1.
- Finite relations are lists; evaluation contexts are congruence rules.
- The enriched system is stratified by depth instead of size.
- The dichotomy lemma is proved by induction on types, without disjunctive normal forms, and
  the β case uses one-pair relations instead of the containment theorems of App. E and F.

- Theorems 2.3 and 2.4 assume a closed expression. The paper says "every expression", but a
  branch that the rules leave untyped may contain free variables, and substitution here does
  not shift.
- In Theorems 2.3 and 2.4, `v : t` is `ValTy`: a marking of `v` has type `t` in the enriched
  static system, as in the appendix. For values without λ this is `∅ ⊢s v : t`
  (`valTy_lamFree`). `Examples.F_result_not_typed` shows that ⊢s itself does not suffice.
- Marked expressions are a separate syntax, with an erasure to expressions.
- The substitution lemmas are for closed values, which is what reduction substitutes, and the lemmas on
  generators are for the empty environment.
