import Lean.Util.CollectAxioms
import Lean.Elab.Command
import CoreElixir.Corollaries
import CoreElixir.Subtyping
import CoreElixir.Determinism
import CoreElixir.Inference
import CoreElixir.GuardCompilation
/-!
# From the paper to the Lean code

`index` lists the numbered statements of the paper, by their LaTeX labels, with the Lean
declarations that state them. Lean checks that every declaration exists, and the command at the
end checks that they use no axioms other than the three of Lean. `PAPER.md` is
generated from this file by `lake env lean --run Index.lean > PAPER.md`.
-/
namespace CoreElixir.Paper
open Lean

inductive Status where
  /-- stated and proved (or defined) as in the paper, up to the conventions of `NOTES.md` -/
  | same
  /-- proved in a form that differs, as explained by the note -/
  | variant
  /-- not formalized, as explained by the note -/
  | no

structure Entry where
  label : String
  title : String
  status : Status
  decls : List Name
  note : String := ""

def mainText : List Entry := [
  ⟨"thm:static-soundness", "Theorem 2.3, Soundness", .same, [``static_soundness], "`e` is closed; `v : t` is `ValTy`, as in the appendix"⟩,
  ⟨"thm:soundness", "Theorem 2.4, ω-Soundness", .same, [``omega_soundness], "same; `Plain`: no guarded case"⟩,
  ⟨"thm:gradual-soundness", "Theorem 2.5, Gradual Soundness", .same, [``gradual_soundness, ``gradual_functions], "the second is the consequence for functions stated after the theorem"⟩,
  ⟨"rem:attainability", "Remark, attainable branches", .no, [], "no formal claim"⟩,
  ⟨"rem:separated", "Remark, alternative design", .same, [``sepDom_le, ``sepDom_union, ``sepDom_separated, ``sepDom_of_separated], "the claims on tᵢ', for one parameter"⟩,
  ⟨"thm:guard-soundness", "Static Soundness, with guards", .same, [``static_soundness], "the same theorem covers both languages"⟩,
  ⟨"thm:guard-omega-soundness", "ω-Soundness, with guards", .same, [``guard_omega_soundness], ""⟩,
  ⟨"app:thm:gradual-guard-soundness", "Gradual Soundness, with guards", .same, [``gradual_soundness], "the same theorem covers both languages"⟩,
  ⟨"rem:narrowing", "Remark, naive type narrowing", .no, [], "sketch of an extension"⟩,
  ⟨"rem:safe-and", "Remark, safe environments of conjunctions", .no, [], "example of an analysis"⟩,
  ⟨"lem:guard-sufficient", "Surely accepted types are sufficient", .same, [``surely_sufficient, ``surely_sufficient_weak], "for the values of the two systems; the pair i itself accepts v"⟩,
  ⟨"lem:guard-necessary", "Possibly accepted types are necessary", .same, [``possibly_necessary, ``possibly_necessary_weak], "for the values of the two systems"⟩,
  ⟨"def:multi-arity", "Definition, multi-arity function spaces", .same, [``Fun], ""⟩,
  ⟨"thm:set-containment-multi-arity", "Multi-arity Set-Containment", .same, [``multi_arity_containment, ``arrs_containment], "on sets, and on types"⟩,
  ⟨"rem:two-models", "Remark, Lanvin's interpretation", .variant, [``two_models, ``two_models_dyn], "the examples that separate the two models; every result is for both"⟩]

def soundness : List Entry := [
  ⟨"lem:arrow-primality", "Primality", .same, [``arrow_primality], ""⟩,
  ⟨"def:marked", "Definition, marked expressions", .same, [``MTm, ``mark, ``erase, ``MStep], ""⟩,
  ⟨"def:enriched-static", "Definition, enriched static system", .same, [``SE], ""⟩,
  ⟨"rem:marks", "Remark, rule (λ¬)", .no, [], "examples that justify the rule"⟩,
  ⟨"lem:generators", "Generators", .same, [``generators_1, ``SGen.ne, ``SGen.dir, ``generators_4, ``generators_5, ``generators_6, ``generators_6_cst], "items (1) to (6), for the empty environment"⟩,
  ⟨"lem:dichotomy", "Dichotomy", .same, [``static_dichotomy], ""⟩,
  ⟨"cor:selection", "Selection", .same, [``selection], ""⟩,
  ⟨"lem:canonical-forms", "Canonical forms", .same, [``canonical_arr, ``canonical_otup, ``canonical_tup], ""⟩,
  ⟨"app:lemma:term_context_agreement", "Context agreement", .same, [``SE.ctx], "environments that agree on the first k variables, for an expression that uses only these"⟩,
  ⟨"app:static_substitution", "Static Substitution", .variant, [``SE.subst, ``SE.substs], "for closed values, the only case that reduction uses; the paper substitutes any expression"⟩,
  ⟨"lem:progress", "Static Progress", .same, [``static_progress], ""⟩,
  ⟨"lem:preservation", "Static Preservation", .same, [``static_preservation], ""⟩,
  ⟨"app:thm:static-soundness", "Static Type Safety", .same, [``static_soundness, ``valTy_lamFree], "the second is the case of constants"⟩,
  ⟨"app:thm:omega-static-soundness", "ω-Static Type Safety", .same, [``omega_soundness, ``valTy_lamFree], ""⟩,
  ⟨"app:rem:static-theorems", "Remark, Theorems 2.3 and 2.4", .same, [``ValTy, ``valTy_lamFree], "its counterexample is `Examples.F_result_not_typed`"⟩,
  ⟨"def:enriched-weak", "Definition, enriched weak system", .same, [``WeakN, ``WeakE, ``weakN_iff], "stratified by depth instead of size"⟩,
  ⟨"rem:weak-negations", "Remark, rule (λ°¬)", .no, [], "examples that justify the rule"⟩,
  ⟨"lem:gradual-progress", "Progress", .same, [``progress], ""⟩,
  ⟨"lem:context-agreement-weak", "Context agreement", .same, [``Weak.ctx], "as for the static system"⟩,
  ⟨"lem:static-typing-imply-dynamic-typing", "Static typing implies dynamic typing", .same, [``Weak.dyn], ""⟩,
  ⟨"cor:dynamic-typing", "Corollary of the previous lemma", .same, [``Weak.andDyn], ""⟩,
  ⟨"lem:weak-totality", "Totality", .same, [``Weak.total], ""⟩,
  ⟨"lem:weak-substitution", "Substitution", .variant, [``Weak.subst, ``Weak.substs], "for closed values, the only case that reduction uses; the paper substitutes any expression"⟩,
  ⟨"lem:well-typedness-after-substitution", "Substitution by value", .variant, [``Weak.dyn, ``Weak.subst], "their composition, for closed values"⟩,
  ⟨"lem:weak-generators", "Weak generators", .same, [``weak_generators_1, ``weak_generators_2, ``weak_generators_3, ``weak_generators_4], "for the empty environment"⟩,
  ⟨"lem:weak-dichotomy", "Weak dichotomy", .same, [``weak_dichotomy], ""⟩,
  ⟨"lem:subject-reduction", "Subject Reduction", .same, [``subject_reduction], ""⟩,
  ⟨"lem:gradual-to-strong", "Gradual typing implies strong typing", .same, [``Typing.toWeak], ""⟩,
  ⟨"app:thm:gradual-soundness", "Gradual Soundness, in the enriched system", .same, [``weak_soundness, ``lamFree_weakJ], "the hypothesis is ⊢w, which contains ⊢g (`Typing.toWeak`)"⟩,
  ⟨"app:cor:gradual-soundness", "Corollary, shape of the value", .same, [``weak_soundness_shape, ``shape_cst], ""⟩,
  ⟨"app:cor:gradual-functions", "Corollary, returned functions", .same, [``weak_functions], "for any arity"⟩]

def compilation : List Entry := [
  ⟨"lem:guard-compilation", "Guard compilation", .same, [``guard_compilation, ``guard_compilation_succeeds], ""⟩,
  ⟨"", "Definition, per-component min/max", .same, [``Cand], "no label in the paper"⟩,
  ⟨"", "Definition, global min/max", .same, [``MinB, ``MaxB, ``TyLt], "no label in the paper"⟩]

def guards : List Entry := [
  ⟨"lem:guard-patterns", "Patterns", .variant, [``patterns_1, ``patterns_2, ``patterns_2_mat, ``tyEnv_le, ``envMem_updEnv, ``envMem_tyEnv], "items (1) to (4) and (6), on points; item (5) is immediate on points"⟩,
  ⟨"lem:guard-atoms", "Atoms", .variant, [``AType.eval, ``atom_iff], "on points; the second relates evaluation and reduction"⟩,
  ⟨"lem:guard-hulls", "Hulls", .variant, [``GA.correct], "only the part that is needed: the environments of a result are below Γ (`mono`, `smono`)"⟩,
  ⟨"cor:guard-dichotomy", "Relative dichotomy", .no, [], "not needed by the proof on points"⟩,
  ⟨"lem:safe-success-environment", "Safe/Success environments", .variant, [``GA.correct], "(G1) to (G4), on points"⟩,
  ⟨"lem:guard-clauses", "Clauses", .variant, [``Accepted.necessary, ``Accepted.sufficient], "not stated alone: the two lemmas give what the next ones need"⟩,
  ⟨"lem:guard-exclusion", "Exclusion", .variant, [``SeqAcc.exclusion], "on points"⟩,
  ⟨"lem:guard-exhaustive", "Exhaustiveness", .variant, [``SeqAcc.exhaustive], "on points"⟩,
  ⟨"lem:guard-environment", "Analysis and environments", .same, [``SeqAcc.exist], "item (2); item (1) holds by definition, since the analysis has no Γ here"⟩,
  ⟨"lem:guard-static", "Static lemmas, with guards", .same, [``SE.ctx, ``SE.subst, ``static_progress, ``static_preservation], "the same lemmas cover both languages"⟩,
  ⟨"lem:guard-weak", "Weak lemmas, with guards", .same, [``progress, ``Weak.ctx, ``Weak.dyn, ``Weak.total, ``Weak.subst, ``subject_reduction, ``Typing.toWeak], "the same lemmas cover both languages"⟩,
  ⟨"app:rem:inference", "Remark, inference", .same, [``Infer.typing, ``Has.interfaces, ``infer_static_soundness, ``infer_omega_soundness, ``infer_gradual_soundness, ``nested_premise, ``nested_untypable], "for one parameter; the last two are the counterexample"⟩]

def subtyping : List Entry := [
  ⟨"app:def:multi-arity", "Definition, multi-arity function spaces", .same, [``Fun], ""⟩,
  ⟨"lemma:function-interpretation", "Function spaces as finite parts", .same, [``fun_parts], ""⟩,
  ⟨"lem:multi-arity-diff", "Intersection of differences of products", .same, [``multi_arity_diff], ""⟩,
  ⟨"app:thm:set-containment-multi-arity", "Multi-arity Set-Containment", .same, [``multi_arity_containment, ``arrs_containment], ""⟩,
  ⟨"thm:arity-decide-acc", "Φₙ decides subtyping", .variant, [``phi_decides], "on sets only"⟩,
  ⟨"thm:arity-decide", "Φ'ₙ decides subtyping", .same, [``phi'_decides, ``phiTy_decides], "on sets, and on types"⟩,
  ⟨"app:def:strong-arrow", "Definition, strong arrows", .same, [``SArr, ``sarr_def], ""⟩,
  ⟨"lem:strong-intersection", "Intersection of strong arrows", .same, [``strong_intersection, ``strong_intersection_empty, ``strong_intersection_empty_mho], "the last two are for an empty family"⟩,
  ⟨"lem:powerset-intersection-criterion", "Powerset–intersection criterion", .same, [``parts_iff], ""⟩,
  ⟨"lem:exists-parts", "Union of finite parts", .same, [``exists_parts], ""⟩,
  ⟨"lem:strong-arrow", "Weak target, on sets", .same, [``strong_arrow], ""⟩,
  ⟨"lem:strong-product", "Codomain with a strong arrow, on sets", .same, [``strong_product], ""⟩,
  ⟨"lem:weak-product", "Codomain without strong arrow, on sets", .same, [``weak_product], ""⟩,
  ⟨"thm:strong-arrow-types", "Weak target", .same, [``strong_weak], "`weak_weak` is the case without strong arrow"⟩,
  ⟨"thm:strong-strong", "Strong target", .same, [``strong_strong], ""⟩,
  ⟨"thm:strong-no-strong-left", "Strong target, no strong arrow on the left", .same, [``weak_strong], ""⟩,
  ⟨"thm:algo-strong", "Subtyping with weak/strong arrows", .same, [``algo_strong, ``algo_weak], "the second is for P = ∅"⟩,
  ⟨"cor:one-strong", "One-strong target", .same, [``one_strong], ""⟩]

def index : List (String × List Entry) := [
  ("Main text", mainText), ("Appendix: soundness of Section 2", soundness),
  ("Appendix: guard compilation and order on types", compilation),
  ("Appendix: guard analysis and soundness of Section 3", guards),
  ("Appendix: subtyping (Section 4)", subtyping)]

/-- Every declaration of the index uses only the axioms of Lean's logic. -/
elab "#audit" : command => do
  for e in index.flatMap (·.2) do
    for d in e.decls do
      for a in ← collectAxioms d do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
          throwError "{d} uses the axiom {a}"
#audit

def Status.mark : Status → String
  | .same => "yes" | .variant => "variant" | .no => "no"

def markdown : String := Id.run do
  let mut s := "<!-- Generated by `lake env lean --run Index.lean > PAPER.md`; edit CoreElixir/Paper.lean. -->\n" ++
    "# Statements of the paper in Lean\n\n" ++
    "Names are in the namespace `CoreElixir`. **yes**: stated as in the paper, up to the conventions " ++
    "listed in `NOTES.md`; **variant**: proved in a different form, see the note; **no**: not formalized.\n"
  for (t, l) in index do
    s := s ++ s!"\n## {t}\n\n| Paper | Label | Formalized | Lean | Note |\n| --- | --- | --- | --- | --- |\n"
    for e in l do
      let ds := ", ".intercalate (e.decls.map fun d => s!"`{d.replacePrefix `CoreElixir .anonymous}`")
      s := s ++ s!"| {e.title} | {if e.label.isEmpty then "" else s!"`{e.label}`"} | {e.status.mark} | {ds} | {e.note} |\n"
  return s

end CoreElixir.Paper
