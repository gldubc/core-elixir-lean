# Mechanizing the theory of the Elixir type system

This is a mechanization in Lean of the language and the type system formalizing Elixir, in ["Guard Analysis and Safe Erasure Gradual Typing: a Type System for Elixir"](https://arxiv.org/abs/2408.14345). The syntax and the typing rules are formalized, and all the main theorems are proved. No errors or discrepancies within the paper's system were found!

## What is proved

Soundness of the static, gradual or weak judgments of the type system. The precision of the guard analysis is proven as well.

[PAPER.md](PAPER.md) links each statement of the paper to its Lean counterpart.

## Not covered

Recursive types.

## Building

Lean 4.36.0, without Mathlib. With [elan](https://github.com/leanprover/elan) installed:

    lake build

## How it was made

I proved the theorems on paper, then Claude formalized them in Lean, sometimes with different proofs. I reviewed the translation of the language and typing rules in Lean, as well as the statements of the theorems.

[NOTES.md](NOTES.md), written by Claude, describes the files and the differences between the Lean definitions and the paper.

## Audience and contact

I am unsure who would benefit from this. It does serve as a certificate of the exactness of our paper. [Get in touch](https://gldubc.github.io/) if you found this interesting!

## Paper

Giuseppe Castagna and Guillaume Duboc. *Guard Analysis and Safe Erasure Gradual Typing: a Type System for Elixir*. Logical Methods in Computer Science, volume 22, issue 4, paper 31, 2026. [arXiv:2408.14345](https://arxiv.org/abs/2408.14345)

## License

[Apache 2.0](LICENSE)
