# An Introduction to the Theory of Groups — undergraduate rewrite: plan

## Objective
Rewrite Joseph J. Rotman's *An Introduction to the Theory of Groups* for
undergraduates in the rigor and style of Rotman's *An Introduction to
Homological Algebra*. LaTeX text, with Lean 4 code for each proof and example.

## Source
Affiliation: Mohammed V University in Rabat, Morocco
Source PDF: paper/reference-papers/An Introduction to the Theory of Groups (Rotman 1995).pdf

The real book is the fourth edition of Rotman's *An Introduction to the Theory
of Groups* (Graduate Texts in Mathematics 148, Springer, 1995). Its table of
contents matches the twelve chapters listed below. Statements and proofs are
checked against the PDF pages.

## Chapter map (Rotman, 4th ed., 1995)
| Ch | Rotman title | status |
|----|--------------|--------|
| 1  | Groups and Homomorphisms | planned |
| 2  | The Isomorphism Theorems | planned |
| 3  | Symmetric Groups and G-Sets | planned |
| 4  | The Sylow Theorems | planned |
| 5  | Normal Series | planned |
| 6  | Finite Direct Products | planned |
| 7  | Extensions and Cohomology | planned |
| 8  | Some Simple Linear Groups | planned |
| 9  | Permutations and the Mathieu Groups | planned |
| 10 | Abelian Groups | planned |
| 11 | Free Groups and Free Products | planned |
| 12 | The Word Problem | planned |

## Style guide (Rotman model)
- B2 US academic English: short sentences, one idea each (at most 30 words),
  common words, and modern mathematical terms.
- Motivate each definition with a concrete example first.
- State the hypotheses of every result in full. No "clearly".
- Give worked examples of each new notion.
- Put exercises after the section, with selected answers.
- This rewrite follows Rotman's plan. It does not follow Golan's *Torsion
  Theories* or Mac Lane's *Categories for the Working Mathematician*.

## Lean binding
- Every definition, theorem, proposition and example carries `\lean{Name}`.
- The declaration with that name lives in `lean/GroupTheoryBook/...`.
- The package `lean/` path-requires the shared `Research` library (one global
  Mathlib v4.36 and TauCeti). `.lake` is a symlink to the shared cache.
- Check with `bash tools/scripts/book/check-book.sh book/group-theory`
  and `lake build` in `lean/`.

Lean files: significant names
