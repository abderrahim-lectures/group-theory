# Corrections to Rotman's original text

Errors found in *An Introduction to the Theory of Groups* (4th ed., Graduate
Texts in Mathematics 148, Springer, 1995) and corrected in this rewrite are
listed here, with a remark at the place in the book.

## v0.3 (2026-12-18)

- No error in the original text was found in the figure pass.
  The rewrite adds 23 new figures (31 total) across Chapters 1--12,
  using a shared colorblind-friendly palette, and refers to each one
  in the surrounding text.

## v0.2 (2026-12-18)

- No error in the original text was found in the definition audit.
  The rewrite adds explicit prerequisites (rings, fields, vector spaces,
  matrices, determinants, polynomials, ideals, categories) with located
  citations to Dummit--Foote, Robinson, Shifrin--Adams and Mac Lane.
- Chapter 8 cites Appendix VI of Rotman for the existence and uniqueness of
  finite fields. This rewrite has no appendices, so the citations are now
  supplied by Dummit--Foote (Section 14.3) in the remark after the proof of
  Theorem 8.1. Chapter 10 cites Appendix IV for the axiom of choice; the
  citation is kept as a reference to the original book.
- v0.4 (2026-12-19): fixed LaTeX listings Unicode ordering (non-ASCII symbols adjacent to ASCII characters were moved by listings under LuaLaTeX); added a newunicodechar/literate table for all Lean code symbols in style/bookstyle.sty.
