# $Z_2$ cannot prove that the first-row periods are unbounded · [中文版](README.zh-CN.md)

Let $p_m$ be the period of the row with left argument $1$ in the ordinary binary Laver table with $2^m$ elements. Even with comprehension for every formula, full second-order arithmetic cannot prove that these periods are unbounded.

$$
Z_2 \nvdash \forall k\in\mathbb N\;\exists m\ge 1\quad p_m\ge 2^k.
$$

The Lean statement says that the displayed sentence has no Hilbert derivation in $Z_2$. It encodes the period as the first positive column at which the row takes the value zero. The proof uses ordinary finite tables and the Bashicu Matrix System (BMS). It requires no large-cardinal axiom. [Detailed proof in English](proof.md) · [Final Lean theorem](lean/OrdinaryPeriodUnprovable.lean#L89) · [Identification of the arithmetic sentence](lean/PeriodCertificate.lean#L191)

## How the contradiction works

A proposed proof would supply a fixed BMS matrix that controls the search for periods in finite tables. The tables themselves bound the length of a controlled descent from that matrix. Starting the very same search at a sufficiently large input forces it to last at least as long as this strict upper bound. [From a proof to a matrix](lean/Z2Controlled.lean#L47) · [Length bound from the tables](lean/AtlasUpper.lean#L36) · [The finite search](lean/FiniteSearch.lean)

The finite-table bound grew out of the BLP construction of `@test_alpha0` and the googology community’s analysis of BMS inside BLP. The proof uses the compiler from Adam P. Goucher’s ordinal analysis of $Z_2$, which builds on Rachel Hunter’s work on BMS. [BLP paper](https://arxiv.org/abs/2501.06733) · [BLP tower bound](../laver_table_lower_bounds/01-blp-tower.md) · [Goucher’s explanation](https://mathoverflow.net/questions/518288/is-the-order-type-of-the-bashicu-matrix-system-the-proof-theoretic-ordinal-of-z#answers) · [Hunter’s paper](https://arxiv.org/abs/2307.04606)

## Reproduce the Lean check

From the root of this repository, with Python 3.9+ and an Elan installation providing Lean 4.33.1, run

~~~sh
cd first-row-unprovability/lean
python check.py
~~~

On the first run the script fetches the pinned mathlib dependencies and Goucher’s source archive. It verifies the archive’s SHA-256, builds the proof using the finite-table sources in this repository, prints the axiom dependencies and replays eight modules with `leanchecker`. The final theorem uses `propext`, `Classical.choice` and `Quot.sound`. For an offline run with matching dependencies, `python check.py --help` lists the local path options. [Build script](lean/check.py) · [Pinned compiler](https://github.com/apgoucher/z2_eq_bm4/tree/fd800eccc0d345f9d23dddbe86781d92c0de86b0) · [Local witness choices](lean/controlled_sources.py)

The compiler and the finite-table development each carry a BMS implementation. Two Lean lemmas identify their numerical expansion functions with one shared definition, so the bounds apply to the same sequence of matrices. [Compiler side](lean/Fidelity.lean) · [Finite-table side](lean/AtlasFidelity.lean) · [Shared definition](lean/BM4Shared.lean) · [Source notice](lean/BM4Source-NOTICE) · [Verification record](lean/verification.txt)
