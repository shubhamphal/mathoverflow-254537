# A Codimension-Two Obstruction to Invariant Tripartite Tensors in Unitary Irreducible Representations (MathOverflow 254537)

**Authors:** Shubham Milind Phal and Gemini (Google DeepMind)
**License:** Apache-2.0
**Toolchain:** `leanprover/lean4:v4.35.0-rc2` with Mathlib `v4.35.0-rc2`

## Overview

This repository contains a self-contained, axiom-clean Lean 4 formalization and companion AMS LaTeX paper (`paper/mathoverflow_254537.tex`, `paper/mathoverflow_254537.pdf`) resolving [MathOverflow question 254537](https://mathoverflow.net/questions/254537) (posed by Mark Van Raamsdonk on November 12, 2016 and revised on September 21, 2018) and the tripartite unitary representation dimension sufficiency question following Corollary 3.6 of J. Bryan, S. Leutheusser, Z. Reichstein, and M. Van Raamsdonk, *Locally Maximally Entangled States of Multipart Quantum Systems*, Quantum **3** (2019), 115 ([doi:10.22331/q-2019-01-06-115](https://doi.org/10.22331/q-2019-01-06-115), `arXiv:1801.03508`).

The question asks whether every triple $(a, b, c)$ of positive integers satisfying the tripartite locally maximally entangled (LME) dimension inequality
$$a^2 + b^2 + c^2 + \gcd(a, b, c)^2 \le a b c + \gcd(a, b)^2 + \gcd(a, c)^2 + \gcd(b, c)^2$$
(or its stronger unsquared variant $a^2 + b^2 + c^2 + \gcd(a, b, c) \le a b c + \gcd(a, b) + \gcd(a, c) + \gcd(b, c)$ from the 2018 MathOverflow revision) arises as the triple of dimensions of three irreducible unitary representations of a finite or compact group (equivalently, a closed subgroup $H \le U(a) \times U(b) \times U(c)$) whose tensor product admits a nonzero invariant vector.

We answer both versions in the **negative** via a universal codimension-two obstruction:

1. **Universal $(n, n, n^2 - 2)$ obstruction** (`Mathoverflow254537.not_realizable_codim_two`): For every $n \ge 3$ and every subgroup $H \le U(n) \times U(n) \times U(n^2 - 2)$ (not even assumed closed), the three restricted standard representations cannot all be irreducible and fix a nonzero vector in $(\mathbb{C}^n \otimes \mathbb{C}^n) \otimes \mathbb{C}^{n^2 - 2}$. Every $(n, n, n^2 - 2)$ with $n \ge 3$ satisfies the squared inequality strictly with slack $n^2 - 4 + \gcd(n, 2)^2 \ge 6$, beginning at $(3, 3, 7)$ ($68 < 74$), and satisfies the unsquared inequality with slack $n - 4 + \gcd(n, 2) \ge 0$ (strictly positive for all $n \ge 4$, including $(4, 4, 14)$ and the all-prime triple $(5, 5, 23)$).
2. **Disproof of both sufficiency criteria** (`Mathoverflow254537.mathoverflow_254537`, `Mathoverflow254537.mathoverflow_254537_unsquared`): Neither the squared LME criterion nor the verbatim unsquared criterion implies realizability, even under strict inequality.
3. **Sharpness and complete $(3, 3, c)$ classification** (`Mathoverflow254537.realizable_two_two_two`, `Mathoverflow254537.realizable_codim_zero`, `Mathoverflow254537.realizable_codim_one`, `Mathoverflow254537.realizable_three_three_iff`): $(2, 2, 2)$ is realizable (via $S_3$), $(n, n, n^2)$ is realizable for all $n \ge 1$ (via $U(n) \times U(n)$), $(n, n, n^2 - 1)$ is realizable for all $n \ge 2$ (via $U(n)$ acting on $\mathfrak{sl}_n(\mathbb{C})$), and for $1 \le c \le 9$ the triple $(3, 3, c)$ is realizable if and only if $c \ne 7$ (including explicit icosahedral $A_5 \le \mathrm{SO}(3) \times \mathrm{SO}(3)$ constructions for $c = 4, 5$, and correcting a remark on p. 22 of Quantum **3**, 115, 2019).

## Repository Layout

| Path | Description |
| :--- | :--- |
| `Mathoverflow254537.lean` | Complete self-contained Lean 4 proof (6,367 lines, 7 selective Mathlib imports) |
| `Challenge.lean` | Pure-Mathlib statement module (89 lines) for independent `comparator` verification |
| `Solution.lean` | Solution entry point importing `Mathoverflow254537` |
| `comparator.json` | Configuration verifying all 7 exported theorems with `propext`, `Classical.choice`, `Quot.sound` |
| `paper/mathoverflow_254537.tex` | Companion AMS LaTeX paper (15 pages) |
| `paper/mathoverflow_254537.pdf` | Compiled PDF of the companion paper |
| `formalization.yaml` | Schema-validated `formalization.yaml` (`v0.4`) metadata |

## Verification

```bash
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
python3 scripts/check-lean-sources.py
```

Every exported theorem uses only the standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, zero custom axioms, zero computational reflection (`decide` / `native_decide`), and zero `maxHeartbeats` overrides.
