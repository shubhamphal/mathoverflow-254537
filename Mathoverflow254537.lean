module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Tactic.FinCases

/-!
# Disproof of Sufficiency of the LME Dimension Criterion for Unitary Irreducibles (MO 254537)

MathOverflow question 254537 (`https://mathoverflow.net/questions/254537`), asked by `Mark`
(`https://mathoverflow.net/users/38386/mark`, Mark Van Raamsdonk) on `2016-11-12` and updated on
`2018-09-21` (see also Jim Bryan, Samuel Leutheusser, Zinovy Reichstein, and Mark Van Raamsdonk,
*Locally Maximally Entangled States of Multipart Quantum Systems*, Quantum **3**, 115 (2019),
`https://doi.org/10.22331/q-2019-01-06-115`, `arXiv:1801.03508v3`, Corollary 3.6 and the following
paragraph on pp. 21-22), asks whether for every triple `(a, b, c)` of positive integers satisfying
the tripartite locally maximally entangled (LME) dimension inequality
`a^2 + b^2 + c^2 + gcd(a, b, c)^2 <= a * b * c + gcd(a, b)^2 + gcd(a, c)^2 + gcd(b, c)^2`
(written without squares on the gcd terms in the MathOverflow update) there exists a finite or
compact group `G` (equivalently, a closed subgroup `H <= U(a) x U(b) x U(c)`) with irreducible
unitary representations of dimensions `a`, `b`, `c` whose tensor product contains a nonzero
invariant vector.

We answer this question in the **negative** via an infinite codimension-two obstruction:

1. **Universal `(n, n, n^2 - 2)` obstruction** (`not_realizable_codim_two`): For every `n >= 3`
   and *every* subgroup `H <= U(n) x U(n) x U(n^2 - 2)` (not even assumed closed), if the three
   factor representations `rho_a`, `rho_b`, `rho_c` are irreducible, then `(rho_a (x) rho_b) (x)
   rho_c` admits no nonzero `H`-invariant vector. Meanwhile, `(n, n, n^2 - 2)` satisfies the LME
   `dimensionCriterion` strictly for every `n >= 3` (with slack at least `n^2 - 3 >= 6`, beginning
   at `(3, 3, 7)`) and also satisfies the verbatim unsquared-gcd inequality for every `n >= 3`
   (with equality at `(3, 3, 7)` and strict inequality for every `n >= 4`, including `(4, 4, 14)`
   and the all-prime triple `(5, 5, 23)`).
2. **Main disproofs** (`mathoverflow_254537` and `mathoverflow_254537_unsquared`):
   Both the tripartite LME dimension criterion and its verbatim unsquared-gcd variant
   fail to be sufficient for tripartite irreducible unitary realization, even under strict
   inequality.
3. **Sharpness and complete `(3, 3, c)` classification** (`realizable_two_two_two`,
   `realizable_codim_zero`, `realizable_codim_one`, `realizable_three_three_iff`):
   The threshold `n >= 3` is sharp (`(2, 2, 2)` is realized by `S_3`), the adjacent codimensions
   `(n, n, n^2)` (`n >= 1`) and `(n, n, n^2 - 1)` (`n >= 2`) are always realizable (via
   `U(n) x U(n)` and `U(n)`), and for `1 <= c <= 9` the triple `(3, 3, c)` is realizable if and
   only if `c != 7` (which also corrects a computational remark on p. 22 of Quantum **3**, 115
   (2019) asserting realizability of `(3, 3, c)` for all `3 <= c <= 9`).
-/

namespace Mathoverflow254537

open scoped Matrix TensorProduct

/-! ### Section 1: Sesquilinear and Frobenius inner products, unitary matrices, Schur's lemma -/

private abbrev CMat (m n : ℕ) := Matrix (Fin m) (Fin n) ℂ
private abbrev CVec (n : ℕ) := Fin n → ℂ

private def vecIP {n : ℕ} (u v : CVec n) : ℂ :=
  ∑ i : Fin n, star (u i) * v i

private def matIP {m n : ℕ} (X Y : CMat m n) : ℂ :=
  (Xᴴ * Y).trace

private lemma matIP_eq_sum {m n : ℕ} (X Y : CMat m n) :
    matIP X Y = ∑ i : Fin m, ∑ j : Fin n, star (X i j) * Y i j := by
  simp only [matIP, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact Finset.sum_comm

private lemma vecIP_add_right {n : ℕ} (u v w : CVec n) :
    vecIP u (v + w) = vecIP u v + vecIP u w := by
  simp only [vecIP, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma vecIP_smul_right {n : ℕ} (c : ℂ) (u v : CVec n) :
    vecIP u (c • v) = c * vecIP u v := by
  simp only [vecIP, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma vecIP_smul_left {n : ℕ} (c : ℂ) (u v : CVec n) :
    vecIP (c • u) v = star c * vecIP u v := by
  simp only [vecIP, Pi.smul_apply, smul_eq_mul, star_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma vecIP_conj_symm {n : ℕ} (u v : CVec n) :
    star (vecIP u v) = vecIP v u := by
  simp only [vecIP, star_sum, star_mul, star_star, mul_comm]

private lemma vecIP_zero_right {n : ℕ} (u : CVec n) : vecIP u 0 = 0 := by
  simp [vecIP]

private lemma vecIP_zero_left {n : ℕ} (v : CVec n) : vecIP 0 v = 0 := by
  simp [vecIP]

private lemma vecIP_mulVec_left {m n : ℕ} (M : CMat m n) (u : CVec m) (v : CVec n) :
    vecIP (Mᴴ *ᵥ u) v = vecIP u (M *ᵥ v) := by
  simp only [vecIP, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul,
    star_star, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma star_mul_self_eq_normSq (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj]

private lemma vecIP_self_eq_ofReal {n : ℕ} (u : CVec n) :
    vecIP u u = ((∑ i : Fin n, Complex.normSq (u i) : ℝ) : ℂ) := by
  simp only [vecIP, star_mul_self_eq_normSq, Complex.ofReal_sum]

private lemma vecIP_self_re {n : ℕ} (u : CVec n) :
    (vecIP u u).re = ∑ i : Fin n, Complex.normSq (u i) := by
  rw [vecIP_self_eq_ofReal, Complex.ofReal_re]

private lemma vecIP_self_re_nonneg {n : ℕ} (u : CVec n) : 0 ≤ (vecIP u u).re := by
  rw [vecIP_self_re]
  exact Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (u i)

private lemma vecIP_self_eq_zero {n : ℕ} {u : CVec n} : vecIP u u = 0 ↔ u = 0 := by
  constructor
  · intro h
    have hre : ∑ i : Fin n, Complex.normSq (u i) = 0 := by
      rw [← vecIP_self_re, h, Complex.zero_re]
    funext i
    have hi : Complex.normSq (u i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg (u j)).mp hre i
        (Finset.mem_univ i)
    exact Complex.normSq_eq_zero.mp hi
  · rintro rfl
    exact vecIP_zero_left 0

private lemma vecIP_self_re_pos {n : ℕ} {u : CVec n} (hu : u ≠ 0) : 0 < (vecIP u u).re := by
  rcases lt_or_eq_of_le (vecIP_self_re_nonneg u) with h | h
  · exact h
  · exfalso
    apply hu
    apply vecIP_self_eq_zero.mp
    rw [vecIP_self_eq_ofReal, ← vecIP_self_re, ← h, Complex.ofReal_zero]

private lemma matIP_add_right {m n : ℕ} (X Y Z : CMat m n) :
    matIP X (Y + Z) = matIP X Y + matIP X Z := by
  simp only [matIP, Matrix.mul_add, Matrix.trace_add]

private lemma matIP_add_left {m n : ℕ} (X Y Z : CMat m n) :
    matIP (X + Y) Z = matIP X Z + matIP Y Z := by
  simp only [matIP, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add]

private lemma matIP_smul_right {m n : ℕ} (c : ℂ) (X Y : CMat m n) :
    matIP X (c • Y) = c * matIP X Y := by
  simp [matIP, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

private lemma matIP_smul_left {m n : ℕ} (c : ℂ) (X Y : CMat m n) :
    matIP (c • X) Y = star c * matIP X Y := by
  simp [matIP, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

private lemma matIP_zero_right {m n : ℕ} (X : CMat m n) : matIP X 0 = 0 := by
  simp [matIP]

private lemma matIP_zero_left {m n : ℕ} (Y : CMat m n) : matIP 0 Y = 0 := by
  simp [matIP]

private lemma matIP_sub_right {m n : ℕ} (X Y Z : CMat m n) :
    matIP X (Y - Z) = matIP X Y - matIP X Z := by
  simp only [matIP, Matrix.mul_sub, Matrix.trace_sub]

private lemma matIP_conj_symm {m n : ℕ} (X Y : CMat m n) :
    star (matIP X Y) = matIP Y X := by
  simp only [matIP_eq_sum, star_sum, star_mul, star_star, mul_comm]

private lemma matIP_self_eq_ofReal {m n : ℕ} (X : CMat m n) :
    matIP X X = ((∑ i : Fin m, ∑ j : Fin n, Complex.normSq (X i j) : ℝ) : ℂ) := by
  simp only [matIP_eq_sum, star_mul_self_eq_normSq, Complex.ofReal_sum]

private lemma matIP_self_re {m n : ℕ} (X : CMat m n) :
    (matIP X X).re = ∑ i : Fin m, ∑ j : Fin n, Complex.normSq (X i j) := by
  rw [matIP_self_eq_ofReal, Complex.ofReal_re]

private lemma matIP_self_re_nonneg {m n : ℕ} (X : CMat m n) : 0 ≤ (matIP X X).re := by
  rw [matIP_self_re]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg (X i j)

private lemma matIP_self_eq_zero {m n : ℕ} {X : CMat m n} : matIP X X = 0 ↔ X = 0 := by
  constructor
  · intro h
    have hre : ∑ i : Fin m, ∑ j : Fin n, Complex.normSq (X i j) = 0 := by
      rw [← matIP_self_re, h, Complex.zero_re]
    ext i j
    have hi : ∑ k : Fin n, Complex.normSq (X i k) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
        Finset.sum_nonneg fun b _ => Complex.normSq_nonneg (X a b)).mp hre i (Finset.mem_univ i)
    have hij : Complex.normSq (X i j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ => Complex.normSq_nonneg (X i b)).mp hi j
        (Finset.mem_univ j)
    exact Complex.normSq_eq_zero.mp hij
  · rintro rfl
    exact matIP_zero_left 0

private lemma matIP_self_re_pos {m n : ℕ} {X : CMat m n} (hX : X ≠ 0) :
    0 < (matIP X X).re := by
  rcases lt_or_eq_of_le (matIP_self_re_nonneg X) with h | h
  · exact h
  · exfalso
    apply hX
    apply matIP_self_eq_zero.mp
    rw [matIP_self_eq_ofReal, ← matIP_self_re, ← h, Complex.ofReal_zero]

private lemma conjTranspose_mul_self_eq_zero {n : ℕ} {X : CMat n n} :
    Xᴴ * X = 0 ↔ X = 0 := by
  constructor
  · intro h
    apply matIP_self_eq_zero.mp
    simp [matIP, h]
  · rintro rfl
    simp

private lemma unitary_conj_mul {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    (U : CMat n n)ᴴ * (U : CMat n n) = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2

private lemma unitary_mul_conj {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    (U : CMat n n) * (U : CMat n n)ᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2

private lemma unitary_transpose_mul_map_star {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    (U : CMat n n)ᵀ * (U : CMat n n).map star = 1 := by
  have h := congrArg Matrix.transpose (unitary_conj_mul U)
  have hct : ((U : CMat n n)ᴴ)ᵀ = (U : CMat n n).map star := rfl
  rw [Matrix.transpose_mul, hct, Matrix.transpose_one] at h
  exact h

private lemma unitary_map_star_mul_transpose {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    (U : CMat n n).map star * (U : CMat n n)ᵀ = 1 := by
  have h := congrArg Matrix.transpose (unitary_mul_conj U)
  have hct : ((U : CMat n n)ᴴ)ᵀ = (U : CMat n n).map star := rfl
  rw [Matrix.transpose_mul, hct, Matrix.transpose_one] at h
  exact h

private lemma conjTranspose_transpose_eq_map_star {m n : ℕ} (M : CMat m n) :
    (Mᵀ)ᴴ = M.map star := by
  ext i j
  rfl

private lemma conjTranspose_map_star_eq_transpose {m n : ℕ} (M : CMat m n) :
    (M.map star)ᴴ = Mᵀ := by
  ext i j
  simp

/-- Action `X |-> U * X * V^T` of a pair of unitary matrices on `m x n` matrices. -/
private def matAct {m n : ℕ} (U : Matrix.unitaryGroup (Fin m) ℂ)
    (V : Matrix.unitaryGroup (Fin n) ℂ) (X : CMat m n) : CMat m n :=
  (U : CMat m m) * X * (V : CMat n n)ᵀ

private lemma matIP_matAct {m n : ℕ} (U : Matrix.unitaryGroup (Fin m) ℂ)
    (V : Matrix.unitaryGroup (Fin n) ℂ) (X Y : CMat m n) :
    matIP (matAct U V X) (matAct U V Y) = matIP X Y := by
  simp only [matIP, matAct, Matrix.conjTranspose_mul, conjTranspose_transpose_eq_map_star]
  have h1 : (V : CMat n n).map star * Xᴴ * (U : CMat m m)ᴴ *
      ((U : CMat m m) * Y * (V : CMat n n)ᵀ) =
      (V : CMat n n).map star * (Xᴴ * Y) * (V : CMat n n)ᵀ := by
    calc (V : CMat n n).map star * Xᴴ * (U : CMat m m)ᴴ *
          ((U : CMat m m) * Y * (V : CMat n n)ᵀ)
        = (V : CMat n n).map star * (Xᴴ * (((U : CMat m m)ᴴ * (U : CMat m m)) * Y)) *
            (V : CMat n n)ᵀ := by simp only [Matrix.mul_assoc]
      _ = (V : CMat n n).map star * (Xᴴ * Y) * (V : CMat n n)ᵀ := by
            rw [unitary_conj_mul U, Matrix.one_mul]
  rw [← Matrix.mul_assoc ((V : CMat n n).map star), h1, Matrix.trace_mul_cycle,
    ← Matrix.mul_assoc, unitary_transpose_mul_map_star V, Matrix.one_mul]

/-- Orthogonal complement in `CVec n` with respect to `vecIP`. -/
private def vecOrth {n : ℕ} (E : Submodule ℂ (CVec n)) : Submodule ℂ (CVec n) where
  carrier := {w | ∀ v ∈ E, vecIP v w = 0}
  zero_mem' := fun v _ => vecIP_zero_right v
  add_mem' := fun ha hb v hv => by rw [vecIP_add_right, ha v hv, hb v hv, add_zero]
  smul_mem' := fun c _ ha v hv => by rw [vecIP_smul_right, ha v hv, mul_zero]

private lemma disjoint_vecOrth {n : ℕ} (E : Submodule ℂ (CVec n)) :
    Disjoint E (vecOrth E) := by
  rw [Submodule.disjoint_def]
  intro v hv hvo
  exact vecIP_self_eq_zero.mp (hvo v hv)

/-- Construct an orthonormal basis of any subspace `E <= CVec n` by induction on `finrank`. -/
private lemma exists_vec_onb {n : ℕ} :
    ∀ (k : ℕ) (E : Submodule ℂ (CVec n)), Module.finrank ℂ E = k →
      ∃ b : Fin k → CVec n, (∀ i, b i ∈ E) ∧
        (∀ i j, vecIP (b i) (b j) = if i = j then 1 else 0) := by
  intro k
  induction k with
  | zero =>
    intro E _
    exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    intro E hk
    have hpos : 0 < Module.finrank ℂ E := by omega
    obtain ⟨⟨v, hvE⟩, hvne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
    have hv0 : v ≠ 0 := fun h => hvne (Subtype.ext h)
    have hre : 0 < (vecIP v v).re := vecIP_self_re_pos hv0
    let s : ℝ := Real.sqrt (vecIP v v).re
    have hs : 0 < s := Real.sqrt_pos.mpr hre
    let u : CVec n := ((s⁻¹ : ℝ) : ℂ) • v
    have huE : u ∈ E := E.smul_mem _ hvE
    have huu : vecIP u u = 1 := by
      rw [vecIP_smul_left, vecIP_smul_right, Complex.star_def, Complex.conj_ofReal, ← mul_assoc,
        ← Complex.ofReal_mul, vecIP_self_eq_ofReal, ← vecIP_self_re, ← Complex.ofReal_mul]
      have hss : s⁻¹ * s⁻¹ * (vecIP v v).re = 1 := by
        have hsq : s * s = (vecIP v v).re := Real.mul_self_sqrt (le_of_lt hre)
        field_simp [ne_of_gt hs]
        linarith
      rw [hss, Complex.ofReal_one]
    let φ : E →ₗ[ℂ] ℂ :=
      { toFun := fun x => vecIP u x.1
        map_add' := fun x y => vecIP_add_right u x.1 y.1
        map_smul' := fun c x => by simp [vecIP_smul_right] }
    let E' : Submodule ℂ (CVec n) := (LinearMap.ker φ).map E.subtype
    have hrange : Module.finrank ℂ (LinearMap.range φ) = 1 := by
      have hsurj : LinearMap.range φ = ⊤ := by
        rw [Submodule.eq_top_iff']
        intro c
        refine ⟨c • ⟨u, huE⟩, ?_⟩
        simp [φ, vecIP_smul_right, huu]
      rw [hsurj, finrank_top, Module.finrank_self]
    have hker : Module.finrank ℂ (LinearMap.ker φ) = k := by
      have hrn := LinearMap.finrank_range_add_finrank_ker φ
      omega
    have hE' : Module.finrank ℂ E' = k := by
      rw [Submodule.finrank_map_subtype_eq, hker]
    obtain ⟨b', hb'E, hb'o⟩ := ih E' hE'
    refine ⟨Fin.cons u b', ?_, ?_⟩
    · intro i
      refine Fin.cases huE (fun j => ?_) i
      rcases hb'E j with ⟨x, _, hxj⟩
      simp [← hxj]
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp [huu]
        · rcases hb'E j' with ⟨x, hx, hxj⟩
          have hux : vecIP u (b' j') = 0 := by
            rw [← hxj]
            exact hx
          simp [Fin.cons_zero, Fin.cons_succ, hux, Fin.succ_ne_zero, eq_comm]
      · refine Fin.cases ?_ (fun j' => ?_) j
        · rcases hb'E i' with ⟨x, hx, hxi⟩
          have hux : vecIP (b' i') u = 0 := by
            rw [← vecIP_conj_symm, ← hxi]
            have : vecIP u x.1 = 0 := hx
            simp [this]
          simpa [Fin.cons_zero, Fin.cons_succ] using hux
        · simpa [Fin.cons_succ] using hb'o i' j'

private lemma isCompl_vecOrth {n : ℕ} (E : Submodule ℂ (CVec n)) :
    IsCompl E (vecOrth E) := by
  refine ⟨disjoint_vecOrth E, codisjoint_iff.mpr ?_⟩
  rw [eq_top_iff]
  intro w _
  obtain ⟨b, hbE, hbo⟩ := exists_vec_onb (Module.finrank ℂ E) E rfl
  let p : CVec n := ∑ i, vecIP (b i) w • b i
  have hpE : p ∈ E := Submodule.sum_mem E fun i _ => E.smul_mem _ (hbE i)
  have hspan : Submodule.span ℂ (Set.range b) = E := by
    have hle : Submodule.span ℂ (Set.range b) ≤ E := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hbE i
    have hli : LinearIndependent ℂ b := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have hi : vecIP (b i) (∑ j, g j • b j) = 0 := by rw [hg, vecIP_zero_right]
      simp only [vecIP, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi
      have hi2 : ∑ j, g j * vecIP (b i) (b j) = 0 := by
        rw [← hi]
        simp only [vecIP, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring
      simpa [hbo] using hi2
    exact Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_eq_card hli, Fintype.card_fin])
  have hwo : w - p ∈ vecOrth E := by
    intro v hv
    rw [← hspan] at hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨i, rfl⟩
      have h1 : vecIP (b i) (w - p) = vecIP (b i) w - vecIP (b i) p := by
        rw [sub_eq_add_neg, vecIP_add_right]
        have : vecIP (b i) (-p) = -vecIP (b i) p := by
          simpa using vecIP_smul_right (-1 : ℂ) (b i) p
        rw [this, ← sub_eq_add_neg]
      have h2 : vecIP (b i) p = vecIP (b i) w := by
        have hsum : ∀ (s : Finset (Fin (Module.finrank ℂ E))),
            vecIP (b i) (∑ j ∈ s, vecIP (b j) w • b j) =
              ∑ j ∈ s, vecIP (b j) w * vecIP (b i) (b j) := by
          intro s
          induction s using Finset.cons_induction with
          | empty => simp [vecIP_zero_right]
          | cons a s has ihs =>
            rw [Finset.sum_cons, Finset.sum_cons, vecIP_add_right, vecIP_smul_right, ihs]
        simpa [p, hbo] using hsum Finset.univ
      rw [h1, h2, sub_self]
    · exact vecIP_zero_left _
    · intro x y _ _ hx hy
      have : vecIP (x + y) (w - p) = vecIP x (w - p) + vecIP y (w - p) := by
        simp only [vecIP, Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib]
      rw [this, hx, hy, add_zero]
    · intro c x _ hx
      rw [vecIP_smul_left, hx, mul_zero]
  have hw : p + (w - p) = w := add_sub_cancel p w
  rw [← hw]
  exact Submodule.add_mem_sup hpE hwo

/-- Orthogonal complement in `CMat m n` with respect to `matIP`. -/
private def matOrth {m n : ℕ} (S : Submodule ℂ (CMat m n)) : Submodule ℂ (CMat m n) where
  carrier := {Y | ∀ X ∈ S, matIP X Y = 0}
  zero_mem' := fun X _ => matIP_zero_right X
  add_mem' := fun ha hb X hX => by rw [matIP_add_right, ha X hX, hb X hX, add_zero]
  smul_mem' := fun c _ ha X hX => by rw [matIP_smul_right, ha X hX, mul_zero]

private lemma exists_mat_onb {m n : ℕ} :
    ∀ (k : ℕ) (S : Submodule ℂ (CMat m n)), Module.finrank ℂ S = k →
      ∃ B : Fin k → CMat m n, (∀ i, B i ∈ S) ∧
        (∀ i j, matIP (B i) (B j) = if i = j then 1 else 0) := by
  intro k
  induction k with
  | zero =>
    intro S _
    exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    intro S hk
    have hpos : 0 < Module.finrank ℂ S := by omega
    obtain ⟨⟨X, hXS⟩, hXne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
    have hX0 : X ≠ 0 := fun h => hXne (Subtype.ext h)
    have hre : 0 < (matIP X X).re := matIP_self_re_pos hX0
    let s : ℝ := Real.sqrt (matIP X X).re
    have hs : 0 < s := Real.sqrt_pos.mpr hre
    let A : CMat m n := ((s⁻¹ : ℝ) : ℂ) • X
    have hAS : A ∈ S := S.smul_mem _ hXS
    have hAA : matIP A A = 1 := by
      rw [matIP_smul_left, matIP_smul_right, Complex.star_def, Complex.conj_ofReal, ← mul_assoc,
        ← Complex.ofReal_mul, matIP_self_eq_ofReal, ← matIP_self_re, ← Complex.ofReal_mul]
      have hss : s⁻¹ * s⁻¹ * (matIP X X).re = 1 := by
        have hsq : s * s = (matIP X X).re := Real.mul_self_sqrt (le_of_lt hre)
        field_simp [ne_of_gt hs]
        linarith
      rw [hss, Complex.ofReal_one]
    let φ : S →ₗ[ℂ] ℂ :=
      { toFun := fun Y => matIP A Y.1
        map_add' := fun Y Z => matIP_add_right A Y.1 Z.1
        map_smul' := fun c Y => by simp [matIP_smul_right] }
    let S' : Submodule ℂ (CMat m n) := (LinearMap.ker φ).map S.subtype
    have hrange : Module.finrank ℂ (LinearMap.range φ) = 1 := by
      have hsurj : LinearMap.range φ = ⊤ := by
        rw [Submodule.eq_top_iff']
        intro c
        refine ⟨c • ⟨A, hAS⟩, ?_⟩
        simp [φ, matIP_smul_right, hAA]
      rw [hsurj, finrank_top, Module.finrank_self]
    have hS' : Module.finrank ℂ S' = k := by
      rw [Submodule.finrank_map_subtype_eq]
      have hrn := LinearMap.finrank_range_add_finrank_ker φ
      omega
    obtain ⟨B', hB'S, hB'o⟩ := ih S' hS'
    refine ⟨Fin.cons A B', ?_, ?_⟩
    · intro i
      refine Fin.cases hAS (fun j => ?_) i
      rcases hB'S j with ⟨Y, _, hYj⟩
      simp [← hYj]
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp [hAA]
        · rcases hB'S j' with ⟨Y, hY, hYj⟩
          have hAY : matIP A (B' j') = 0 := by rw [← hYj]; exact hY
          simp [Fin.cons_zero, Fin.cons_succ, hAY, Fin.succ_ne_zero, eq_comm]
      · refine Fin.cases ?_ (fun j' => ?_) j
        · rcases hB'S i' with ⟨Y, hY, hYi⟩
          have hYA : matIP (B' i') A = 0 := by
            rw [← matIP_conj_symm, ← hYi]
            have : matIP A Y.1 = 0 := hY
            simp [this]
          simp [hYA]
        · simpa [Fin.cons_succ] using hB'o i' j'

private lemma matIP_sum_right {m n : ℕ} {ι : Type*} (s : Finset ι) (X : CMat m n)
    (f : ι → CMat m n) :
    matIP X (∑ i ∈ s, f i) = ∑ i ∈ s, matIP X (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [matIP_zero_right]
  | insert a s has ih => rw [Finset.sum_insert has, Finset.sum_insert has, matIP_add_right, ih]

private lemma mat_onb_li {m n k : ℕ} {B : Fin k → CMat m n}
    (hbo : ∀ i j, matIP (B i) (B j) = if i = j then 1 else 0) :
    LinearIndependent ℂ B := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hi : matIP (B i) (∑ j, g j • B j) = 0 := by rw [hg, matIP_zero_right]
  rw [matIP_sum_right] at hi
  simp only [matIP_smul_right, hbo, mul_ite, mul_one, mul_zero] at hi
  simpa using hi

private lemma mat_onb_expand {m n k : ℕ} {S : Submodule ℂ (CMat m n)} {B : Fin k → CMat m n}
    (hBS : ∀ i, B i ∈ S) (hbo : ∀ i j, matIP (B i) (B j) = if i = j then 1 else 0)
    (hk : Module.finrank ℂ S = k) {X : CMat m n} (hX : X ∈ S) :
    X = ∑ i : Fin k, matIP (B i) X • B i := by
  have hspan : Submodule.span ℂ (Set.range B) = S := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨i, rfl⟩; exact hBS i
    · rw [finrank_span_eq_card (mat_onb_li hbo), Fintype.card_fin, hk]
  rw [← hspan, Submodule.mem_span_range_iff_exists_fun] at hX
  rcases hX with ⟨c, rfl⟩
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [matIP_sum_right]
  simp [matIP_smul_right, hbo]

private lemma isCompl_matOrth {m n : ℕ} (S : Submodule ℂ (CMat m n)) :
    IsCompl S (matOrth S) := by
  have hdisj : Disjoint S (matOrth S) := by
    rw [Submodule.disjoint_def]
    intro X hXS hXo
    exact matIP_self_eq_zero.mp (hXo X hXS)
  refine ⟨hdisj, codisjoint_iff.mpr ?_⟩
  rw [eq_top_iff]
  intro Y _
  obtain ⟨B, hBS, hbo⟩ := exists_mat_onb (Module.finrank ℂ S) S rfl
  let P : CMat m n := ∑ i, matIP (B i) Y • B i
  have hPS : P ∈ S := Submodule.sum_mem S fun i _ => S.smul_mem _ (hBS i)
  have hYo : Y - P ∈ matOrth S := by
    intro X hX
    rw [mat_onb_expand hBS hbo rfl hX]
    have hsum : ∀ s : Finset (Fin (Module.finrank ℂ S)),
        matIP (∑ i ∈ s, matIP (B i) X • B i) (Y - P) =
          ∑ i ∈ s, star (matIP (B i) X) * matIP (B i) (Y - P) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp [matIP_zero_left]
      | cons a s has ih =>
        rw [Finset.sum_cons, Finset.sum_cons, matIP_add_left, matIP_smul_left, ih]
    rw [hsum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi : matIP (B i) (Y - P) = 0 := by
      rw [matIP_sub_right, matIP_sum_right]
      simp [matIP_smul_right, hbo]
    rw [hi, mul_zero]
  rw [← add_sub_cancel P Y]
  exact Submodule.add_mem_sup hPS hYo

private lemma finrank_add_finrank_matOrth {m n : ℕ} (S : Submodule ℂ (CMat m n)) :
    Module.finrank ℂ S + Module.finrank ℂ (matOrth S) = m * n := by
  rw [Submodule.finrank_add_eq_of_isCompl (isCompl_matOrth S), Module.finrank_matrix,
    Fintype.card_fin, Fintype.card_fin, Module.finrank_self, mul_one]

/-- Matrix irreducibility: `n > 0` and no proper nonzero subspace of `CVec n` is preserved. -/
private def IsMatIrred {G : Type*} [Group G] {n : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin n) ℂ) : Prop :=
  0 < n ∧ ∀ S : Submodule ℂ (CVec n),
    (∀ g : G, ∀ v ∈ S, (ρ g : CMat n n) *ᵥ v ∈ S) → S = ⊥ ∨ S = ⊤

private noncomputable def mapStarHom (n : ℕ) :
    Matrix.unitaryGroup (Fin n) ℂ →* Matrix.unitaryGroup (Fin n) ℂ where
  toFun := Matrix.UnitaryGroup.map_star
  map_one' := by
    ext i j
    simp [Matrix.one_apply]
  map_mul' := fun U V => by
    ext i j
    simp [Matrix.mul_apply]

private lemma isMatIrred_conj {G : Type*} [Group G] {n : ℕ}
    {ρ : G →* Matrix.unitaryGroup (Fin n) ℂ} (hρ : IsMatIrred ρ) :
    IsMatIrred ((mapStarHom n).comp ρ) := by
  refine ⟨hρ.1, fun S hS => ?_⟩
  let S' : Submodule ℂ (CVec n) :=
    { carrier := {v | star v ∈ S}
      zero_mem' := by simp
      add_mem' := fun ha hb => by simpa [star_add] using S.add_mem ha hb
      smul_mem' := fun c v hv => by
        change star (c • v) ∈ S
        have : star (c • v) = star c • star v := by funext i; simp
        rw [this]
        exact S.smul_mem (star c) hv }
  have hS' : ∀ g : G, ∀ v ∈ S', (ρ g : CMat n n) *ᵥ v ∈ S' := by
    intro g v hv
    have heq : star ((ρ g : CMat n n) *ᵥ v) = ((ρ g : CMat n n).map star) *ᵥ star v := by
      funext i
      simp [Matrix.mulVec, dotProduct]
    change star ((ρ g : CMat n n) *ᵥ v) ∈ S
    rw [heq]
    exact hS g (star v) hv
  rcases hρ.2 S' hS' with hbot | htop
  · left
    rw [Submodule.eq_bot_iff]
    intro v hv
    have : star v ∈ S' := by change star (star v) ∈ S; simpa using hv
    rw [hbot, Submodule.mem_bot] at this
    simpa using congrArg star this
  · right
    rw [Submodule.eq_top_iff']
    intro v
    have : star v ∈ S' := by rw [htop]; trivial
    change star (star v) ∈ S at this
    simpa using this

private lemma exists_matrix_eigenvalue {n : ℕ} [NeZero n] (M : CMat n n) :
    ∃ (c : ℂ) (v : CVec n), v ≠ 0 ∧ M *ᵥ v = c • v := by
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (Matrix.toLin' M)
  rw [Module.End.hasEigenvalue_iff] at hc
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hc
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv
  exact ⟨c, v, hv0, hv⟩

private lemma exists_matrix_eigenvalue_pos {n : ℕ} (hn : 0 < n) (M : CMat n n) :
    ∃ (c : ℂ) (v : CVec n), v ≠ 0 ∧ M *ᵥ v = c • v :=
  @exists_matrix_eigenvalue n ⟨Nat.ne_of_gt hn⟩ M

/-- Schur's lemma for `IsMatIrred`. -/
private lemma schur_scalar {G : Type*} [Group G] {n : ℕ}
    {ρ : G →* Matrix.unitaryGroup (Fin n) ℂ} (hρ : IsMatIrred ρ) (M : CMat n n)
    (hcomm : ∀ g : G, (ρ g : CMat n n) * M = M * (ρ g : CMat n n)) :
    ∃ c : ℂ, M = c • 1 := by
  obtain ⟨c, v, hv0, hv⟩ := exists_matrix_eigenvalue_pos hρ.1 M
  let E : Submodule ℂ (CVec n) := LinearMap.ker (Matrix.toLin' (M - c • 1))
  have hvE : v ∈ E := by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, hv, Matrix.smul_mulVec,
      Matrix.one_mulVec, sub_self]
  have hEne : E ≠ ⊥ := fun h => hv0 ((Submodule.eq_bot_iff E).mp h v hvE)
  have hEinv : ∀ g : G, ∀ w ∈ E, (ρ g : CMat n n) *ᵥ w ∈ E := by
    intro g w hw
    rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hw ⊢
    have hmw : M *ᵥ w = c • w := sub_eq_zero.mp (by
      simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hw)
    rw [Matrix.sub_mulVec, Matrix.mulVec_mulVec, ← hcomm g, ← Matrix.mulVec_mulVec, hmw,
      Matrix.mulVec_smul, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]
  have hEtop : E = ⊤ := (hρ.2 E hEinv).resolve_left hEne
  refine ⟨c, sub_eq_zero.mp ?_⟩
  apply Matrix.toLin'.injective
  rw [map_zero]
  apply LinearMap.ext; intro w
  exact show (Matrix.toLin' (M - c • 1)) w = 0 from (show w ∈ E by rw [hEtop]; trivial)

/-! ### Section 2: Commutant dimension bounds for non-scalar unitary matrices -/

private lemma unitary_commutant_bounds {n : ℕ} (hn : 3 ≤ n)
    (T : Matrix.unitaryGroup (Fin n) ℂ) (hns : ∀ c : ℂ, (T : CMat n n) ≠ c • 1) :
    let CT : Submodule ℂ (CMat n n) :=
      { carrier := {X | (T : CMat n n) * X = X * (T : CMat n n)}
        zero_mem' := by simp
        add_mem' := fun {A B} ha hb => by
          change _ * (A + B) = (A + B) * _; rw [mul_add, add_mul, ha, hb]
        smul_mem' := fun c X hX => by
          change _ * (c • X) = (c • X) * _; rw [Matrix.mul_smul, Matrix.smul_mul, hX] }
    3 ≤ Module.finrank ℂ CT ∧ Module.finrank ℂ CT < n ^ 2 - 2 := by
  intro CT
  obtain ⟨c, v0, hv0, hTv0⟩ := exists_matrix_eigenvalue_pos (by omega) (T : CMat n n)
  let E : Submodule ℂ (CVec n) := LinearMap.ker (Matrix.toLin' ((T : CMat n n) - c • 1))
  let F : Submodule ℂ (CVec n) := vecOrth E
  have hEF : IsCompl E F := isCompl_vecOrth E
  have hmemE : ∀ v, v ∈ E ↔ (T : CMat n n) *ᵥ v = c • v := fun v => by
    simp [E, sub_eq_zero]
  have hv0E : v0 ∈ E := (hmemE v0).mpr hTv0
  have hc_norm : star c * c = 1 := by
    have h1 : vecIP ((T : CMat n n) *ᵥ v0) ((T : CMat n n) *ᵥ v0) = vecIP v0 v0 := by
      rw [← vecIP_mulVec_left, Matrix.mulVec_mulVec, unitary_conj_mul T, Matrix.one_mulVec]
    rw [hTv0, vecIP_smul_left, vecIP_smul_right, ← mul_assoc] at h1
    have hpos : vecIP v0 v0 ≠ 0 := vecIP_self_eq_zero.not.mpr hv0
    exact mul_right_cancel₀ hpos (by simpa using h1)
  have hTconjE : ∀ v ∈ E, (T : CMat n n)ᴴ *ᵥ v = star c • v := by
    intro v hv
    have h1 := congrArg ((T : CMat n n)ᴴ *ᵥ ·) ((hmemE v).mp hv)
    rw [Matrix.mulVec_mulVec, unitary_conj_mul T, Matrix.one_mulVec, Matrix.mulVec_smul] at h1
    have h2 := congrArg (star c • ·) h1
    rw [smul_smul, hc_norm, one_smul] at h2
    exact h2.symm
  have hTF : ∀ w ∈ F, (T : CMat n n) *ᵥ w ∈ F := by
    intro w hw v hv
    rw [← vecIP_mulVec_left, hTconjE v hv, vecIP_smul_left, star_star, hw v hv, mul_zero]
  let d := Module.finrank ℂ E
  let f := Module.finrank ℂ F
  have hdf : d + f = n := by
    simpa [d, f] using Submodule.finrank_add_eq_of_isCompl hEF
  have hd_pos : 1 ≤ d := by
    have : 0 < d := Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨v0, hv0E⟩, fun h => hv0 (congrArg Subtype.val h)⟩
    omega
  have hf_pos : 1 ≤ f := by
    by_contra hf0
    have hEtop : E = ⊤ := Submodule.eq_top_of_finrank_eq (by
      rw [Module.finrank_pi, Fintype.card_fin]; omega)
    apply hns c
    apply Matrix.toLin'.injective
    apply LinearMap.ext; intro w
    have hw := (hmemE w).mp (by rw [hEtop]; trivial)
    simpa [Matrix.toLin'_apply, Matrix.smul_mulVec, Matrix.one_mulVec] using hw
  -- `T - c • 1` restricts to a bijection on `F`
  let S_F : F →ₗ[ℂ] F :=
    { toFun := fun w => ⟨((T : CMat n n) - c • 1) *ᵥ w.1, by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
        exact F.sub_mem (hTF w.1 w.2) (F.smul_mem c w.2)⟩
      map_add' := fun w1 w2 => Subtype.ext (Matrix.mulVec_add _ w1.1 w2.1)
      map_smul' := fun a w => Subtype.ext (Matrix.mulVec_smul _ a w.1) }
  have hSF_inj : Function.Injective S_F := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    have hwE : w.1 ∈ E := congrArg Subtype.val hw
    have hw0 : w.1 = 0 := Submodule.disjoint_def.mp hEF.disjoint w.1 hwE w.2
    exact Subtype.ext hw0
  have hSF_surj : Function.Surjective S_F := LinearMap.injective_iff_surjective.mp hSF_inj
  -- Every `X ∈ CT` preserves both `E` and `F`
  have hXE : ∀ X ∈ CT, ∀ v ∈ E, X *ᵥ v ∈ E := by
    intro X hX v hv
    rw [hmemE, Matrix.mulVec_mulVec, hX, ← Matrix.mulVec_mulVec, (hmemE v).mp hv,
      Matrix.mulVec_smul]
  have hXF : ∀ X ∈ CT, ∀ w ∈ F, X *ᵥ w ∈ F := by
    intro X hX w hw v hv
    obtain ⟨u, hu⟩ := hSF_surj ⟨w, hw⟩
    have huw : w = ((T : CMat n n) - c • 1) *ᵥ u.1 := (congrArg Subtype.val hu).symm
    have hcomm : X * ((T : CMat n n) - c • 1) = ((T : CMat n n) - c • 1) * X := by
      rw [mul_sub, sub_mul, hX, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]
    rw [huw, Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, ← vecIP_mulVec_left,
      Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Matrix.sub_mulVec, hTconjE v hv, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self,
      vecIP_zero_left]
  -- Upper bound via restriction `CT → End(E) × End(F)`
  let res : CT →ₗ[ℂ] Module.End ℂ E × Module.End ℂ F :=
    { toFun := fun X =>
        ({ toFun := fun v => ⟨X.1 *ᵥ v.1, hXE X.1 X.2 v.1 v.2⟩
           map_add' := fun a b => Subtype.ext (Matrix.mulVec_add _ a.1 b.1)
           map_smul' := fun r a => Subtype.ext (Matrix.mulVec_smul _ r a.1) },
         { toFun := fun w => ⟨X.1 *ᵥ w.1, hXF X.1 X.2 w.1 w.2⟩
           map_add' := fun a b => Subtype.ext (Matrix.mulVec_add _ a.1 b.1)
           map_smul' := fun r a => Subtype.ext (Matrix.mulVec_smul _ r a.1) })
      map_add' := fun X Y => by
        apply Prod.ext <;> ext u <;> simp [Matrix.add_mulVec]
      map_smul' := fun r X => by
        apply Prod.ext <;> ext u <;> simp [Matrix.smul_mulVec] }
  have hres_inj : Function.Injective res := by
    refine (injective_iff_map_eq_zero res).mpr ?_
    intro X hX
    apply Subtype.ext
    apply Matrix.toLin'.injective
    apply LinearMap.ext; intro u
    have htop : u ∈ E ⊔ F := by rw [hEF.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp htop with ⟨v, hv, w, hw, rfl⟩
    have hv0' : X.1 *ᵥ v = 0 :=
      congrArg Subtype.val (LinearMap.congr_fun (congrArg Prod.fst hX) ⟨v, hv⟩)
    have hw0' : X.1 *ᵥ w = 0 :=
      congrArg Subtype.val (LinearMap.congr_fun (congrArg Prod.snd hX) ⟨w, hw⟩)
    simp [Matrix.toLin'_apply, Matrix.mulVec_add, hv0', hw0']
  have hupper : Module.finrank ℂ CT < n ^ 2 - 2 := by
    have h1 : Module.finrank ℂ CT ≤ d ^ 2 + f ^ 2 := by
      have hfr : Module.finrank ℂ (Module.End ℂ E × Module.End ℂ F) = d ^ 2 + f ^ 2 := by
        rw [Module.finrank_prod, Module.finrank_linearMap, Module.finrank_linearMap]; ring
      have : Module.Finite ℂ (Module.End ℂ E × Module.End ℂ F) :=
        Module.finite_of_finrank_pos (by rw [hfr]; nlinarith)
      have hle := LinearMap.finrank_le_finrank_of_injective hres_inj
      omega
    have h2 : d ^ 2 + f ^ 2 + 2 < n ^ 2 := by
      have hsq : n ^ 2 = d ^ 2 + f ^ 2 + 2 * (d * f) := by rw [← hdf]; ring
      have hdf_ge : 2 ≤ d * f := by nlinarith
      nlinarith
    omega
  -- Lower bound `3 ≤ finrank CT`
  have hlower : 3 ≤ Module.finrank ℂ CT := by
    -- Orthogonal projection onto `E` commutes with `T`; in fact every `L ∈ End(E)` extended by 0
    -- on `F` lies in `CT`, and if `d = 1` then `f ≥ 2` admits an eigenvector of `T|_F` giving
    -- three linearly independent elements `P_E`, `P_u`, `1` (or `T`).
    let projEF := E.subtype.comp (E.projectionOnto F hEF)
    have hprojE : ∀ v ∈ E, projEF v = v := fun v hv => by
      simp [projEF, Submodule.projectionOnto_apply_of_mem_left hEF hv]
    have hprojF : ∀ w ∈ F, projEF w = 0 := fun w hw => by
      simp [projEF, Submodule.projectionOnto_apply_of_mem_right hEF hw]
    by_cases hd2 : 2 ≤ d
    · -- Embed `End(E)` into `CT` (dimension `d^2 ≥ 4 ≥ 3`)
      let emb : Module.End ℂ E →ₗ[ℂ] CT :=
        { toFun := fun L =>
            ⟨LinearMap.toMatrix'
                (E.subtype.comp (L.comp (E.projectionOnto F hEF))), by
              change (T : CMat n n) * _ = _ * (T : CMat n n)
              apply Matrix.toLin'.injective
              apply LinearMap.ext; intro u
              have htop : u ∈ E ⊔ F := by rw [hEF.sup_eq_top]; trivial
              rcases Submodule.mem_sup.mp htop with ⟨v, hv, w, hw, rfl⟩
              simp only [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_toMatrix',
                map_add, Matrix.toLin'_apply]
              have hLv : (L ⟨v, hv⟩).1 ∈ E := (L ⟨v, hv⟩).2
              simp only [Submodule.projectionOnto_apply_of_mem_left hEF hv,
                Submodule.projectionOnto_apply_of_mem_right hEF hw,
                Submodule.projectionOnto_apply_of_mem_right hEF (hTF w hw),
                (hmemE v).mp hv, (hmemE _).mp hLv, map_smul, map_zero,
                Submodule.coe_subtype, Matrix.mulVec_zero, add_zero]⟩
          map_add' := fun L1 L2 => Subtype.ext (by
            apply Matrix.toLin'.injective
            apply LinearMap.ext; intro u; simp)
          map_smul' := fun r L => Subtype.ext (by
            apply Matrix.toLin'.injective
            apply LinearMap.ext; intro u; simp) }
      have hemb_inj : Function.Injective emb := by
        intro L1 L2 h
        apply LinearMap.ext; rintro ⟨v, hv⟩; apply Subtype.ext
        have hv' := LinearMap.congr_fun
          (congrArg Matrix.toLin' (congrArg Subtype.val h)) v
        simpa [emb, Submodule.projectionOnto_apply_of_mem_left hEF hv] using hv'
      have hle : d * d ≤ Module.finrank ℂ CT := by
        simpa [Module.finrank_linearMap] using LinearMap.finrank_le_finrank_of_injective hemb_inj
      nlinarith
    · -- `d = 1`, so `f = n - 1 ≥ 2`. Pick an eigenvalue `c2` of `T|_F`.
      let TF : Module.End ℂ F :=
        { toFun := fun w => ⟨(T : CMat n n) *ᵥ w.1, hTF w.1 w.2⟩
          map_add' := fun a b => Subtype.ext (Matrix.mulVec_add _ a.1 b.1)
          map_smul' := fun r a => Subtype.ext (Matrix.mulVec_smul _ r a.1) }
      have hf2 : 2 ≤ f := by omega
      obtain ⟨c2, hc2⟩ := @Module.End.exists_eigenvalue ℂ F _ _ _ _ _
        (Module.nontrivial_of_finrank_pos (by omega : 0 < f)) TF
      rw [Module.End.hasEigenvalue_iff] at hc2
      obtain ⟨⟨w0, hw0F⟩, hw0eig, hw0ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hc2
      have hw0 : w0 ≠ 0 := fun h => hw0ne (Subtype.ext h)
      have hTw0 : (T : CMat n n) *ᵥ w0 = c2 • w0 :=
        congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hw0eig)
      have hc2_ne : c2 ≠ c := by
        intro heq
        rw [heq] at hTw0
        exact hw0 (Submodule.disjoint_def.mp hEF.disjoint w0 ((hmemE w0).mpr hTw0) hw0F)
      let E2 : Submodule ℂ (CVec n) := Submodule.span ℂ {w0}
      let R : Submodule ℂ (CVec n) := vecOrth (E ⊔ E2)
      have hER : IsCompl (E ⊔ E2) R := isCompl_vecOrth (E ⊔ E2)
      have hc2_norm : star c2 * c2 = 1 := by
        have h1 : vecIP ((T : CMat n n) *ᵥ w0) ((T : CMat n n) *ᵥ w0) = vecIP w0 w0 := by
          rw [← vecIP_mulVec_left, Matrix.mulVec_mulVec, unitary_conj_mul T, Matrix.one_mulVec]
        rw [hTw0, vecIP_smul_left, vecIP_smul_right, ← mul_assoc] at h1
        exact mul_right_cancel₀ (vecIP_self_eq_zero.not.mpr hw0) (by simpa using h1)
      have hTconj_w0 : (T : CMat n n)ᴴ *ᵥ w0 = star c2 • w0 := by
        have h1 := congrArg ((T : CMat n n)ᴴ *ᵥ ·) hTw0
        rw [Matrix.mulVec_mulVec, unitary_conj_mul T, Matrix.one_mulVec,
          Matrix.mulVec_smul] at h1
        have h2 := congrArg (star c2 • ·) h1
        rw [smul_smul, hc2_norm, one_smul] at h2
        exact h2.symm
      have hTR : ∀ r ∈ R, (T : CMat n n) *ᵥ r ∈ R := by
        intro r hr u hu
        rcases Submodule.mem_sup.mp hu with ⟨v, hv, y, hy, rfl⟩
        rcases Submodule.mem_span_singleton.mp hy with ⟨a, rfl⟩
        have hadd : vecIP (v + a • w0) ((T : CMat n n) *ᵥ r) =
            vecIP v ((T : CMat n n) *ᵥ r) + vecIP (a • w0) ((T : CMat n n) *ᵥ r) := by
          simp only [vecIP, Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib]
        rw [hadd, ← vecIP_mulVec_left, ← vecIP_mulVec_left, hTconjE v hv, vecIP_smul_left,
          star_star, hr v (Submodule.mem_sup_left hv), mul_zero, zero_add,
          Matrix.mulVec_smul, hTconj_w0, vecIP_smul_left, vecIP_smul_left, star_star,
          hr w0 (Submodule.mem_sup_right (Submodule.mem_span_singleton_self w0)),
          mul_zero, mul_zero]
      have hRne : ∃ r0 ∈ R, r0 ≠ 0 := by
        have hfinEE2 : Module.finrank ℂ ↥(E ⊔ E2) ≤ 2 := by
          have h1 := Submodule.finrank_sup_add_finrank_inf_eq E E2
          have h2 : Module.finrank ℂ E2 = 1 := finrank_span_singleton (K := ℂ) hw0
          omega
        have hfinR : 0 < Module.finrank ℂ R := by
          have h1 := Submodule.finrank_add_eq_of_isCompl hER
          rw [Module.finrank_pi, Fintype.card_fin] at h1
          omega
        obtain ⟨⟨r0, hr0⟩, hne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hfinR
        exact ⟨r0, hr0, fun h => hne (Subtype.ext h)⟩
      rcases hRne with ⟨r0, hr0R, hr0⟩
      -- Three matrices in `CT`: `P1` (proj onto `E`), `P2` (proj onto `E2`), `1`
      let P1 : CMat n n := LinearMap.toMatrix' projEF
      have hP1 : P1 ∈ CT := by
        change (T : CMat n n) * P1 = P1 * (T : CMat n n)
        apply Matrix.toLin'.injective
        apply LinearMap.ext; intro u
        rcases Submodule.mem_sup.mp (show u ∈ E ⊔ F by rw [hEF.sup_eq_top]; trivial) with
          ⟨v, hv, w, hw, rfl⟩
        simp only [P1, Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_toMatrix', map_add,
          Matrix.toLin'_apply, hprojE v hv, hprojF w hw, Matrix.mulVec_zero, add_zero,
          (hmemE v).mp hv, map_smul, hprojF _ (hTF w hw)]
      let E2c := vecOrth E2
      have hE2c : IsCompl E2 E2c := isCompl_vecOrth E2
      have hTE2c : ∀ u ∈ E2c, (T : CMat n n) *ᵥ u ∈ E2c := by
        intro u hu y hy
        rcases Submodule.mem_span_singleton.mp hy with ⟨a, rfl⟩
        rw [vecIP_smul_left, ← vecIP_mulVec_left, hTconj_w0, vecIP_smul_left, star_star,
          hu w0 (Submodule.mem_span_singleton_self w0), mul_zero, mul_zero]
      let proj2 := E2.subtype.comp (E2.projectionOnto E2c hE2c)
      let P2 : CMat n n := LinearMap.toMatrix' proj2
      have hP2 : P2 ∈ CT := by
        change (T : CMat n n) * P2 = P2 * (T : CMat n n)
        apply Matrix.toLin'.injective
        apply LinearMap.ext; intro u
        rcases Submodule.mem_sup.mp (show u ∈ E2 ⊔ E2c by rw [hE2c.sup_eq_top]; trivial) with
          ⟨y, hy, z, hz, rfl⟩
        rcases Submodule.mem_span_singleton.mp hy with ⟨a, rfl⟩
        have hay : a • w0 ∈ E2 := Submodule.mem_span_singleton.mpr ⟨a, rfl⟩
        have hTy : (T : CMat n n) *ᵥ (a • w0) = c2 • (a • w0) := by
          rw [Matrix.mulVec_smul, hTw0, smul_comm]
        have hw0E2 : w0 ∈ E2 := Submodule.mem_span_singleton_self w0
        have h2w0 : proj2 w0 = w0 := by
          simp [proj2, Submodule.projectionOnto_apply_of_mem_left hE2c hw0E2]
        have h2z : proj2 z = 0 := by
          simp [proj2, Submodule.projectionOnto_apply_of_mem_right hE2c hz]
        have h2Tz : proj2 ((T : CMat n n) *ᵥ z) = 0 := by
          simp [proj2, Submodule.projectionOnto_apply_of_mem_right hE2c (hTE2c z hz)]
        simp only [P2, Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_toMatrix',
          map_add, map_smul, Matrix.toLin'_apply, h2w0, h2z, Matrix.mulVec_zero, add_zero,
          hTw0, h2Tz]
      have h1CT : (1 : CMat n n) ∈ CT := by change (T : CMat n n) * 1 = 1 * _; simp
      have hv0E2c : v0 ∈ E2c := by
        intro y hy
        rcases Submodule.mem_span_singleton.mp hy with ⟨a, rfl⟩
        rw [vecIP_smul_left, ← vecIP_conj_symm, hw0F v0 hv0E, star_zero, mul_zero]
      have hr0F : r0 ∈ F := fun v hv => hr0R v (Submodule.mem_sup_left hv)
      have hr0E2c : r0 ∈ E2c := fun y hy => hr0R y (Submodule.mem_sup_right hy)
      let triple : Fin 3 → CT := ![⟨P1, hP1⟩, ⟨P2, hP2⟩, ⟨1, h1CT⟩]
      have hli : LinearIndependent ℂ triple := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hmat : g 0 • P1 + g 1 • P2 + g 2 • (1 : CMat n n) = 0 := by
          have := congrArg Subtype.val hg
          simpa [Fin.sum_univ_three, triple, add_assoc] using this
        have happ : ∀ u, g 0 • (P1 *ᵥ u) + g 1 • (P2 *ᵥ u) + g 2 • u = 0 := fun u => by
          simpa [Matrix.add_mulVec, Matrix.smul_mulVec] using congrArg (· *ᵥ u) hmat
        have hP1v0 : P1 *ᵥ v0 = v0 := by
          simpa [P1, Matrix.toLin'_apply] using hprojE v0 hv0E
        have hP2v0 : P2 *ᵥ v0 = 0 := by
          simp [P2, proj2, ← Matrix.toLin'_apply,
            Submodule.projectionOnto_apply_of_mem_right hE2c hv0E2c]
        have hP1w0 : P1 *ᵥ w0 = 0 := by
          simpa [P1, Matrix.toLin'_apply] using hprojF w0 hw0F
        have hP2w0 : P2 *ᵥ w0 = w0 := by
          have hw0E2 : w0 ∈ E2 := Submodule.mem_span_singleton_self w0
          simp [P2, proj2, ← Matrix.toLin'_apply,
            Submodule.projectionOnto_apply_of_mem_left hE2c hw0E2]
        have hP1r0 : P1 *ᵥ r0 = 0 := by
          simpa [P1, Matrix.toLin'_apply] using hprojF r0 hr0F
        have hP2r0 : P2 *ᵥ r0 = 0 := by
          simp [P2, proj2, ← Matrix.toLin'_apply,
            Submodule.projectionOnto_apply_of_mem_right hE2c hr0E2c]
        have hg2 : g 2 = 0 := by
          have := happ r0
          rw [hP1r0, hP2r0, smul_zero, smul_zero, zero_add, zero_add] at this
          exact (smul_eq_zero.mp this).resolve_right hr0
        have hg0 : g 0 = 0 := by
          have := happ v0
          rw [hP1v0, hP2v0, hg2, smul_zero, add_zero, zero_smul, add_zero] at this
          exact (smul_eq_zero.mp this).resolve_right hv0
        have hg1 : g 1 = 0 := by
          have := happ w0
          rw [hP1w0, hP2w0, hg2, smul_zero, zero_add, zero_smul, add_zero] at this
          exact (smul_eq_zero.mp this).resolve_right hw0
        intro i
        fin_cases i
        · exact hg0
        · exact hg1
        · exact hg2
      simpa using hli.fintype_card_le_finrank
  exact ⟨hlower, hupper⟩

/-! ### Section 3: Star-subalgebras of `M_n(C)` acting faithfully on a 2D matrix subspace -/

private lemma exists_quadratic_root (a b c : ℂ) (ha : a ≠ 0) :
    ∃ z : ℂ, a * z ^ 2 + b * z + c = 0 := by
  let p : Polynomial ℂ :=
    Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c
  have hdeg : 0 < p.degree := by
    have h1 : (Polynomial.C b * Polynomial.X + Polynomial.C c).degree <
        (Polynomial.C a * Polynomial.X ^ 2).degree := by
      rw [Polynomial.degree_C_mul_X_pow 2 ha]
      refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le b) (by norm_num)
      · exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)
    rw [show p = Polynomial.C a * Polynomial.X ^ 2 +
        (Polynomial.C b * Polynomial.X + Polynomial.C c) by ring,
      Polynomial.degree_add_eq_left_of_degree_lt h1, Polynomial.degree_C_mul_X_pow 2 ha]
    norm_num
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root p (ne_of_gt hdeg)
  refine ⟨z, ?_⟩
  simpa [p, Polynomial.IsRoot] using hz

private lemma end2_cayley_hamilton {M : CMat 2 2}
    (htr : M 0 0 + M 1 1 = 0) (hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 0) :
    M * M = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination M 0 0 * htr - hdet
  · linear_combination M 0 1 * htr
  · linear_combination M 1 0 * htr
  · linear_combination M 1 1 * htr - hdet

private lemma nilpotent_star_four_li {n : ℕ} (hn : 0 < n) {Y : CMat n n}
    (hY0 : Y ≠ 0) (hY2 : Y * Y = 0) :
    LinearIndependent ℂ (![1, Y, Yᴴ, Yᴴ * Y - Y * Yᴴ] : Fin 4 → CMat n n) := by
  have hYstar2 : Yᴴ * Yᴴ = 0 := by
    rw [← Matrix.conjTranspose_mul, hY2, Matrix.conjTranspose_zero]
  have hYYH_ne : Yᴴ * Y ≠ 0 := conjTranspose_mul_self_eq_zero.not.mpr hY0
  have hYYH2_ne : (Yᴴ * Y) * (Yᴴ * Y) ≠ 0 := by
    intro h
    apply hYYH_ne
    apply conjTranspose_mul_self_eq_zero.mp
    simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using h
  have hYYY_ne : Y * Yᴴ * Y ≠ 0 := by
    intro h
    apply hYYH2_ne
    have h1 : (Y * Yᴴ * Y)ᴴ * (Y * Yᴴ * Y) = 0 := by rw [h, mul_zero]
    have h2 : Yᴴ * (Y * Yᴴ * Y) = (Yᴴ * Y) * (Yᴴ * Y) := by simp only [Matrix.mul_assoc]
    have h3 : (Yᴴ * Y) * (Yᴴ * Y) = 0 := by rw [← h2, h, mul_zero]
    exact h3
  have hYHY_ne : Yᴴ * Y * Yᴴ ≠ 0 := by
    intro h
    apply hYYY_ne
    have := congrArg Matrix.conjTranspose h
    simpa [Matrix.conjTranspose_mul, Matrix.mul_assoc] using this
  have htrY : Y.trace = 0 := by
    -- A matrix with `Y^2 = 0` has trace 0: `range Y ≤ ker Y`, pick complementary basis or check
    -- `charpoly` / eigenvalues; directly, for every `v`, `Y` is nilpotent on `CVec n`.
    let K : Submodule ℂ (CVec n) := LinearMap.ker (Matrix.toLin' Y)
    let Kc : Submodule ℂ (CVec n) := vecOrth K
    let dK := Module.finrank ℂ K
    let dKc := Module.finrank ℂ Kc
    have hdsum : dK + dKc = n := by
      simpa [Module.finrank_fin_fun] using
        Submodule.finrank_add_eq_of_isCompl (isCompl_vecOrth K)
    obtain ⟨bK, hbK, hbKo⟩ := exists_vec_onb dK K rfl
    obtain ⟨bKc, hbKc, hbKco⟩ := exists_vec_onb dKc Kc rfl
    let eqv : Fin n ≃ Fin dK ⊕ Fin dKc := (finCongr hdsum.symm).trans finSumFinEquiv.symm
    let b : Fin n → CVec n := fun j => Sum.elim bK bKc (eqv j)
    have hbo : ∀ i j : Fin n, vecIP (b i) (b j) = if i = j then 1 else 0 := fun i j => by
      have heq : (i = j) ↔ (eqv i = eqv j) := eqv.injective.eq_iff.symm
      rw [if_congr heq rfl rfl]
      cases hi : eqv i with
      | inl i1 =>
        cases hj : eqv j with
        | inl j1 => simpa [b, hi, hj] using hbKo i1 j1
        | inr j2 => simpa [b, hi, hj] using hbKc j2 (bK i1) (hbK i1)
      | inr i2 =>
        cases hj : eqv j with
        | inl j1 =>
          have := congrArg star (hbKc i2 (bK j1) (hbK j1))
          rw [vecIP_conj_symm, star_zero] at this
          simpa [b, hi, hj] using this
        | inr j2 => simpa [b, hi, hj] using hbKco i2 j2
    let Q : CMat n n := fun r j => b j r
    have hQHQ : Qᴴ * Q = 1 := by
      ext i j
      change ∑ r : Fin n, star (b i r) * b j r = if i = j then 1 else 0
      exact hbo i j
    have hQQH : Q * Qᴴ = 1 := mul_eq_one_comm.mp hQHQ
    have hdiag : ∀ j : Fin n, vecIP (b j) (Y *ᵥ b j) = 0 := fun j => by
      cases hj : eqv j with
      | inl j1 =>
        have h0 : Y *ᵥ bK j1 = 0 := hbK j1
        simp [b, hj, h0, vecIP_zero_right]
      | inr j2 =>
        have hmem : Y *ᵥ bKc j2 ∈ K := by
          change Y *ᵥ (Y *ᵥ bKc j2) = 0
          rw [Matrix.mulVec_mulVec, hY2, Matrix.zero_mulVec]
        have := congrArg star (hbKc j2 _ hmem)
        rw [vecIP_conj_symm, star_zero] at this
        simpa [b, hj] using this
    calc Y.trace = ((Q * Qᴴ) * Y).trace := by rw [hQQH, Matrix.one_mul]
      _ = (Qᴴ * Y * Q).trace := by
          rw [Matrix.mul_assoc, Matrix.trace_mul_comm Q, Matrix.mul_assoc]
      _ = ∑ j : Fin n, vecIP (b j) (Y *ᵥ b j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          change ∑ l : Fin n, (∑ r : Fin n, star (b j r) * Y r l) * b j l =
            ∑ r : Fin n, star (b j r) * ∑ l : Fin n, Y r l * b j l
          simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
      _ = 0 := by simp [hdiag]
  have htrYH : Yᴴ.trace = 0 := by rw [Matrix.trace_conjTranspose, htrY, star_zero]
  have htrD : (Yᴴ * Y - Y * Yᴴ).trace = 0 := by
    rw [Matrix.trace_sub, Matrix.trace_mul_comm Yᴴ Y, sub_self]
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : g 0 • (1 : CMat n n) + g 1 • Y + g 2 • Yᴴ + g 3 • (Yᴴ * Y - Y * Yᴴ) = 0 := by
    simpa [Fin.sum_univ_four, add_assoc] using hg
  have hg0 : g 0 = 0 := by
    have ht := congrArg Matrix.trace hsum
    simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, htrY,
      htrYH, htrD, smul_eq_mul, mul_zero, add_zero, Matrix.trace_zero] at ht
    exact (mul_eq_zero.mp ht).resolve_right (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn))
  rw [hg0, zero_smul, zero_add] at hsum
  have hg2 : g 2 = 0 := by
    have h1 := congrArg (fun M => Y * M * Y) hsum
    simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul, mul_zero,
      zero_mul] at h1
    have h2 : g 2 • (Y * Yᴴ * Y) = 0 := by
      have ha : Y * Y * Y = 0 := by rw [hY2, zero_mul]
      have hb : Y * (Yᴴ * Y) * Y = 0 := by
        calc Y * (Yᴴ * Y) * Y = Y * Yᴴ * (Y * Y) := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hY2, mul_zero]
      have hc : Y * (Y * Yᴴ) * Y = 0 := by
        calc Y * (Y * Yᴴ) * Y = (Y * Y) * Yᴴ * Y := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hY2, zero_mul, zero_mul]
      rw [ha, hb, hc, sub_zero, smul_zero, smul_zero, zero_add, add_zero] at h1
      exact h1
    exact (smul_eq_zero.mp h2).resolve_right hYYY_ne
  rw [hg2, zero_smul, add_zero] at hsum
  have hg1 : g 1 = 0 := by
    have h1 := congrArg (fun M => Yᴴ * M * Yᴴ) hsum
    simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul, mul_zero,
      zero_mul] at h1
    have ha : Yᴴ * (Yᴴ * Y) * Yᴴ = 0 := by
      calc Yᴴ * (Yᴴ * Y) * Yᴴ = (Yᴴ * Yᴴ) * Y * Yᴴ := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hYstar2, zero_mul, zero_mul]
    have hb : Yᴴ * (Y * Yᴴ) * Yᴴ = 0 := by
      calc Yᴴ * (Y * Yᴴ) * Yᴴ = Yᴴ * Y * (Yᴴ * Yᴴ) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hYstar2, mul_zero]
    rw [ha, hb, sub_zero, smul_zero, add_zero] at h1
    exact (smul_eq_zero.mp h1).resolve_right hYHY_ne
  rw [hg1, zero_smul, zero_add] at hsum
  have hg3 : g 3 = 0 := by
    have h1 := congrArg (fun M => (Yᴴ * Y) * M) hsum
    simp only [Matrix.mul_smul, mul_sub, mul_zero] at h1
    have ha : (Yᴴ * Y) * (Y * Yᴴ) = 0 := by
      calc (Yᴴ * Y) * (Y * Yᴴ) = Yᴴ * (Y * Y) * Yᴴ := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hY2, mul_zero, zero_mul]
    rw [ha, sub_zero] at h1
    exact (smul_eq_zero.mp h1).resolve_right hYYH2_ne
  intro i
  fin_cases i
  · exact hg0
  · exact hg1
  · exact hg2
  · exact hg3

/-- Dimension of `{Y : CMat n n | PL * Y = Y * P}` when `PL^2 = PL` and `P^2 = P`. -/
private lemma finrank_intertwiner_proj {n : ℕ} (PL P : CMat n n)
    (hPL : PL * PL = PL) (hP : P * P = P) :
    let S : Submodule ℂ (CMat n n) :=
      { carrier := {Y | PL * Y = Y * P}
        zero_mem' := by simp
        add_mem' := fun {A B} ha hb => by
          change _ * (A + B) = (A + B) * _; rw [mul_add, add_mul, ha, hb]
        smul_mem' := fun c Y hY => by
          change _ * (c • Y) = (c • Y) * _; rw [Matrix.mul_smul, Matrix.smul_mul, hY] }
    Module.finrank ℂ S =
      Module.finrank ℂ (LinearMap.range (Matrix.toLin' P)) *
        Module.finrank ℂ (LinearMap.range (Matrix.toLin' PL)) +
      Module.finrank ℂ (LinearMap.ker (Matrix.toLin' P)) *
        Module.finrank ℂ (LinearMap.ker (Matrix.toLin' PL)) := by
  intro S
  let fP := Matrix.toLin' P
  let fL := Matrix.toLin' PL
  have hfP : IsIdempotentElem fP := by
    change fP.comp fP = fP; rw [← Matrix.toLin'_mul, hP]
  have hfL : IsIdempotentElem fL := by
    change fL.comp fL = fL; rw [← Matrix.toLin'_mul, hPL]
  let RP := LinearMap.range fP
  let KP := LinearMap.ker fP
  let RL := LinearMap.range fL
  let KL := LinearMap.ker fL
  have hP_compl : IsCompl RP KP := by
    refine ⟨?_, codisjoint_iff.mpr ?_⟩
    · rw [Submodule.disjoint_def]
      rintro _ ⟨u, rfl⟩ hker
      have : fP (fP u) = 0 := hker
      rwa [show fP (fP u) = fP u from LinearMap.congr_fun hfP u] at this
    · rw [eq_top_iff]
      intro u _
      have h1 : fP u ∈ RP := ⟨u, rfl⟩
      have h2 : u - fP u ∈ KP := by
        rw [LinearMap.mem_ker, map_sub, show fP (fP u) = fP u from LinearMap.congr_fun hfP u,
          sub_self]
      rw [← add_sub_cancel (fP u) u]
      exact Submodule.add_mem_sup h1 h2
  have hL_compl : ∀ v, v ∈ RL ↔ fL v = v := fun v => by
    constructor
    · rintro ⟨u, rfl⟩; exact LinearMap.congr_fun hfL u
    · intro h; exact ⟨v, h⟩
  have hP_fix : ∀ v, v ∈ RP ↔ fP v = v := fun v => by
    constructor
    · rintro ⟨u, rfl⟩; exact LinearMap.congr_fun hfP u
    · intro h; exact ⟨v, h⟩
  -- Equivalence `S ≃ₗ (RP →ₗ RL) × (KP →ₗ KL)`
  let iso : S ≃ₗ[ℂ] (RP →ₗ[ℂ] RL) × (KP →ₗ[ℂ] KL) :=
    { toFun := fun Y =>
        ({ toFun := fun u => ⟨Y.1 *ᵥ u.1, (hL_compl _).mpr (by
             change PL *ᵥ (Y.1 *ᵥ u.1) = _
             rw [Matrix.mulVec_mulVec, Y.2, ← Matrix.mulVec_mulVec,
               show P *ᵥ u.1 = u.1 from (hP_fix u.1).mp u.2])⟩
           map_add' := fun a b => Subtype.ext (Matrix.mulVec_add _ a.1 b.1)
           map_smul' := fun c a => Subtype.ext (Matrix.mulVec_smul _ c a.1) },
         { toFun := fun w => ⟨Y.1 *ᵥ w.1, by
             rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.mulVec_mulVec, Y.2,
               ← Matrix.mulVec_mulVec, show P *ᵥ w.1 = 0 from w.2, Matrix.mulVec_zero]⟩
           map_add' := fun a b => Subtype.ext (Matrix.mulVec_add _ a.1 b.1)
           map_smul' := fun c a => Subtype.ext (Matrix.mulVec_smul _ c a.1) })
      map_add' := fun Y Z => by apply Prod.ext <;> ext u <;> simp [Matrix.add_mulVec]
      map_smul' := fun c Y => by apply Prod.ext <;> ext u <;> simp [Matrix.smul_mulVec]
      invFun := fun fg =>
        ⟨LinearMap.toMatrix'
          (RL.subtype.comp (fg.1.comp (RP.projectionOnto KP hP_compl)) +
           KL.subtype.comp (fg.2.comp (KP.projectionOnto RP hP_compl.symm))), by
          change PL * _ = _ * P
          apply Matrix.toLin'.injective
          apply LinearMap.ext; intro u
          rcases Submodule.mem_sup.mp (show u ∈ RP ⊔ KP by rw [hP_compl.sup_eq_top]; trivial) with
            ⟨x, hx, y, hy, rfl⟩
          have hxP : P *ᵥ x = x := (hP_fix x).mp hx
          have hyP : P *ᵥ y = 0 := hy
          have hfx : PL *ᵥ (fg.1 ⟨x, hx⟩).1 = (fg.1 ⟨x, hx⟩).1 :=
            (hL_compl _).mp (fg.1 ⟨x, hx⟩).2
          have hfy : PL *ᵥ (fg.2 ⟨y, hy⟩).1 = 0 := (fg.2 ⟨y, hy⟩).2
          simp only [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_toMatrix',
            LinearMap.add_apply, map_add, Matrix.toLin'_apply, hxP, hyP, add_zero,
            Submodule.projectionOnto_apply_of_mem_left hP_compl hx,
            Submodule.projectionOnto_apply_of_mem_right hP_compl hy,
            Submodule.projectionOnto_apply_of_mem_left hP_compl.symm hy,
            Submodule.projectionOnto_apply_of_mem_right hP_compl.symm hx,
            map_zero, Submodule.coe_subtype, zero_add, hfx, hfy]⟩
      left_inv := fun Y => Subtype.ext (by
        apply Matrix.toLin'.injective
        apply LinearMap.ext; intro u
        rcases Submodule.mem_sup.mp (show u ∈ RP ⊔ KP by rw [hP_compl.sup_eq_top]; trivial) with
          ⟨x, hx, y, hy, rfl⟩
        simp [Submodule.projectionOnto_apply_of_mem_left hP_compl hx,
          Submodule.projectionOnto_apply_of_mem_right hP_compl hy,
          Submodule.projectionOnto_apply_of_mem_left hP_compl.symm hy,
          Submodule.projectionOnto_apply_of_mem_right hP_compl.symm hx, Matrix.mulVec_add])
      right_inv := fun fg => by
        apply Prod.ext
        · apply LinearMap.ext; rintro ⟨x, hx⟩; apply Subtype.ext
          change (Matrix.toLin' (LinearMap.toMatrix' _)) x = (fg.1 ⟨x, hx⟩).1
          simp [Submodule.projectionOnto_apply_of_mem_left hP_compl hx,
            Submodule.projectionOnto_apply_of_mem_right hP_compl.symm hx]
        · apply LinearMap.ext; rintro ⟨y, hy⟩; apply Subtype.ext
          change (Matrix.toLin' (LinearMap.toMatrix' _)) y = (fg.2 ⟨y, hy⟩).1
          simp [Submodule.projectionOnto_apply_of_mem_right hP_compl hy,
            Submodule.projectionOnto_apply_of_mem_left hP_compl.symm hy] }
  rw [LinearEquiv.finrank_eq iso, Module.finrank_prod, Module.finrank_linearMap,
    Module.finrank_linearMap]

/-! ### Section 4: The universal `(n, n, n^2 - 2)` obstruction for all `n >= 3` -/

/-- Scaled Parseval identities `A^H A + B^H B = 1` and `A A^H + B B^H = 1` on an irreducible 2D
subspace `U <= M_n(C)`. -/
private lemma irred_two_dim_parseval {G : Type*} [Group G] {n : ℕ}
    {ρa ρb : G →* Matrix.unitaryGroup (Fin n) ℂ} (ha : IsMatIrred ρa) (hb : IsMatIrred ρb)
    {U : Submodule ℂ (CMat n n)} (hUinv : ∀ g, ∀ X ∈ U, matAct (ρa g) (ρb g) X ∈ U)
    {B0 : Fin 2 → CMat n n} (hBU : ∀ i, B0 i ∈ U)
    (hBo : ∀ i j, matIP (B0 i) (B0 j) = if i = j then 1 else 0)
    (hU2 : Module.finrank ℂ U = 2) :
    let s : ℂ := ((Real.sqrt ((n : ℝ) / 2) : ℝ) : ℂ)
    let A := s • B0 0
    let B := s • B0 1
    Aᴴ * A + Bᴴ * B = 1 ∧ A * Aᴴ + B * Bᴴ = 1 := by
  intro s A B
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha.1)
  have hss : star s * s = ((n : ℝ) : ℂ) / 2 := by
    have hsq : Real.sqrt ((n : ℝ) / 2) * Real.sqrt ((n : ℝ) / 2) = (n : ℝ) / 2 :=
      Real.mul_self_sqrt (by positivity)
    simp only [s, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, hsq,
      Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_ofNat]
  -- Unitary `2 x 2` matrix of `matAct (ρa g) (ρb g)` in the orthonormal basis `B0`
  have hu_unit : ∀ g : G,
      let u : CMat 2 2 := fun k j => matIP (B0 k) (matAct (ρa g) (ρb g) (B0 j))
      (∀ j, matAct (ρa g) (ρb g) (B0 j) = ∑ k : Fin 2, u k j • B0 k) ∧
      u * uᴴ = 1 := by
    intro g u
    have hexp : ∀ j, matAct (ρa g) (ρb g) (B0 j) = ∑ k : Fin 2, u k j • B0 k := fun j =>
      mat_onb_expand hBU hBo hU2 (hUinv g (B0 j) (hBU j))
    have huHu : uᴴ * u = 1 := by
      ext i j
      have h1 : matIP (matAct (ρa g) (ρb g) (B0 i)) (matAct (ρa g) (ρb g) (B0 j)) =
          if i = j then 1 else 0 := by rw [matIP_matAct, hBo]
      rw [hexp i, hexp j] at h1
      simp only [Fin.sum_univ_two, matIP_add_left, matIP_add_right, matIP_smul_left,
        matIP_smul_right, hBo] at h1
      change ∑ k : Fin 2, star (u k i) * u k j = if i = j then 1 else 0
      fin_cases i <;> fin_cases j <;>
        (simp only [Fin.sum_univ_two, u, ↓reduceIte, Fin.isValue, Fin.zero_eta, Fin.mk_one,
          Fin.reduceEq, mul_one, mul_zero, add_zero, zero_add] at h1 ⊢;
         linear_combination h1)
    exact ⟨hexp, mul_eq_one_comm.mp huHu⟩
  -- Right sum `R0 = B0 0^H * B0 0 + B0 1^H * B0 1` commutes with `map_star (ρb g)`
  let R0 : CMat n n := (B0 0)ᴴ * B0 0 + (B0 1)ᴴ * B0 1
  have hR0_comm : ∀ g : G,
      ((ρb g : CMat n n).map star) * R0 = R0 * ((ρb g : CMat n n).map star) := by
    intro g
    obtain ⟨hexp, huuH⟩ := hu_unit g
    let u : CMat 2 2 := fun k j => matIP (B0 k) (matAct (ρa g) (ρb g) (B0 j))
    have hconj : ((ρb g : CMat n n).map star) * R0 * (ρb g : CMat n n)ᵀ = R0 := by
      have hterm : ∀ j : Fin 2,
          ((ρb g : CMat n n).map star) * ((B0 j)ᴴ * B0 j) * (ρb g : CMat n n)ᵀ =
            (matAct (ρa g) (ρb g) (B0 j))ᴴ * (matAct (ρa g) (ρb g) (B0 j)) := fun j => by
        simp only [matAct, Matrix.conjTranspose_mul, conjTranspose_transpose_eq_map_star]
        calc (ρb g : CMat n n).map star * ((B0 j)ᴴ * B0 j) * (ρb g : CMat n n)ᵀ
            = (ρb g : CMat n n).map star * (B0 j)ᴴ *
                ((ρa g : CMat n n)ᴴ * (ρa g : CMat n n)) * B0 j * (ρb g : CMat n n)ᵀ := by
              rw [unitary_conj_mul (ρa g), mul_one]; simp only [Matrix.mul_assoc]
          _ = _ := by simp only [Matrix.mul_assoc]
      have hrow : ∀ k l : Fin 2, ∑ j : Fin 2, star (u k j) * u l j =
          if k = l then 1 else 0 := fun k l => by
        have hlk : (u * uᴴ) l k = (1 : CMat 2 2) l k := congrFun (congrFun huuH l) k
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hlk
        rw [show (if k = l then (1 : ℂ) else 0) = if l = k then 1 else 0 by
          by_cases h : k = l <;> simp [h, eq_comm], ← hlk]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      have hexp' : ∀ j : Fin 2, matAct (ρa g) (ρb g) (B0 j) =
          u 0 j • B0 0 + u 1 j • B0 1 := fun j => by
        simpa [Fin.sum_univ_two, u] using hexp j
      calc (ρb g : CMat n n).map star * R0 * (ρb g : CMat n n)ᵀ
          = ∑ j : Fin 2, (matAct (ρa g) (ρb g) (B0 j))ᴴ * (matAct (ρa g) (ρb g) (B0 j)) := by
            simp only [R0, Fin.sum_univ_two, mul_add, add_mul, hterm]
        _ = ∑ k : Fin 2, ∑ l : Fin 2,
              (∑ j : Fin 2, star (u k j) * u l j) • ((B0 k)ᴴ * B0 l) := by
            ext i m
            simp only [hexp', Fin.sum_univ_two, Matrix.conjTranspose_add,
              Matrix.conjTranspose_smul, mul_add, add_mul, Matrix.smul_mul, Matrix.mul_smul,
              Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
            ring
        _ = R0 := by simp only [hrow, Fin.sum_univ_two]; simp [R0]
    calc (ρb g : CMat n n).map star * R0
        = ((ρb g : CMat n n).map star * R0 * (ρb g : CMat n n)ᵀ) *
            (ρb g : CMat n n).map star := by
          rw [Matrix.mul_assoc, unitary_transpose_mul_map_star (ρb g), mul_one]
      _ = R0 * (ρb g : CMat n n).map star := by rw [hconj]
  obtain ⟨cR, hcR⟩ := schur_scalar (isMatIrred_conj hb) R0 hR0_comm
  have hcR_val : cR = 2 / (n : ℂ) := by
    have ht := congrArg Matrix.trace hcR
    have htrR0 : R0.trace = 2 := by
      have h0 : ((B0 0)ᴴ * B0 0).trace = 1 := by simpa [matIP] using hBo 0 0
      have h1 : ((B0 1)ᴴ * B0 1).trace = 1 := by simpa [matIP] using hBo 1 1
      simp only [R0, Matrix.trace_add, h0, h1]; norm_num
    rw [htrR0, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at ht
    have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha.1)
    field_simp [hnc]
    linear_combination -ht
  -- Left sum `L0 = B0 0 * B0 0^H + B0 1 * B0 1^H` commutes with `ρa g`
  let L0 : CMat n n := B0 0 * (B0 0)ᴴ + B0 1 * (B0 1)ᴴ
  have hL0_comm : ∀ g : G, (ρa g : CMat n n) * L0 = L0 * (ρa g : CMat n n) := by
    intro g
    obtain ⟨hexp, huuH⟩ := hu_unit g
    let u : CMat 2 2 := fun k j => matIP (B0 k) (matAct (ρa g) (ρb g) (B0 j))
    have hconj : (ρa g : CMat n n) * L0 * (ρa g : CMat n n)ᴴ = L0 := by
      have hterm : ∀ j : Fin 2,
          (ρa g : CMat n n) * (B0 j * (B0 j)ᴴ) * (ρa g : CMat n n)ᴴ =
            (matAct (ρa g) (ρb g) (B0 j)) * (matAct (ρa g) (ρb g) (B0 j))ᴴ := fun j => by
        simp only [matAct, Matrix.conjTranspose_mul, conjTranspose_transpose_eq_map_star]
        calc (ρa g : CMat n n) * (B0 j * (B0 j)ᴴ) * (ρa g : CMat n n)ᴴ
            = (ρa g : CMat n n) * B0 j *
                ((ρb g : CMat n n)ᵀ * (ρb g : CMat n n).map star) *
                (B0 j)ᴴ * (ρa g : CMat n n)ᴴ := by
              rw [unitary_transpose_mul_map_star (ρb g), mul_one]; simp only [Matrix.mul_assoc]
          _ = _ := by simp only [Matrix.mul_assoc]
      have hrow : ∀ k l : Fin 2, ∑ j : Fin 2, u k j * star (u l j) =
          if k = l then 1 else 0 := fun k l => by
        have hkl : (u * uᴴ) k l = (1 : CMat 2 2) k l := congrFun (congrFun huuH k) l
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hkl
      have hexp' : ∀ j : Fin 2, matAct (ρa g) (ρb g) (B0 j) =
          u 0 j • B0 0 + u 1 j • B0 1 := fun j => by
        simpa [Fin.sum_univ_two, u] using hexp j
      calc (ρa g : CMat n n) * L0 * (ρa g : CMat n n)ᴴ
          = ∑ j : Fin 2, (matAct (ρa g) (ρb g) (B0 j)) * (matAct (ρa g) (ρb g) (B0 j))ᴴ := by
            simp only [L0, Fin.sum_univ_two, mul_add, add_mul, hterm]
        _ = ∑ k : Fin 2, ∑ l : Fin 2,
              (∑ j : Fin 2, u k j * star (u l j)) • (B0 k * (B0 l)ᴴ) := by
            ext i m
            simp only [hexp', Fin.sum_univ_two, Matrix.conjTranspose_add,
              Matrix.conjTranspose_smul, mul_add, add_mul, Matrix.smul_mul, Matrix.mul_smul,
              Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
            ring
        _ = L0 := by simp only [hrow, Fin.sum_univ_two]; simp [L0]
    calc (ρa g : CMat n n) * L0
        = ((ρa g : CMat n n) * L0 * (ρa g : CMat n n)ᴴ) * (ρa g : CMat n n) := by
          rw [Matrix.mul_assoc, unitary_conj_mul (ρa g), mul_one]
      _ = L0 * (ρa g : CMat n n) := by rw [hconj]
  obtain ⟨cL, hcL⟩ := schur_scalar ha L0 hL0_comm
  have hcL_val : cL = 2 / (n : ℂ) := by
    have ht := congrArg Matrix.trace hcL
    have htrL0 : L0.trace = 2 := by
      have h0 : (B0 0 * (B0 0)ᴴ).trace = 1 := by
        rw [Matrix.trace_mul_comm]; simpa [matIP] using hBo 0 0
      have h1 : (B0 1 * (B0 1)ᴴ).trace = 1 := by
        rw [Matrix.trace_mul_comm]; simpa [matIP] using hBo 1 1
      simp only [L0, Matrix.trace_add, h0, h1]; norm_num
    rw [htrL0, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at ht
    have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha.1)
    field_simp [hnc]
    linear_combination -ht
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha.1)
  have hprod : (s * star s) * (2 / (n : ℂ)) = 1 := by
    rw [mul_comm s (star s), hss, Complex.ofReal_natCast,
      div_mul_div_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), div_self hnc]
  have hprod' : (star s * s) * (2 / (n : ℂ)) = 1 := by
    rw [mul_comm (star s) s]; exact hprod
  constructor
  · change (s • B0 0)ᴴ * (s • B0 0) + (s • B0 1)ᴴ * (s • B0 1) = 1
    simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [← smul_add, show (B0 0)ᴴ * B0 0 + (B0 1)ᴴ * B0 1 = R0 from rfl, hcR, hcR_val,
      smul_smul, hprod, one_smul]
  · change (s • B0 0) * (s • B0 0)ᴴ + (s • B0 1) * (s • B0 1)ᴴ = 1
    simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [← smul_add, show B0 0 * (B0 0)ᴴ + B0 1 * (B0 1)ᴴ = L0 from rfl, hcL, hcL_val,
      smul_smul, hprod', one_smul]

private lemma no_codim_two_dim2 {G : Type*} [Group G] {n : ℕ} (hn : 3 ≤ n)
    {ρa ρb : G →* Matrix.unitaryGroup (Fin n) ℂ}
    (ha : IsMatIrred ρa) (hb : IsMatIrred ρb)
    {U : Submodule ℂ (CMat n n)} (hUdim : Module.finrank ℂ U = 2)
    (hUinv : ∀ g : G, ∀ X ∈ U, matAct (ρa g) (ρb g) X ∈ U)
    (hlow : ∀ S : Submodule ℂ (CMat n n),
      (∀ g : G, ∀ Z ∈ S, matAct (ρa g) (ρb g) Z ∈ S) →
      Module.finrank ℂ S < n ^ 2 - 2 → S ≤ U)
    (A0 : Subalgebra ℂ (CMat n n))
    (hA0_U : ∀ Y ∈ A0, ∀ X ∈ U, X * Y ∈ U)
    (hA0_star : ∀ Y ∈ A0, Yᴴ ∈ A0)
    (hA0_inv : ∀ g : G, ∀ Y ∈ A0,
      (ρb g : CMat n n).map star * Y * (ρb g : CMat n n)ᵀ ∈ A0)
    (hA0_ne : ∃ Y0 ∈ A0, Y0 ≠ 0 ∧ Y0.trace = 0)
    (bU : Module.Basis (Fin 2) ℂ U) (φ : A0 →ₐ[ℂ] CMat 2 2)
    (hφ_inj : Function.Injective φ)
    (hφ_def : ∀ (Y : A0) (i j : Fin 2),
      φ Y i j = bU.repr ⟨(bU i).1 * Y.1, hA0_U Y.1 Y.2 (bU i).1 (bU i).2⟩ j)
    (hd2 : Module.finrank ℂ A0 = 2) : False := by
    let s : ℂ := ((Real.sqrt ((n : ℝ) / 2) : ℝ) : ℂ)
    have hs_ne : s ≠ 0 := Complex.ofReal_ne_zero.mpr
      (ne_of_gt (Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr (by omega)) (by norm_num))))
    -- Extract a Hermitian `H ∈ A0` not in `C • 1`
    have hex_herm : ∃ H ∈ A0, Hᴴ = H ∧ ∀ c : ℂ, H ≠ c • 1 := by
      rcases hA0_ne with ⟨Y0, hY0A, hY0ne, hY0tr⟩
      let H1 : CMat n n := ((2⁻¹ : ℂ)) • (Y0 + Y0ᴴ)
      let H2 : CMat n n := ((-Complex.I * 2⁻¹ : ℂ)) • (Y0 - Y0ᴴ)
      have hH1A : H1 ∈ A0 := A0.smul_mem (A0.add_mem hY0A (hA0_star Y0 hY0A)) _
      have hH2A : H2 ∈ A0 := A0.smul_mem (A0.sub_mem hY0A (hA0_star Y0 hY0A)) _
      have hH1s : H1ᴴ = H1 := by
        simp [H1, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, add_comm]
      have hH2s : H2ᴴ = H2 := by
        simp only [H2, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
          Matrix.conjTranspose_conjTranspose, star_mul, star_neg, Complex.star_def,
          Complex.conj_I, neg_neg, map_inv₀, Complex.conj_ofNat]
        ext i j; simp [smul_eq_mul]; ring
      have htr1 : H1.trace = 0 := by
        simp [H1, Matrix.trace_add, Matrix.trace_conjTranspose, hY0tr]
      have htr2 : H2.trace = 0 := by
        simp [H2, Matrix.trace_sub, Matrix.trace_conjTranspose, hY0tr]
      have hns_of_ne : ∀ H : CMat n n, H ≠ 0 → H.trace = 0 → ∀ c : ℂ, H ≠ c • 1 := by
        intro H hH htr c hc
        have ht := congrArg Matrix.trace hc
        rw [htr, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at ht
        have hc0 : c = 0 :=
          (mul_eq_zero.mp ht.symm).resolve_right (Nat.cast_ne_zero.mpr (by omega))
        rw [hc0, zero_smul] at hc
        exact hH hc
      by_cases h1 : H1 ≠ 0
      · exact ⟨H1, hH1A, hH1s, hns_of_ne H1 h1 htr1⟩
      · have h2 : H2 ≠ 0 := by
          intro h2z
          apply hY0ne
          have hdecomp : Y0 = H1 + Complex.I • H2 := by
            simp only [H1, H2, smul_smul]
            rw [show Complex.I * (-Complex.I * 2⁻¹) = (2⁻¹ : ℂ) by
              rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]]
            ext i j; simp [smul_eq_mul]; ring
          rw [hdecomp, not_not.mp h1, h2z, smul_zero, add_zero]
        exact ⟨H2, hH2A, hH2s, hns_of_ne H2 h2 htr2⟩
    rcases hex_herm with ⟨H, hHA, hHs, hHns⟩
    have h1H_li : LinearIndependent ℂ (![⟨1, A0.one_mem⟩, ⟨H, hHA⟩] : Fin 2 → A0) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hm : g 0 • (1 : CMat n n) + g 1 • H = 0 := by
        simpa [Fin.sum_univ_two] using congrArg Subtype.val hg
      have hg1 : g 1 = 0 := by
        by_contra h1
        apply hHns (-(g 1)⁻¹ * g 0)
        have := congrArg ((g 1)⁻¹ • ·) hm
        simp only [smul_add, smul_smul, inv_mul_cancel₀ h1, one_smul, smul_zero] at this
        rw [neg_mul, neg_smul]
        exact eq_neg_of_add_eq_zero_right this
      rw [hg1, zero_smul, add_zero] at hm
      have h1ne : (1 : CMat n n) ≠ 0 := fun h => by
        have h00 : (1 : ℂ) = 0 := by
          simpa using congrFun (congrFun h ⟨0, by omega⟩) ⟨0, by omega⟩
        exact one_ne_zero h00
      have hg0 : g 0 = 0 := (smul_eq_zero.mp hm).resolve_right h1ne
      intro i; fin_cases i <;> assumption
    have hA0_span : Submodule.span ℂ (Set.range (![⟨1, A0.one_mem⟩, ⟨H, hHA⟩] : Fin 2 → A0)) =
        ⊤ := Submodule.eq_top_of_finrank_eq
      (by rw [finrank_span_eq_card h1H_li, Fintype.card_fin, hd2])
    -- `H^2 = α • 1 + β • H`
    have hH2_mem : (⟨H * H, A0.mul_mem hHA hHA⟩ : A0) ∈
        Submodule.span ℂ (Set.range (![⟨1, A0.one_mem⟩, ⟨H, hHA⟩] : Fin 2 → A0)) := by
      rw [hA0_span]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hH2_mem
    rcases hH2_mem with ⟨ab, hab⟩
    have hH2 : H * H = ab 0 • 1 + ab 1 • H := by
      simpa [Fin.sum_univ_two] using (congrArg Subtype.val hab).symm
    -- Factor `z^2 - ab 1 * z - ab 0 = (z - r1)(z - r2)`
    obtain ⟨r1, hr1⟩ := exists_quadratic_root 1 (-ab 1) (-ab 0) one_ne_zero
    let r2 : ℂ := ab 1 - r1
    have hsum_r : r1 + r2 = ab 1 := by simp [r2]
    have hprod_r : r1 * r2 = -ab 0 := by simp [r2]; linear_combination -hr1
    have hfacH : (H - r1 • 1) * (H - r2 • 1) = 0 := by
      simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul,
        smul_smul, hH2]
      rw [show ab 1 = r1 + r2 from hsum_r.symm,
        show ab 0 = -(r1 * r2) by linear_combination hprod_r]
      ext i j; simp [smul_eq_mul]; ring
    have hherm_real : ∀ r : ℂ, (∃ v : CVec n, v ≠ 0 ∧ H *ᵥ v = r • v) → star r = r := by
      intro r ⟨v, hv0, hHv⟩
      have h1 : vecIP v (H *ᵥ v) = vecIP (H *ᵥ v) v := by
        rw [← vecIP_mulVec_left, hHs]
      rw [hHv, vecIP_smul_right, vecIP_smul_left] at h1
      exact (mul_right_cancel₀ (vecIP_self_eq_zero.not.mpr hv0) h1).symm
    have hr12_ne : r1 ≠ r2 := by
      intro heq
      rw [← heq] at hfacH
      -- Every eigenvalue of `H` equals `r1`, so `r1` is real, hence `(H - r1)^H (H - r1) = 0`
      obtain ⟨r, v, hv0, hHv⟩ := exists_matrix_eigenvalue_pos (by omega) H
      have h0 : ((H - r1 • 1) * (H - r1 • 1)) *ᵥ v = 0 := by rw [hfacH, Matrix.zero_mulVec]
      have h1 : (H - r1 • 1) *ᵥ v = (r - r1) • v := by
        simp [Matrix.sub_mulVec, hHv, Matrix.smul_mulVec, sub_smul]
      rw [← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul, h1, smul_smul] at h0
      have hrr1 : r = r1 := sub_eq_zero.mp (mul_self_eq_zero.mp
        ((smul_eq_zero.mp h0).resolve_right hv0))
      have hr1s : star r1 = r1 := hrr1 ▸ hherm_real r ⟨v, hv0, hHv⟩
      have hconj : (H - r1 • 1)ᴴ = H - r1 • 1 := by
        simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hHs, hr1s]
      have hzero : H - r1 • 1 = 0 := conjTranspose_mul_self_eq_zero.mp (by rwa [hconj])
      exact hHns r1 (sub_eq_zero.mp hzero)
    let P : CMat n n := (r1 - r2)⁻¹ • (H - r2 • 1)
    have hPA : P ∈ A0 :=
      A0.smul_mem (A0.sub_mem hHA (A0.smul_mem A0.one_mem r2)) _
    have hsub_ne : r1 - r2 ≠ 0 := sub_ne_zero.mpr hr12_ne
    have hP_idem : P * P = P := by
      have h1 : (H - r2 • 1) * (H - r2 • 1) = (r1 - r2) • (H - r2 • 1) := by
        calc (H - r2 • 1) * (H - r2 • 1)
            = (H - r1 • 1) * (H - r2 • 1) + (r1 - r2) • (H - r2 • 1) := by
              simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
              ext i j; simp [smul_eq_mul]; ring
          _ = (r1 - r2) • (H - r2 • 1) := by rw [hfacH, zero_add]
      simp only [P, Matrix.smul_mul, Matrix.mul_smul, h1, smul_smul]
      rw [inv_mul_cancel₀ hsub_ne, mul_one]
    have hP_ne0 : P ≠ 0 := fun h =>
      hHns r2 (sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left (inv_ne_zero hsub_ne)))
    have hP_ne1 : P ≠ 1 := fun h => by
      have h1 := congrArg ((r1 - r2) • ·) h
      simp only [P, smul_smul, mul_inv_cancel₀ hsub_ne, one_smul] at h1
      exact hHns r1 (by
        calc H = (H - r2 • 1) + r2 • 1 := (sub_add_cancel _ _).symm
          _ = r1 • 1 := by rw [h1]; ext i j; simp [smul_eq_mul]; ring)
    have hP_herm : Pᴴ = P := by
      -- Both `r1` and `r2` are eigenvalues of `H` (as `P ≠ 0` and `P ≠ 1`), hence real
      obtain ⟨v1, hv1⟩ : ∃ v1 : CVec n, P *ᵥ v1 ≠ 0 := by
        by_contra hall
        apply hP_ne0; apply Matrix.toLin'.injective; apply LinearMap.ext; intro v
        rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.zero_mulVec]
        exact not_not.mp fun h => hall ⟨v, h⟩
      have hHv1 : H *ᵥ (P *ᵥ v1) = r1 • (P *ᵥ v1) := by
        have : (H - r1 • 1) * P = 0 := by
          simp only [P, Matrix.mul_smul, hfacH, smul_zero]
        have h0 : (H - r1 • 1) *ᵥ (P *ᵥ v1) = 0 := by
          rw [Matrix.mulVec_mulVec, this, Matrix.zero_mulVec]
        have h1 : (r1 • (1 : CMat n n)) *ᵥ (P *ᵥ v1) = r1 • (P *ᵥ v1) := by
          rw [Matrix.smul_mulVec, Matrix.one_mulVec]
        rw [Matrix.sub_mulVec, h1] at h0
        exact sub_eq_zero.mp h0
      obtain ⟨v2, hv2⟩ : ∃ v2 : CVec n, (1 - P) *ᵥ v2 ≠ 0 := by
        by_contra hall
        apply hP_ne1; symm; apply sub_eq_zero.mp
        apply Matrix.toLin'.injective; apply LinearMap.ext; intro v
        rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.zero_mulVec]
        exact not_not.mp fun h => hall ⟨v, h⟩
      have hHv2 : H *ᵥ ((1 - P) *ᵥ v2) = r2 • ((1 - P) *ᵥ v2) := by
        have h1P : 1 - P = -(r1 - r2)⁻¹ • (H - r1 • 1) := by
          simp only [P, neg_smul]
          have : (r1 - r2) • (1 - (r1 - r2)⁻¹ • (H - r2 • 1) +
              (r1 - r2)⁻¹ • (H - r1 • 1)) = 0 := by
            rw [smul_add, smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hsub_ne, one_smul,
              one_smul]
            ext i j
            simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
              smul_eq_mul]
            ring
          exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp this).resolve_left hsub_ne)
        have hcomm : (H - r2 • 1) * (H - r1 • 1) = 0 := by
          simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul,
            smul_smul, hH2]
          rw [show ab 1 = r1 + r2 from hsum_r.symm,
        show ab 0 = -(r1 * r2) by linear_combination hprod_r]
          ext i j; simp [smul_eq_mul]; ring
        have : (H - r2 • 1) * (1 - P) = 0 := by
          rw [h1P, Matrix.mul_smul, hcomm, smul_zero]
        have h0 : ((H - r2 • 1) * (1 - P)) *ᵥ v2 = 0 := by rw [this, Matrix.zero_mulVec]
        rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h0
        exact sub_eq_zero.mp h0
      have hr1s := hherm_real r1 ⟨P *ᵥ v1, hv1, hHv1⟩
      have hr2s := hherm_real r2 ⟨(1 - P) *ᵥ v2, hv2, hHv2⟩
      simp [P, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, hHs, hr1s, hr2s]
    -- `A0 = span {P, 1 - P}` and its only nontrivial idempotents are `P` and `1 - P`
    have hP1P_span : ∀ Q ∈ A0, ∃ a b : ℂ, Q = a • P + b • (1 - P) := by
      intro Q hQ
      have hliP : LinearIndependent ℂ
          (![⟨P, hPA⟩, ⟨1 - P, A0.sub_mem A0.one_mem hPA⟩] : Fin 2 → A0) := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hm : g 0 • P + g 1 • (1 - P) = 0 := by
          simpa [Fin.sum_univ_two] using congrArg Subtype.val hg
        have hg0 : g 0 = 0 := by
          have := congrArg (· * P) hm
          simp only [add_mul, Matrix.smul_mul, sub_mul, one_mul, hP_idem, sub_self, smul_zero,
            add_zero, zero_mul] at this
          exact (smul_eq_zero.mp this).resolve_right hP_ne0
        have hg1 : g 1 = 0 := by
          rw [hg0, zero_smul, zero_add] at hm
          exact (smul_eq_zero.mp hm).resolve_right (sub_ne_zero.mpr hP_ne1.symm)
        intro i; fin_cases i <;> assumption
      have htop : Submodule.span ℂ
          (Set.range (![⟨P, hPA⟩, ⟨1 - P, A0.sub_mem A0.one_mem hPA⟩] : Fin 2 → A0)) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hliP, Fintype.card_fin, hd2])
      have hm : (⟨Q, hQ⟩ : A0) ∈ Submodule.span ℂ
          (Set.range (![⟨P, hPA⟩, ⟨1 - P, A0.sub_mem A0.one_mem hPA⟩] : Fin 2 → A0)) := by
        rw [htop]; trivial
      rw [Submodule.mem_span_range_iff_exists_fun] at hm
      rcases hm with ⟨g, hg⟩
      exact ⟨g 0, g 1, by simpa [Fin.sum_univ_two] using (congrArg Subtype.val hg).symm⟩
    have hP_dich : ∀ g : G,
        let Pg := (ρb g : CMat n n).map star * P * (ρb g : CMat n n)ᵀ
        Pg = P ∨ Pg = 1 - P := by
      intro g Pg
      obtain ⟨a, b, hab⟩ := hP1P_span Pg (hA0_inv g P hPA)
      have hPg2 : Pg * Pg = Pg := by
        calc (ρb g : CMat n n).map star * P * (ρb g : CMat n n)ᵀ *
              ((ρb g : CMat n n).map star * P * (ρb g : CMat n n)ᵀ)
            = (ρb g : CMat n n).map star * P *
              ((ρb g : CMat n n)ᵀ * (ρb g : CMat n n).map star) * P * (ρb g : CMat n n)ᵀ := by
              simp only [Matrix.mul_assoc]
          _ = Pg := by
              rw [unitary_transpose_mul_map_star (ρb g), Matrix.mul_one,
                show (ρb g : CMat n n).map star * P * P =
                  (ρb g : CMat n n).map star * (P * P) from Matrix.mul_assoc _ _ _, hP_idem]
      have ha2 : a * a = a := by
        have h1 : Pg * P = a • P := by
          rw [hab, add_mul, Matrix.smul_mul, hP_idem, Matrix.smul_mul, sub_mul, one_mul, hP_idem,
            sub_self, smul_zero, add_zero]
        have h2 : (Pg * Pg) * P = (a * a) • P := by
          rw [Matrix.mul_assoc, h1, Matrix.mul_smul, h1, smul_smul]
        rw [hPg2, h1] at h2
        have h3 : (a * a - a) • P = 0 := by rw [sub_smul, h2, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp h3).resolve_right hP_ne0)
      have hb2 : b * b = b := by
        have h1P_ne : 1 - P ≠ 0 := sub_ne_zero.mpr hP_ne1.symm
        have h1 : Pg * (1 - P) = b • (1 - P) := by
          rw [hab, add_mul, Matrix.smul_mul, mul_sub, mul_one, hP_idem, sub_self, smul_zero,
            zero_add, Matrix.smul_mul, sub_mul, one_mul, mul_sub, mul_one, hP_idem, sub_self,
            sub_zero]
        have h2 : (Pg * Pg) * (1 - P) = (b * b) • (1 - P) := by
          rw [Matrix.mul_assoc, h1, Matrix.mul_smul, h1, smul_smul]
        rw [hPg2, h1] at h2
        have h3 : (b * b - b) • (1 - P) = 0 := by rw [sub_smul, h2, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp h3).resolve_right h1P_ne)
      have ha01 : a = 0 ∨ a = 1 := by
        have : a * (a - 1) = 0 := by linear_combination ha2
        exact (mul_eq_zero.mp this).imp_right sub_eq_zero.mp
      have hb01 : b = 0 ∨ b = 1 := by
        have : b * (b - 1) = 0 := by linear_combination hb2
        exact (mul_eq_zero.mp this).imp_right sub_eq_zero.mp
      rcases ha01 with rfl | rfl <;> rcases hb01 with rfl | rfl
      · exfalso; apply hP_ne0
        simp only [zero_smul, add_zero] at hab
        calc P = ((ρb g : CMat n n)ᵀ * (ρb g : CMat n n).map star) * P *
              ((ρb g : CMat n n)ᵀ * (ρb g : CMat n n).map star) := by
              rw [unitary_transpose_mul_map_star (ρb g), Matrix.one_mul, Matrix.mul_one]
          _ = (ρb g : CMat n n)ᵀ * Pg * (ρb g : CMat n n).map star := by
              simp only [Pg, Matrix.mul_assoc]
          _ = 0 := by rw [hab, Matrix.mul_zero, Matrix.zero_mul]
      · right; simpa using hab
      · left; simpa using hab
      · exfalso; apply hP_ne1
        have h1 : Pg = 1 := by rw [hab, one_smul, one_smul, add_sub_cancel]
        calc P = ((ρb g : CMat n n)ᵀ * (ρb g : CMat n n).map star) * P *
              ((ρb g : CMat n n)ᵀ * (ρb g : CMat n n).map star) := by
              rw [unitary_transpose_mul_map_star (ρb g), Matrix.one_mul, Matrix.mul_one]
          _ = (ρb g : CMat n n)ᵀ * Pg * (ρb g : CMat n n).map star := by
              simp only [Pg, Matrix.mul_assoc]
          _ = 1 := by rw [h1, Matrix.mul_one, unitary_transpose_mul_map_star (ρb g)]
    -- Some `g0` swaps `P` and `1 - P` (else `P` commutes with `conj(ρb)`, contradiction)
    have hex_swap : ∃ g0 : G, (ρb g0 : CMat n n).map star * P * (ρb g0 : CMat n n)ᵀ = 1 - P := by
      by_contra hall
      have hcomm : ∀ g : G,
          (ρb g : CMat n n).map star * P = P * (ρb g : CMat n n).map star := by
        intro g
        have hfix : (ρb g : CMat n n).map star * P * (ρb g : CMat n n)ᵀ = P :=
          (hP_dich g).resolve_right (fun h => hall ⟨g, h⟩)
        calc (ρb g : CMat n n).map star * P
            = ((ρb g : CMat n n).map star * P * (ρb g : CMat n n)ᵀ) *
                (ρb g : CMat n n).map star := by
              rw [Matrix.mul_assoc, unitary_transpose_mul_map_star (ρb g), Matrix.mul_one]
          _ = P * (ρb g : CMat n n).map star := by rw [hfix]
      obtain ⟨c, hc⟩ := schur_scalar (isMatIrred_conj hb) P hcomm
      have hc2 : c * c = c := by
        have h1 : P * P = P := hP_idem
        rw [hc, Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul] at h1
        have h2 : (c * c - c) • (1 : CMat n n) = 0 := by rw [sub_smul, h1, sub_self]
        have h1ne : (1 : CMat n n) ≠ 0 := fun h => by
          have h00 : (1 : ℂ) = 0 := by
            simpa using congrFun (congrFun h ⟨0, by omega⟩) ⟨0, by omega⟩
          exact one_ne_zero h00
        exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right h1ne)
      have hc01 : c = 0 ∨ c = 1 :=
        (mul_eq_zero.mp (show c * (c - 1) = 0 by linear_combination hc2)).imp_right sub_eq_zero.mp
      rcases hc01 with rfl | rfl
      · exact hP_ne0 (by simpa using hc)
      · exact hP_ne1 (by simpa using hc)
    rcases hex_swap with ⟨g0, hg0⟩
    -- Hence `rank P = rank (1 - P) = m` with `n = 2 * m` and `m ≥ 2`
    let m := Module.finrank ℂ (LinearMap.range (Matrix.toLin' P))
    have hkerP : Module.finrank ℂ (LinearMap.ker (Matrix.toLin' P)) = m := by
      have hker_eq :
          LinearMap.ker (Matrix.toLin' P) = LinearMap.range (Matrix.toLin' (1 - P)) := by
        ext v
        simp only [LinearMap.mem_ker, LinearMap.mem_range, Matrix.toLin'_apply]
        refine ⟨fun hv => ⟨v, by simp [Matrix.sub_mulVec, hv]⟩, ?_⟩
        rintro ⟨u, rfl⟩
        rw [Matrix.mulVec_mulVec, mul_sub, mul_one, hP_idem, sub_self, Matrix.zero_mulVec]
      rw [hker_eq, ← hg0]
      let U0 := (ρb g0 : CMat n n).map star
      let e1 : LinearMap.range (Matrix.toLin' P) ≃ₗ[ℂ]
          LinearMap.range (Matrix.toLin' (U0 * P * (ρb g0 : CMat n n)ᵀ)) :=
        { toFun := fun v => ⟨U0 *ᵥ v.1, by
            rcases v.2 with ⟨u, hu⟩
            refine ⟨U0 *ᵥ u, ?_⟩
            rw [← hu]
            simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec]
            rw [Matrix.mul_assoc (U0 * P), unitary_transpose_mul_map_star (ρb g0),
              Matrix.mul_one]⟩
          map_add' := fun a b => Subtype.ext (Matrix.mulVec_add _ a.1 b.1)
          map_smul' := fun c a => Subtype.ext (Matrix.mulVec_smul _ c a.1)
          invFun := fun w => ⟨(ρb g0 : CMat n n)ᵀ *ᵥ w.1, by
            rcases w.2 with ⟨u, hu⟩
            refine ⟨(ρb g0 : CMat n n)ᵀ *ᵥ u, ?_⟩
            rw [← hu]
            simp only [U0, Matrix.toLin'_apply, Matrix.mulVec_mulVec]
            rw [← Matrix.mul_assoc ((ρb g0 : CMat n n)ᵀ),
              ← Matrix.mul_assoc ((ρb g0 : CMat n n)ᵀ),
              unitary_transpose_mul_map_star (ρb g0), Matrix.one_mul]⟩
          left_inv := fun v => Subtype.ext (by
            change (ρb g0 : CMat n n)ᵀ *ᵥ (U0 *ᵥ v.1) = v.1
            rw [Matrix.mulVec_mulVec, unitary_transpose_mul_map_star (ρb g0),
              Matrix.one_mulVec])
          right_inv := fun w => Subtype.ext (by
            change U0 *ᵥ ((ρb g0 : CMat n n)ᵀ *ᵥ w.1) = w.1
            rw [Matrix.mulVec_mulVec, unitary_map_star_mul_transpose (ρb g0),
              Matrix.one_mulVec]) }
      exact (LinearEquiv.finrank_eq e1).symm
    have hnm : n = 2 * m := by
      have h := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' P)
      rw [Module.finrank_pi, Fintype.card_fin, hkerP] at h
      change m + m = n at h; omega
    have hm2 : 2 ≤ m := by omega
    -- Decompose `U = UP ⊕ UQ` where `UP = {X ∈ U | X * P = X}`, `UQ = {X ∈ U | X * P = 0}`
    let rP : Module.End ℂ U :=
      { toFun := fun X => ⟨X.1 * P, hA0_U P hPA X.1 X.2⟩
        map_add' := fun X Y => Subtype.ext (add_mul _ _ _)
        map_smul' := fun c X => Subtype.ext (Matrix.smul_mul _ _ _) }
    have hrP_ne0 : LinearMap.range rP ≠ ⊥ := by
      intro hbot
      apply hP_ne0
      have h : φ ⟨P, hPA⟩ = 0 := by
        ext i j
        have hi : rP (bU i) = 0 := (Submodule.eq_bot_iff _).mp hbot _ ⟨bU i, rfl⟩
        rw [hφ_def]; change bU.repr (rP (bU i)) j = 0
        rw [hi, map_zero, Finsupp.zero_apply]
      exact congrArg Subtype.val (hφ_inj (h.trans (map_zero φ).symm))
    have hrP_ker_ne0 : LinearMap.ker rP ≠ ⊥ := by
      intro hbot
      apply hP_ne1
      have h : φ ⟨1 - P, A0.sub_mem A0.one_mem hPA⟩ = 0 := by
        ext i j
        have hi : rP ⟨(bU i).1 * (1 - P), hA0_U _ (A0.sub_mem A0.one_mem hPA) _ (bU i).2⟩ = 0 :=
          Subtype.ext (by
            change (bU i).1 * (1 - P) * P = 0
            rw [Matrix.mul_assoc, sub_mul, one_mul, hP_idem, sub_self, mul_zero])
        have hz := (Submodule.eq_bot_iff _).mp hbot _ hi
        rw [hφ_def]; change bU.repr _ j = 0; rw [hz, map_zero, Finsupp.zero_apply]
      exact (sub_eq_zero.mp (congrArg Subtype.val (hφ_inj (h.trans (map_zero φ).symm)))).symm
    have hrP_dim : Module.finrank ℂ (LinearMap.range rP) = 1 ∧
        Module.finrank ℂ (LinearMap.ker rP) = 1 := by
      have h1 := LinearMap.finrank_range_add_finrank_ker rP
      have h2 : 0 < Module.finrank ℂ (LinearMap.range rP) :=
        Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hrP_ne0)
      have h3 : 0 < Module.finrank ℂ (LinearMap.ker rP) :=
        Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hrP_ker_ne0)
      omega
    obtain ⟨bP, hbP, hbPo⟩ := exists_mat_onb 1 ((LinearMap.range rP).map U.subtype)
      (by rw [Submodule.finrank_map_subtype_eq, hrP_dim.1])
    obtain ⟨bQ, hbQ, hbQo⟩ := exists_mat_onb 1 ((LinearMap.ker rP).map U.subtype)
      (by rw [Submodule.finrank_map_subtype_eq, hrP_dim.2])
    have hbP_fix : bP 0 * P = bP 0 := by
      rcases hbP 0 with ⟨_, ⟨X, rfl⟩, hXeq⟩
      rw [← hXeq]; change X.1 * P * P = X.1 * P; rw [Matrix.mul_assoc, hP_idem]
    have hbQ_zero : bQ 0 * P = 0 := by
      rcases hbQ 0 with ⟨X, hX, hXeq⟩
      rw [← hXeq]; exact congrArg Subtype.val hX
    have hbPQ_orth : matIP (bP 0) (bQ 0) = 0 := by
      rw [← hbP_fix]
      simp only [matIP, Matrix.conjTranspose_mul, hP_herm]
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hbQ_zero, zero_mul, Matrix.trace_zero]
    let B1 : Fin 2 → CMat n n := ![bP 0, bQ 0]
    have hB1U : ∀ i, B1 i ∈ U := fun i => by
      fin_cases i
      · rcases hbP 0 with ⟨X, _, hXeq⟩; simp [B1, ← hXeq]
      · rcases hbQ 0 with ⟨X, _, hXeq⟩; simp [B1, ← hXeq]
    have hB1o : ∀ i j, matIP (B1 i) (B1 j) = if i = j then 1 else 0 := fun i j => by
      fin_cases i <;> fin_cases j
      · simpa [B1] using hbPo 0 0
      · simpa [B1] using hbPQ_orth
      · have := congrArg star hbPQ_orth
        rw [matIP_conj_symm, star_zero] at this
        simpa [B1] using this
      · simpa [B1] using hbQo 0 0
    obtain ⟨hR1, hL1⟩ := irred_two_dim_parseval ha hb hUinv hB1U hB1o hUdim
    let A1 : CMat n n := s • bP 0
    let Q1 : CMat n n := s • bQ 0
    have hA1P : A1 * P = A1 := by simp [A1, hbP_fix]
    have hQ1P : Q1 * P = 0 := by simp [Q1, hbQ_zero]
    have hA1A1 : A1ᴴ * A1 = P := by
      have h1 : (A1ᴴ * A1 + Q1ᴴ * Q1) * P = 1 * P := congrArg (· * P) hR1
      rwa [add_mul, Matrix.mul_assoc, hA1P, Matrix.mul_assoc, hQ1P, mul_zero, add_zero,
        one_mul] at h1
    have hQ1Q1 : Q1ᴴ * Q1 = 1 - P := by
      have : A1ᴴ * A1 + Q1ᴴ * Q1 = 1 := hR1
      rw [hA1A1] at this
      exact eq_sub_of_add_eq' this
    let PL : CMat n n := A1 * A1ᴴ
    have hPL_idem : PL * PL = PL := by
      calc A1 * A1ᴴ * (A1 * A1ᴴ) = A1 * (A1ᴴ * A1) * A1ᴴ := by simp only [Matrix.mul_assoc]
        _ = PL := by rw [hA1A1, hA1P]
    have h1PL : 1 - PL = Q1 * Q1ᴴ := (eq_sub_of_add_eq' hL1).symm
    have hA1ne : A1 ≠ 0 := fun h => by
      rw [h, mul_zero] at hA1A1; exact hP_ne0 hA1A1.symm
    have hQ1ne : Q1 ≠ 0 := fun h => by
      rw [h, mul_zero] at hQ1Q1; exact hP_ne1 (sub_eq_zero.mp hQ1Q1.symm).symm
    have hrkPL : Module.finrank ℂ (LinearMap.range (Matrix.toLin' PL)) = m := by
      -- `A1` restricts to an isomorphism `range P ≃ₗ range PL` (inverse `A1^H`)
      let e : LinearMap.range (Matrix.toLin' P) ≃ₗ[ℂ] LinearMap.range (Matrix.toLin' PL) :=
        { toFun := fun v => ⟨A1 *ᵥ v.1, by
            rcases v.2 with ⟨u, hu⟩; rw [← hu]
            refine ⟨A1 *ᵥ u, ?_⟩
            simp only [PL, Matrix.toLin'_apply, Matrix.mulVec_mulVec]
            rw [Matrix.mul_assoc, hA1A1, hA1P]⟩
          map_add' := fun a b => Subtype.ext (Matrix.mulVec_add _ a.1 b.1)
          map_smul' := fun c a => Subtype.ext (Matrix.mulVec_smul _ c a.1)
          invFun := fun w => ⟨A1ᴴ *ᵥ w.1, by
            rcases w.2 with ⟨u, hu⟩; rw [← hu]
            refine ⟨A1ᴴ *ᵥ u, ?_⟩
            simp only [PL, Matrix.toLin'_apply, Matrix.mulVec_mulVec]
            rw [← Matrix.mul_assoc, hA1A1]⟩
          left_inv := fun v => Subtype.ext (by
            rcases v.2 with ⟨u, hu⟩; dsimp only; rw [← hu]
            simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec]
            rw [← Matrix.mul_assoc, hA1A1, hP_idem])
          right_inv := fun w => Subtype.ext (by
            rcases w.2 with ⟨u, hu⟩; dsimp only; rw [← hu]
            simp only [PL, Matrix.toLin'_apply, Matrix.mulVec_mulVec]
            have : A1 * (A1ᴴ * (A1 * A1ᴴ)) = A1 * A1ᴴ := by
              calc A1 * (A1ᴴ * (A1 * A1ᴴ)) = (A1 * A1ᴴ) * (A1 * A1ᴴ) := by
                    simp only [Matrix.mul_assoc]
                _ = A1 * A1ᴴ := hPL_idem
            rw [this]) }
      exact (LinearEquiv.finrank_eq e).symm
    have hkerPL : Module.finrank ℂ (LinearMap.ker (Matrix.toLin' PL)) = m := by
      have h := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' PL)
      have hfn : Module.finrank ℂ (CVec n) = n := by rw [Module.finrank_pi, Fintype.card_fin]
      rw [hfn, hrkPL] at h; omega
    have hUP_line : ∀ Z ∈ U, Z * P = Z → ∃ c : ℂ, Z = c • A1 := by
      intro Z hZ hZP
      have hm : Z ∈ (LinearMap.range rP).map U.subtype :=
        ⟨⟨Z, hZ⟩, ⟨⟨Z, hZ⟩, Subtype.ext hZP⟩, rfl⟩
      have hex := mat_onb_expand hbP hbPo
        (by rw [Submodule.finrank_map_subtype_eq, hrP_dim.1]) hm
      simp only [Fin.sum_univ_one] at hex
      exact ⟨matIP (bP 0) Z * s⁻¹, by
        rw [smul_smul, mul_assoc, inv_mul_cancel₀ hs_ne, mul_one]; exact hex⟩
    have hUQ_line : ∀ Z ∈ U, Z * P = 0 → ∃ c : ℂ, Z = c • Q1 := by
      intro Z hZ hZP
      have hm : Z ∈ (LinearMap.ker rP).map U.subtype :=
        ⟨⟨Z, hZ⟩, Subtype.ext hZP, rfl⟩
      have hex := mat_onb_expand hbQ hbQo
        (by rw [Submodule.finrank_map_subtype_eq, hrP_dim.2]) hm
      simp only [Fin.sum_univ_one] at hex
      exact ⟨matIP (bQ 0) Z * s⁻¹, by
        rw [smul_smul, mul_assoc, inv_mul_cancel₀ hs_ne, mul_one]; exact hex⟩
    have hA1_ip : matIP A1 A1 ≠ 0 := matIP_self_eq_zero.not.mpr hA1ne
    have hAQ_ip : matIP Q1 Q1 = matIP A1 A1 := by
      simp [A1, Q1, matIP_smul_left, matIP_smul_right, hbPo, hbQo]
    -- Build the invariant subspace `Sp = {Y | PL * Y = Y * P}` of dimension `2 * m^2`
    let Sp : Submodule ℂ (CMat n n) :=
      { carrier := {Y | PL * Y = Y * P}
        zero_mem' := by simp
        add_mem' := fun {Y1 Y2} h1 h2 => by
          change PL * (Y1 + Y2) = (Y1 + Y2) * P; rw [mul_add, add_mul, h1, h2]
        smul_mem' := fun c Y hY => by
          change PL * (c • Y) = (c • Y) * P; rw [Matrix.mul_smul, Matrix.smul_mul, hY] }
    have hSp_dim : Module.finrank ℂ Sp = 2 * m ^ 2 := by
      have h := finrank_intertwiner_proj PL P hPL_idem hP_idem
      change Module.finrank ℂ Sp = _ at h
      rw [h, hrkPL, hkerP, hkerPL]
      change m * m + m * m = 2 * m ^ 2; ring
    have hSp_inv : ∀ g : G, ∀ Y ∈ Sp, matAct (ρa g) (ρb g) Y ∈ Sp := by
      intro g Y hY
      have hYeq : PL * Y = Y * P := hY
      have hA1_conj : (ρa g : CMat n n) * PL * (ρa g : CMat n n)ᴴ =
          matAct (ρa g) (ρb g) A1 * (matAct (ρa g) (ρb g) A1)ᴴ := by
        simp only [PL, matAct, Matrix.conjTranspose_mul, conjTranspose_transpose_eq_map_star]
        calc (ρa g : CMat n n) * (A1 * A1ᴴ) * (ρa g : CMat n n)ᴴ
            = (ρa g : CMat n n) * A1 *
              ((ρb g : CMat n n)ᵀ * (ρb g : CMat n n).map star) * A1ᴴ * (ρa g : CMat n n)ᴴ := by
              rw [unitary_transpose_mul_map_star (ρb g), mul_one]; simp only [Matrix.mul_assoc]
          _ = _ := by simp only [Matrix.mul_assoc]
      rcases hP_dich g with hfix | hswap
      · have hPr : (ρb g : CMat n n)ᵀ * P = P * (ρb g : CMat n n)ᵀ := by
          have h1 := congrArg ((ρb g : CMat n n)ᵀ * ·) hfix
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, unitary_transpose_mul_map_star (ρb g),
            one_mul] at h1
          exact h1.symm
        obtain ⟨c, hc⟩ := hUP_line (matAct (ρa g) (ρb g) A1) (hUinv g A1 (U.smul_mem s (hB1U 0)))
          (by simp only [matAct, Matrix.mul_assoc, hPr]; rw [← Matrix.mul_assoc A1, hA1P])
        have hc1 : c * star c = 1 := by
          rw [mul_comm]
          have h1 := matIP_matAct (ρa g) (ρb g) A1 A1
          rw [hc, matIP_smul_left, matIP_smul_right, ← mul_assoc] at h1
          exact mul_right_cancel₀ hA1_ip (by simpa using h1)
        have hPLr : PL * (ρa g : CMat n n) = (ρa g : CMat n n) * PL := by
          have h1 : (ρa g : CMat n n) * PL * (ρa g : CMat n n)ᴴ = PL := by
            rw [hA1_conj, hc, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
              smul_smul, hc1, one_smul]
          have := congrArg (· * (ρa g : CMat n n)) h1
          simpa [Matrix.mul_assoc, unitary_conj_mul (ρa g)] using this.symm
        change PL * ((ρa g : CMat n n) * Y * (ρb g : CMat n n)ᵀ) =
          (ρa g : CMat n n) * Y * (ρb g : CMat n n)ᵀ * P
        calc PL * ((ρa g : CMat n n) * Y * (ρb g : CMat n n)ᵀ)
            = (PL * (ρa g : CMat n n)) * Y * (ρb g : CMat n n)ᵀ := by simp only [Matrix.mul_assoc]
          _ = (ρa g : CMat n n) * (PL * Y) * (ρb g : CMat n n)ᵀ := by
              rw [hPLr]; simp only [Matrix.mul_assoc]
          _ = (ρa g : CMat n n) * Y * (ρb g : CMat n n)ᵀ * P := by
              rw [hYeq]; simp only [Matrix.mul_assoc, hPr]
      · have hPr : (ρb g : CMat n n)ᵀ * P = (1 - P) * (ρb g : CMat n n)ᵀ := by
          have h1 := congrArg (· * (ρb g : CMat n n)ᵀ) hswap
          have h2 := congrArg ((ρb g : CMat n n)ᵀ * ·) hswap
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, unitary_transpose_mul_map_star (ρb g),
            one_mul, mul_sub, mul_one] at h2
          have h3 : (ρb g : CMat n n)ᵀ * P = (ρb g : CMat n n)ᵀ - P * (ρb g : CMat n n)ᵀ :=
            eq_sub_of_add_eq' (eq_add_of_sub_eq h2.symm).symm
          rw [h3, sub_mul, one_mul]
        obtain ⟨c, hc⟩ := hUQ_line (matAct (ρa g) (ρb g) A1) (hUinv g A1 (U.smul_mem s (hB1U 0)))
          (by
            simp only [matAct, Matrix.mul_assoc, hPr]
            rw [← Matrix.mul_assoc A1, mul_sub, mul_one, hA1P, sub_self, zero_mul, mul_zero])
        have hc1 : c * star c = 1 := by
          rw [mul_comm]
          have h1 := matIP_matAct (ρa g) (ρb g) A1 A1
          rw [hc, matIP_smul_left, matIP_smul_right, hAQ_ip, ← mul_assoc] at h1
          exact mul_right_cancel₀ hA1_ip (by simpa using h1)
        have hPLr : PL * (ρa g : CMat n n) = (ρa g : CMat n n) * (1 - PL) := by
          have h1 : (ρa g : CMat n n) * PL * (ρa g : CMat n n)ᴴ = 1 - PL := by
            rw [hA1_conj, hc, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
              smul_smul, hc1, one_smul, h1PL]
          have h2 := congrArg (· * (ρa g : CMat n n)) h1
          rw [Matrix.mul_assoc, unitary_conj_mul (ρa g), mul_one] at h2
          have h3 : (ρa g : CMat n n) * PL = (ρa g : CMat n n) - PL * (ρa g : CMat n n) := by
            rw [h2, sub_mul, one_mul]
          have h4 : PL * (ρa g : CMat n n) = (ρa g : CMat n n) - (ρa g : CMat n n) * PL :=
            eq_sub_of_add_eq' (eq_add_of_sub_eq h3.symm).symm
          rw [h4, mul_sub, mul_one]
        change PL * ((ρa g : CMat n n) * Y * (ρb g : CMat n n)ᵀ) =
          (ρa g : CMat n n) * Y * (ρb g : CMat n n)ᵀ * P
        calc PL * ((ρa g : CMat n n) * Y * (ρb g : CMat n n)ᵀ)
            = (PL * (ρa g : CMat n n)) * Y * (ρb g : CMat n n)ᵀ := by simp only [Matrix.mul_assoc]
          _ = (ρa g : CMat n n) * ((1 - PL) * Y) * (ρb g : CMat n n)ᵀ := by
              rw [hPLr]; simp only [Matrix.mul_assoc]
          _ = (ρa g : CMat n n) * (Y * (1 - P)) * (ρb g : CMat n n)ᵀ := by
              congr 2; rw [sub_mul, one_mul, mul_sub, mul_one, hYeq]
          _ = (ρa g : CMat n n) * Y * (ρb g : CMat n n)ᵀ * P := by
              simp only [Matrix.mul_assoc, hPr]
    have hSp_lt : Module.finrank ℂ Sp < n ^ 2 - 2 := by
      rw [hSp_dim, hnm]
      have : 2 * m ^ 2 + 2 < (2 * m) ^ 2 := by nlinarith
      omega
    have hSp_le : Module.finrank ℂ Sp ≤ 2 :=
      hUdim ▸ Submodule.finrank_mono (hlow Sp hSp_inv hSp_lt)
    rw [hSp_dim] at hSp_le
    nlinarith

private noncomputable def rightActionAlgHom {n : ℕ} {U : Submodule ℂ (CMat n n)}
    (A0 : Subalgebra ℂ (CMat n n)) (hA0_U : ∀ Y ∈ A0, ∀ X ∈ U, X * Y ∈ U)
    (bU : Module.Basis (Fin 2) ℂ U) : A0 →ₐ[ℂ] CMat 2 2 where
  toFun Y := Matrix.of fun i j => bU.repr ⟨(bU i).1 * Y.1, hA0_U Y.1 Y.2 (bU i).1 (bU i).2⟩ j
  map_one' := by
    ext i j
    have h1 : (⟨(bU i).1 * (1 : A0).1, hA0_U _ A0.one_mem _ (bU i).2⟩ : U) = bU i :=
      Subtype.ext (mul_one _)
    simp only [Matrix.of_apply, h1, bU.repr_self, Matrix.one_apply, Finsupp.single_apply]
  map_mul' Y1 Y2 := by
    ext i j
    have hi : (bU i).1 * Y1.1 =
        (bU.repr ⟨(bU i).1 * Y1.1, hA0_U Y1.1 Y1.2 (bU i).1 (bU i).2⟩ 0) • (bU 0).1 +
        (bU.repr ⟨(bU i).1 * Y1.1, hA0_U Y1.1 Y1.2 (bU i).1 (bU i).2⟩ 1) • (bU 1).1 := by
      have h := congrArg Subtype.val (bU.sum_repr ⟨(bU i).1 * Y1.1,
        hA0_U Y1.1 Y1.2 (bU i).1 (bU i).2⟩)
      simp only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul] at h
      exact h.symm
    let c0 := bU.repr ⟨(bU i).1 * Y1.1, hA0_U Y1.1 Y1.2 (bU i).1 (bU i).2⟩ 0
    let c1 := bU.repr ⟨(bU i).1 * Y1.1, hA0_U Y1.1 Y1.2 (bU i).1 (bU i).2⟩ 1
    let u0 : U := ⟨(bU 0).1 * Y2.1, hA0_U Y2.1 Y2.2 (bU 0).1 (bU 0).2⟩
    let u1 : U := ⟨(bU 1).1 * Y2.1, hA0_U Y2.1 Y2.2 (bU 1).1 (bU 1).2⟩
    have h1 : (⟨(bU i).1 * (Y1.1 * Y2.1),
        hA0_U (Y1.1 * Y2.1) (A0.mul_mem Y1.2 Y2.2) (bU i).1 (bU i).2⟩ : U) =
        c0 • u0 + c1 • u1 := Subtype.ext (by
      change (bU i).1 * (Y1.1 * Y2.1) = c0 • ((bU 0).1 * Y2.1) + c1 • ((bU 1).1 * Y2.1)
      rw [← Matrix.mul_assoc, hi, add_mul, Matrix.smul_mul, Matrix.smul_mul])
    simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two]
    change bU.repr ⟨(bU i).1 * (Y1.1 * Y2.1), _⟩ j = _
    rw [h1, map_add, map_smul, map_smul]
    simp [c0, c1, u0, u1, smul_eq_mul]
  map_zero' := by
    ext i j
    have hz : (⟨(bU i).1 * (0 : A0).1, hA0_U _ A0.zero_mem _ (bU i).2⟩ : U) = 0 :=
      Subtype.ext (mul_zero _)
    simp only [Matrix.of_apply, Matrix.zero_apply]; rw [hz, map_zero]; rfl
  map_add' Y1 Y2 := by
    ext i j
    have ha' : (⟨(bU i).1 * (Y1 + Y2).1, hA0_U _ (Y1 + Y2).2 _ (bU i).2⟩ : U) =
        ⟨(bU i).1 * Y1.1, hA0_U _ Y1.2 _ (bU i).2⟩ +
        ⟨(bU i).1 * Y2.1, hA0_U _ Y2.2 _ (bU i).2⟩ := Subtype.ext (mul_add _ _ _)
    simp only [Matrix.of_apply, Matrix.add_apply]; rw [ha', map_add]; rfl
  commutes' c := by
    ext i j
    have hc' : (⟨(bU i).1 * (algebraMap ℂ A0 c).1,
        hA0_U _ (A0.algebraMap_mem c) _ (bU i).2⟩ : U) = c • bU i :=
      Subtype.ext (by simp [Algebra.algebraMap_eq_smul_one])
    have hrhs : (algebraMap ℂ (CMat 2 2) c) i j = (c • (1 : CMat 2 2)) i j := by
      rw [Algebra.algebraMap_eq_smul_one]
    rw [hrhs]
    change bU.repr ⟨(bU i).1 * (algebraMap ℂ A0 c).1, _⟩ j = (c • (1 : CMat 2 2)) i j
    rw [hc', map_smul, bU.repr_self]
    simp [Matrix.one_apply, Finsupp.single_apply]

private lemma no_codim_two_irred_case2 {G : Type*} [Group G] {n : ℕ} (hn : 3 ≤ n)
    {ρa ρb : G →* Matrix.unitaryGroup (Fin n) ℂ}
    (ha : IsMatIrred ρa) (hb : IsMatIrred ρb)
    {U : Submodule ℂ (CMat n n)} (hUdim : Module.finrank ℂ U = 2)
    (hUinv : ∀ g : G, ∀ X ∈ U, matAct (ρa g) (ρb g) X ∈ U)
    (hlow : ∀ S : Submodule ℂ (CMat n n),
      (∀ g : G, ∀ Z ∈ S, matAct (ρa g) (ρb g) Z ∈ S) →
      Module.finrank ℂ S < n ^ 2 - 2 → S ≤ U) : False := by
  obtain ⟨B0, hBU, hBo⟩ := exists_mat_onb 2 U hUdim
  have hpar := irred_two_dim_parseval ha hb hUinv hBU hBo hUdim
  let s : ℂ := ((Real.sqrt ((n : ℝ) / 2) : ℝ) : ℂ)
  have hs_ne : s ≠ 0 := Complex.ofReal_ne_zero.mpr
    (ne_of_gt (Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr (by omega)) (by norm_num))))
  let A : CMat n n := s • B0 0
  let B : CMat n n := s • B0 1
  have hRpar : Aᴴ * A + Bᴴ * B = 1 := hpar.1
  have hLpar : A * Aᴴ + B * Bᴴ = 1 := hpar.2
  have hAU : A ∈ U := U.smul_mem s (hBU 0)
  have hBU' : B ∈ U := U.smul_mem s (hBU 1)
  have hAB_li : LinearIndependent ℂ (![A, B] : Fin 2 → CMat n n) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : (g 0 * s) • B0 0 + (g 1 * s) • B0 1 = 0 := by
      simpa [A, B, Fin.sum_univ_two, smul_smul] using hg
    have hli0 := Fintype.linearIndependent_iff.mp (mat_onb_li hBo) ![g 0 * s, g 1 * s]
      (by simpa [Fin.sum_univ_two] using h0)
    intro i
    fin_cases i
    · exact (mul_eq_zero.mp (hli0 0)).resolve_right hs_ne
    · exact (mul_eq_zero.mp (hli0 1)).resolve_right hs_ne
  have hUspan : Submodule.span ℂ ({A, B} : Set (CMat n n)) = U := by
    have hrng : Set.range (![A, B] : Fin 2 → CMat n n) = {A, B} := by
      ext Z
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    rw [← hrng]
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨i, rfl⟩; fin_cases i <;> assumption
    · rw [finrank_span_eq_card hAB_li, Fintype.card_fin, hUdim]
  -- Traceless right subspace `VR = span {A^H A - B^H B, A^H B, B^H A}`
  let R1 : CMat n n := Aᴴ * A - Bᴴ * B
  let R2 : CMat n n := Aᴴ * B
  let R3 : CMat n n := Bᴴ * A
  let VR : Submodule ℂ (CMat n n) := Submodule.span ℂ ({R1, R2, R3} : Set (CMat n n))
  have hVR_inv : ∀ g : G, ∀ Y ∈ VR,
      ((ρb g : CMat n n).map star) * Y * (ρb g : CMat n n)ᵀ ∈ VR := by
    intro g Y hY
    -- Expand `matAct (ρa g) (ρb g)` on `A, B`
    have hAact : ∃ u00 u10 : ℂ, matAct (ρa g) (ρb g) A = u00 • A + u10 • B := by
      have hm : matAct (ρa g) (ρb g) A ∈ Submodule.span ℂ ({A, B} : Set (CMat n n)) := by
        rw [hUspan]; exact hUinv g A hAU
      rcases Submodule.mem_span_pair.mp hm with ⟨a, b, hab⟩
      exact ⟨a, b, hab.symm⟩
    have hBact : ∃ u01 u11 : ℂ, matAct (ρa g) (ρb g) B = u01 • A + u11 • B := by
      have hm : matAct (ρa g) (ρb g) B ∈ Submodule.span ℂ ({A, B} : Set (CMat n n)) := by
        rw [hUspan]; exact hUinv g B hBU'
      rcases Submodule.mem_span_pair.mp hm with ⟨a, b, hab⟩
      exact ⟨a, b, hab.symm⟩
    rcases hAact with ⟨u00, u10, huA⟩
    rcases hBact with ⟨u01, u11, huB⟩
    have hss_pos : star s * s ≠ 0 := mul_ne_zero (star_ne_zero.mpr hs_ne) hs_ne
    have hAA_ip : matIP A A = star s * s := by
      rw [matIP_smul_left, matIP_smul_right, hBo 0 0]; simp
    have hBB_ip : matIP B B = star s * s := by
      rw [matIP_smul_left, matIP_smul_right, hBo 1 1]; simp
    have hAB_ip : matIP A B = 0 := by simp [A, B, matIP_smul_left, matIP_smul_right, hBo]
    have hBA_ip : matIP B A = 0 := by simp [A, B, matIP_smul_left, matIP_smul_right, hBo]
    -- `u` is unitary (`u^H u = 1`)
    have hu00 : star u00 * u00 + star u10 * u10 = 1 := by
      have h1 := matIP_matAct (ρa g) (ρb g) A A
      simp only [huA, matIP_add_left, matIP_add_right, matIP_smul_left, matIP_smul_right,
        hAA_ip, hBB_ip, hAB_ip, hBA_ip] at h1
      apply mul_right_cancel₀ hss_pos
      linear_combination h1
    have hu11 : star u01 * u01 + star u11 * u11 = 1 := by
      have h1 := matIP_matAct (ρa g) (ρb g) B B
      simp only [huB, matIP_add_left, matIP_add_right, matIP_smul_left, matIP_smul_right,
        hAA_ip, hBB_ip, hAB_ip, hBA_ip] at h1
      apply mul_right_cancel₀ hss_pos
      linear_combination h1
    have hu01 : star u00 * u01 + star u10 * u11 = 0 := by
      have h1 := matIP_matAct (ρa g) (ρb g) A B
      simp only [huA, huB, matIP_add_left, matIP_add_right, matIP_smul_left, matIP_smul_right,
        hAA_ip, hBB_ip, hAB_ip, hBA_ip] at h1
      apply mul_right_cancel₀ hss_pos
      linear_combination h1
    let u : CMat 2 2 := ![![u00, u01], ![u10, u11]]
    have huHu : uᴴ * u = 1 := by
      ext i j
      change ∑ k : Fin 2, star (u k i) * u k j = if i = j then 1 else 0
      fin_cases i <;> fin_cases j
      · simpa [u, Fin.sum_univ_two] using hu00
      · simpa [u, Fin.sum_univ_two] using hu01
      · have hst := congrArg star hu01
        simp only [star_add, star_mul, star_star, star_zero] at hst
        simp only [u, Fin.sum_univ_two, Fin.mk_one, Fin.zero_eta, Matrix.cons_val_zero,
          Matrix.cons_val_one, one_ne_zero, ↓reduceIte]
        linear_combination hst
      · simpa [u, Fin.sum_univ_two] using hu11
    have hdiff : star u00 * u00 - star u01 * u01 = star u11 * u11 - star u10 * u10 := by
      linear_combination hu00 - hu11
    have hpair : ∀ X Z : CMat n n,
        ((ρb g : CMat n n).map star) * (Xᴴ * Z) * (ρb g : CMat n n)ᵀ =
          (matAct (ρa g) (ρb g) X)ᴴ * (matAct (ρa g) (ρb g) Z) := fun X Z => by
      simp only [matAct, Matrix.conjTranspose_mul, conjTranspose_transpose_eq_map_star]
      calc (ρb g : CMat n n).map star * (Xᴴ * Z) * (ρb g : CMat n n)ᵀ
          = (ρb g : CMat n n).map star * Xᴴ *
            ((ρa g : CMat n n)ᴴ * (ρa g : CMat n n)) * Z * (ρb g : CMat n n)ᵀ := by
            rw [unitary_conj_mul (ρa g), mul_one]; simp only [Matrix.mul_assoc]
        _ = _ := by simp only [Matrix.mul_assoc]
    have hR1m : R1 ∈ VR := Submodule.subset_span (by simp)
    have hR2m : R2 ∈ VR := Submodule.subset_span (by simp)
    have hR3m : R3 ∈ VR := Submodule.subset_span (by simp)
    refine Submodule.span_induction ?_ (by simp)
      (fun P Q _ _ hP hQ => by rw [mul_add, add_mul]; exact VR.add_mem hP hQ)
      (fun c P _ hP => by rw [Matrix.mul_smul, Matrix.smul_mul]; exact VR.smul_mem c hP) hY
    rintro _ (rfl | rfl | rfl)
    · have heq : (ρb g : CMat n n).map star * R1 * (ρb g : CMat n n)ᵀ =
          (star u00 * u00 - star u01 * u01) • R1 +
          (star u00 * u10 - star u01 * u11) • R2 +
          (star u10 * u00 - star u11 * u01) • R3 := by
        simp only [R1, R2, R3, mul_sub, sub_mul, hpair, huA, huB, Matrix.conjTranspose_add,
          Matrix.conjTranspose_smul, mul_add, add_mul, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, smul_sub]
        ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        linear_combination (Bᴴ * B) i j * hdiff
      rw [heq]
      exact VR.add_mem (VR.add_mem (VR.smul_mem _ hR1m) (VR.smul_mem _ hR2m))
        (VR.smul_mem _ hR3m)
    · have heq : (ρb g : CMat n n).map star * R2 * (ρb g : CMat n n)ᵀ =
          (star u00 * u01) • R1 + (star u00 * u11) • R2 + (star u10 * u01) • R3 := by
        simp only [R1, R2, R3, hpair, huA, huB, Matrix.conjTranspose_add,
          Matrix.conjTranspose_smul, mul_add, add_mul, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, smul_sub]
        ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        linear_combination (Bᴴ * B) i j * hu01
      rw [heq]
      exact VR.add_mem (VR.add_mem (VR.smul_mem _ hR1m) (VR.smul_mem _ hR2m))
        (VR.smul_mem _ hR3m)
    · have heq : (ρb g : CMat n n).map star * R3 * (ρb g : CMat n n)ᵀ =
          (star u01 * u00) • R1 + (star u01 * u10) • R2 + (star u11 * u00) • R3 := by
        have hu10 : star u01 * u00 + star u11 * u10 = 0 := by
          have hst := congrArg star hu01
          simp only [star_add, star_mul, star_star, star_zero] at hst
          linear_combination hst
        simp only [R1, R2, R3, hpair, huA, huB, Matrix.conjTranspose_add,
          Matrix.conjTranspose_smul, mul_add, add_mul, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, smul_sub]
        ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        linear_combination (Bᴴ * B) i j * hu10
      rw [heq]
      exact VR.add_mem (VR.add_mem (VR.smul_mem _ hR1m) (VR.smul_mem _ hR2m))
        (VR.smul_mem _ hR3m)
  -- `VR` is nonzero and traceless
  have hVR_ne : ∃ Y0 ∈ VR, Y0 ≠ 0 ∧ Y0.trace = 0 := by
    have hAA_tr : (Aᴴ * A).trace = star s * s := by
      change matIP A A = _; rw [matIP_smul_left, matIP_smul_right, hBo 0 0]; simp
    have hBB_tr : (Bᴴ * B).trace = star s * s := by
      change matIP B B = _; rw [matIP_smul_left, matIP_smul_right, hBo 1 1]; simp
    have htr1 : R1.trace = 0 := by rw [Matrix.trace_sub, hAA_tr, hBB_tr, sub_self]
    have htr2 : R2.trace = 0 := by
      change matIP A B = 0; rw [matIP_smul_left, matIP_smul_right, hBo 0 1]; simp
    by_cases h1 : R1 ≠ 0
    · exact ⟨R1, Submodule.subset_span (by simp), h1, htr1⟩
    · have hR1z : Aᴴ * A = Bᴴ * B := sub_eq_zero.mp (not_not.mp h1)
      have hAAhalf : Aᴴ * ((2 : ℂ) • A) = 1 := by
        rw [Matrix.mul_smul, two_smul, ← hRpar, hR1z]
      have hinv : ((2 : ℂ) • A) * Aᴴ = 1 := mul_eq_one_comm.mp hAAhalf
      have hR2ne : R2 ≠ 0 := by
        intro h2
        have h2' : Aᴴ * B = 0 := h2
        have hB0 : B = 0 := by
          calc B = (((2 : ℂ) • A) * Aᴴ) * B := by rw [hinv, Matrix.one_mul]
            _ = ((2 : ℂ) • A) * (Aᴴ * B) := by rw [Matrix.mul_assoc]
            _ = 0 := by rw [h2', Matrix.mul_zero]
        have htr0 : (Bᴴ * B).trace = 0 := by rw [hB0, Matrix.mul_zero, Matrix.trace_zero]
        exact mul_ne_zero (star_ne_zero.mpr hs_ne) hs_ne (hBB_tr.symm.trans htr0)
      exact ⟨R2, Submodule.subset_span (by simp), hR2ne, htr2⟩
  -- Build `S = span {X * Y : X ∈ {A, B}, Y ∈ {R1, R2, R3}}` of finrank ≤ 6 < 7 ≤ n^2 - 2
  let gen6 : Fin 6 → CMat n n := ![A * R1, A * R2, A * R3, B * R1, B * R2, B * R3]
  let S6 : Submodule ℂ (CMat n n) := Submodule.span ℂ (Set.range gen6)
  have hmul_mem : ∀ X ∈ U, ∀ Y ∈ VR, X * Y ∈ S6 := by
    intro X hX Y hY
    rw [← hUspan] at hX
    rcases Submodule.mem_span_pair.mp hX with ⟨a, b, rfl⟩
    refine Submodule.span_induction ?_ (by simp)
      (fun P Q _ _ hP hQ => by rw [mul_add]; exact S6.add_mem hP hQ)
      (fun c P _ hP => by rw [Matrix.mul_smul]; exact S6.smul_mem c hP) hY
    have hg : ∀ i : Fin 6, gen6 i ∈ S6 := fun i =>
      Submodule.subset_span (Set.mem_range_self i)
    rintro _ (rfl | rfl | rfl)
    · rw [Matrix.add_mul, Matrix.smul_mul a A, Matrix.smul_mul b B]
      exact S6.add_mem (S6.smul_mem a (hg 0)) (S6.smul_mem b (hg 3))
    · rw [Matrix.add_mul, Matrix.smul_mul a A, Matrix.smul_mul b B]
      exact S6.add_mem (S6.smul_mem a (hg 1)) (S6.smul_mem b (hg 4))
    · rw [Matrix.add_mul, Matrix.smul_mul a A, Matrix.smul_mul b B]
      exact S6.add_mem (S6.smul_mem a (hg 2)) (S6.smul_mem b (hg 5))
  have hS6_inv : ∀ g : G, ∀ Z ∈ S6, matAct (ρa g) (ρb g) Z ∈ S6 := by
    intro g Z hZ
    refine Submodule.span_induction ?_ (by simp [matAct])
      (fun P Q _ _ hP hQ => by
        have : matAct (ρa g) (ρb g) (P + Q) =
            matAct (ρa g) (ρb g) P + matAct (ρa g) (ρb g) Q := by simp [matAct, mul_add, add_mul]
        rw [this]; exact S6.add_mem hP hQ)
      (fun c P _ hP => by
        have : matAct (ρa g) (ρb g) (c • P) = c • matAct (ρa g) (ρb g) P := by
          simp [matAct]
        rw [this]; exact S6.smul_mem c hP) hZ
    have hfac : ∀ X ∈ U, ∀ Y ∈ VR, matAct (ρa g) (ρb g) (X * Y) ∈ S6 := by
      intro X hX Y hY
      have heq : matAct (ρa g) (ρb g) (X * Y) =
          matAct (ρa g) (ρb g) X * ((ρb g : CMat n n).map star * Y * (ρb g : CMat n n)ᵀ) := by
        simp only [matAct]
        calc (ρa g : CMat n n) * (X * Y) * (ρb g : CMat n n)ᵀ
            = (ρa g : CMat n n) * X *
              ((ρb g : CMat n n)ᵀ * (ρb g : CMat n n).map star) * Y * (ρb g : CMat n n)ᵀ := by
              rw [unitary_transpose_mul_map_star (ρb g), mul_one]; simp only [Matrix.mul_assoc]
          _ = _ := by simp only [Matrix.mul_assoc]
      rw [heq]
      exact hmul_mem _ (hUinv g X hX) _ (hVR_inv g Y hY)
    have hR1m : R1 ∈ VR := Submodule.subset_span (by simp)
    have hR2m : R2 ∈ VR := Submodule.subset_span (by simp)
    have hR3m : R3 ∈ VR := Submodule.subset_span (by simp)
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hfac A hAU R1 hR1m
    · exact hfac A hAU R2 hR2m
    · exact hfac A hAU R3 hR3m
    · exact hfac B hBU' R1 hR1m
    · exact hfac B hBU' R2 hR2m
    · exact hfac B hBU' R3 hR3m
  have hS6_lt : Module.finrank ℂ S6 < n ^ 2 - 2 := by
    have hle : Module.finrank ℂ S6 ≤ 6 := by
      have hlc : LinearMap.range (Fintype.linearCombination ℂ gen6) = S6 :=
        Fintype.range_linearCombination ℂ gen6
      rw [← hlc]
      simpa [Module.finrank_fin_fun] using
        LinearMap.finrank_range_le (Fintype.linearCombination ℂ gen6)
    have : 9 ≤ n ^ 2 := by nlinarith
    omega
  have hS6_le : S6 ≤ U := hlow S6 hS6_inv hS6_lt
  -- Unital star-subalgebra `A0` preserving `U` on the right and invariant under `conj(ρb)`
  let Astab : Subalgebra ℂ (CMat n n) :=
    { carrier := {Y | (∀ X ∈ U, X * Y ∈ U) ∧ (∀ X ∈ U, X * Yᴴ ∈ U)}
      one_mem' := by simp
      mul_mem' := fun {Y1 Y2} h1 h2 =>
        ⟨fun X hX => by rw [← Matrix.mul_assoc]; exact h2.1 _ (h1.1 X hX),
         fun X hX => by
           rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc]; exact h1.2 _ (h2.2 X hX)⟩
      zero_mem' := by simp
      add_mem' := fun {Y1 Y2} h1 h2 =>
        ⟨fun X hX => by rw [mul_add]; exact U.add_mem (h1.1 X hX) (h2.1 X hX),
         fun X hX => by
           rw [Matrix.conjTranspose_add, mul_add]; exact U.add_mem (h1.2 X hX) (h2.2 X hX)⟩
      algebraMap_mem' := fun c => by
        refine ⟨fun X hX => ?_, fun X hX => ?_⟩
        · rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one]
          exact U.smul_mem c hX
        · rw [Algebra.algebraMap_eq_smul_one, Matrix.conjTranspose_smul,
            Matrix.conjTranspose_one, Matrix.mul_smul, Matrix.mul_one]
          exact U.smul_mem (star c) hX }
  have hAstab_star : ∀ Y ∈ Astab, Yᴴ ∈ Astab := fun Y hY =>
    ⟨hY.2, by simpa using hY.1⟩
  have hVR_star : ∀ Y ∈ VR, Yᴴ ∈ VR := fun Y hY => by
    refine Submodule.span_induction ?_ (by simp)
      (fun P Q _ _ hP hQ => by rw [Matrix.conjTranspose_add]; exact VR.add_mem hP hQ)
      (fun c P _ hP => by rw [Matrix.conjTranspose_smul]; exact VR.smul_mem (star c) hP) hY
    rintro _ (rfl | rfl | rfl)
    · have : R1ᴴ = R1 := by simp [R1, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]
      rw [this]; exact Submodule.subset_span (by simp)
    · have : R2ᴴ = R3 := by simp [R2, R3, Matrix.conjTranspose_mul]
      rw [this]; exact Submodule.subset_span (by simp)
    · have : R3ᴴ = R2 := by simp [R2, R3, Matrix.conjTranspose_mul]
      rw [this]; exact Submodule.subset_span (by simp)
  have hVR_le : (VR : Set (CMat n n)) ⊆ Astab := fun Y hY =>
    ⟨fun X hX => hS6_le (hmul_mem X hX Y hY),
     fun X hX => hS6_le (hmul_mem X hX Yᴴ (hVR_star Y hY))⟩
  let A0 : Subalgebra ℂ (CMat n n) := Algebra.adjoin ℂ (VR : Set (CMat n n))
  have hA0_le : A0 ≤ Astab := Algebra.adjoin_le hVR_le
  have hA0_U : ∀ Y ∈ A0, ∀ X ∈ U, X * Y ∈ U := fun Y hY => (hA0_le hY).1
  have hA0_star : ∀ Y ∈ A0, Yᴴ ∈ A0 := by
    intro Y hY
    refine Algebra.adjoin_induction
      (fun Z hZ => Algebra.subset_adjoin (hVR_star Z hZ))
      (fun c => by
        simpa [Algebra.algebraMap_eq_smul_one] using A0.algebraMap_mem (star c))
      (fun P Q _ _ hP hQ => by rw [Matrix.conjTranspose_add]; exact A0.add_mem hP hQ)
      (fun P Q _ _ hP hQ => by rw [Matrix.conjTranspose_mul]; exact A0.mul_mem hQ hP) hY
  have hA0_inv : ∀ g : G, ∀ Y ∈ A0,
      (ρb g : CMat n n).map star * Y * (ρb g : CMat n n)ᵀ ∈ A0 := by
    intro g Y hY
    refine Algebra.adjoin_induction
      (fun Z hZ => Algebra.subset_adjoin (hVR_inv g Z hZ))
      (fun c => by
        have heq : (ρb g : CMat n n).map star * (algebraMap ℂ (CMat n n) c) *
            (ρb g : CMat n n)ᵀ = algebraMap ℂ (CMat n n) c := by
          rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
            unitary_map_star_mul_transpose (ρb g)]
        rw [heq]; exact A0.algebraMap_mem c)
      (fun P Q _ _ hP hQ => by rw [mul_add, add_mul]; exact A0.add_mem hP hQ)
      (fun P Q _ _ hP hQ => by
        have : (ρb g : CMat n n).map star * (P * Q) * (ρb g : CMat n n)ᵀ =
            ((ρb g : CMat n n).map star * P * (ρb g : CMat n n)ᵀ) *
            ((ρb g : CMat n n).map star * Q * (ρb g : CMat n n)ᵀ) := by
          calc (ρb g : CMat n n).map star * (P * Q) * (ρb g : CMat n n)ᵀ
              = (ρb g : CMat n n).map star * P *
                ((ρb g : CMat n n)ᵀ * (ρb g : CMat n n).map star) * Q * (ρb g : CMat n n)ᵀ := by
                rw [unitary_transpose_mul_map_star (ρb g), mul_one]; simp only [Matrix.mul_assoc]
            _ = _ := by simp only [Matrix.mul_assoc]
        rw [this]; exact A0.mul_mem hP hQ) hY
  -- Faithful representation `φ : A0 →ₐ[ℂ] CMat 2 2` via `A * Y = φ(Y)_{00} A + φ(Y)_{01} B`
  let bU : Module.Basis (Fin 2) ℂ U :=
    Module.Basis.mk (v := ![⟨A, hAU⟩, ⟨B, hBU'⟩])
      (by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have := congrArg Subtype.val hg
        exact Fintype.linearIndependent_iff.mp hAB_li g
          (by simpa [Fin.sum_univ_two] using this))
      (by
        rintro ⟨X, hX⟩ _
        rw [← hUspan] at hX
        rcases Submodule.mem_span_pair.mp hX with ⟨a, b, rfl⟩
        refine (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨![a, b], ?_⟩
        apply Subtype.ext; simp [Fin.sum_univ_two])
  let φ : A0 →ₐ[ℂ] CMat 2 2 := rightActionAlgHom A0 hA0_U bU
  have hφ_apply : ∀ Y : A0,
      A * Y.1 = φ Y 0 0 • A + φ Y 0 1 • B ∧ B * Y.1 = φ Y 1 0 • A + φ Y 1 1 • B := by
    intro Y
    have h0 := congrArg Subtype.val (bU.sum_repr ⟨(bU 0).1 * Y.1, hA0_U Y.1 Y.2 _ (bU 0).2⟩)
    have h1 := congrArg Subtype.val (bU.sum_repr ⟨(bU 1).1 * Y.1, hA0_U Y.1 Y.2 _ (bU 1).2⟩)
    have hbU0 : (bU 0).1 = A := by simp [bU]
    have hbU1 : (bU 1).1 = B := by simp [bU]
    simp only [Fin.sum_univ_two, Submodule.coe_add, SetLike.val_smul] at h0 h1
    constructor
    · calc A * Y.1 = (bU 0).1 * Y.1 := by rw [hbU0]
        _ = φ Y 0 0 • (bU 0).1 + φ Y 0 1 • (bU 1).1 := h0.symm
        _ = φ Y 0 0 • A + φ Y 0 1 • B := by rw [hbU0, hbU1]
    · calc B * Y.1 = (bU 1).1 * Y.1 := by rw [hbU1]
        _ = φ Y 1 0 • (bU 0).1 + φ Y 1 1 • (bU 1).1 := h1.symm
        _ = φ Y 1 0 • A + φ Y 1 1 • B := by rw [hbU0, hbU1]
  have hφ_inj : Function.Injective φ := by
    intro Y1 Y2 h
    have hsub : φ (Y1 - Y2) = 0 := by rw [map_sub, h, sub_self]
    obtain ⟨hA0, hB0⟩ := hφ_apply (Y1 - Y2)
    rw [hsub] at hA0 hB0
    simp only [Matrix.zero_apply, zero_smul, add_zero] at hA0 hB0
    apply Subtype.ext
    apply sub_eq_zero.mp
    calc Y1.1 - Y2.1 = (Aᴴ * A + Bᴴ * B) * (Y1.1 - Y2.1) := by rw [hRpar, one_mul]
      _ = Aᴴ * (A * (Y1.1 - Y2.1)) + Bᴴ * (B * (Y1.1 - Y2.1)) := by
          rw [add_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = 0 := by
          have hA0' : A * (Y1.1 - Y2.1) = 0 := hA0
          have hB0' : B * (Y1.1 - Y2.1) = 0 := hB0
          simp [hA0', hB0']
  have hdA0_le : Module.finrank ℂ A0 ≤ 4 := by
    simpa [Module.finrank_matrix] using
      LinearMap.finrank_le_finrank_of_injective (f := φ.toLinearMap) hφ_inj
  have hdA0_ge : 2 ≤ Module.finrank ℂ A0 := by
    rcases hVR_ne with ⟨Y0, hY0VR, hY0ne, hY0tr⟩
    have hli : LinearIndependent ℂ (![⟨1, A0.one_mem⟩, ⟨Y0, Algebra.subset_adjoin hY0VR⟩] :
        Fin 2 → A0) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hm : g 0 • (1 : CMat n n) + g 1 • Y0 = 0 := by
        simpa [Fin.sum_univ_two] using congrArg Subtype.val hg
      have hg0 : g 0 = 0 := by
        have ht := congrArg Matrix.trace hm
        simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
          hY0tr, smul_eq_mul, mul_zero, add_zero, Matrix.trace_zero] at ht
        exact (mul_eq_zero.mp ht).resolve_right (Nat.cast_ne_zero.mpr (by omega))
      rw [hg0, zero_smul, zero_add] at hm
      have hg1 : g 1 = 0 := (smul_eq_zero.mp hm).resolve_right hY0ne
      intro i; fin_cases i <;> assumption
    simpa using hli.fintype_card_le_finrank
  -- Case split on `finrank ℂ A0 ∈ {2, 3, 4}`
  have hcases : Module.finrank ℂ A0 = 4 ∨ Module.finrank ℂ A0 = 3 ∨
      Module.finrank ℂ A0 = 2 := by omega
  rcases hcases with hd4 | hd3 | hd2
  · -- `finrank A0 = 4`: `φ` is an algebra isomorphism `A0 ≅ M_2(ℂ)`
    have hφ_surj : Function.Surjective φ :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := φ.toLinearMap) (by simp [hd4, Module.finrank_matrix])).mp hφ_inj
    obtain ⟨e00, he00⟩ := hφ_surj (Matrix.of ![![1, 0], ![0, 0]])
    obtain ⟨e01, he01⟩ := hφ_surj (Matrix.of ![![0, 1], ![0, 0]])
    obtain ⟨e10, he10⟩ := hφ_surj (Matrix.of ![![0, 0], ![1, 0]])
    obtain ⟨e11, he11⟩ := hφ_surj (Matrix.of ![![0, 0], ![0, 1]])
    have hmul_eq : ∀ x y : A0, ∀ M : CMat 2 2, φ x * φ y = M → φ (x * y) = M :=
      fun x y M h => by rw [map_mul, h]
    have h_sum : e00.1 + e11.1 = 1 := by
      have h : φ (e00 + e11) = φ 1 := by
        rw [map_add φ, map_one φ, he00, he11]; ext i j; fin_cases i <;> fin_cases j <;> simp
      exact congrArg Subtype.val (hφ_inj h)
    have h_01_10 : e01.1 * e10.1 = e00.1 := by
      have h : φ (e01 * e10) = φ e00 := by
        rw [map_mul φ, he01, he10, he00]
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      exact congrArg Subtype.val (hφ_inj h)
    have h_10_01 : e10.1 * e01.1 = e11.1 := by
      have h : φ (e10 * e01) = φ e11 := by
        rw [map_mul φ, he10, he01, he11]
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      exact congrArg Subtype.val (hφ_inj h)
    have h_11_10 : e11.1 * e10.1 = e10.1 := by
      have h : φ (e11 * e10) = φ e10 := by
        rw [map_mul φ, he11, he10]
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      exact congrArg Subtype.val (hφ_inj h)
    have h_00_01 : e00.1 * e01.1 = e01.1 := by
      have h : φ (e00 * e01) = φ e01 := by
        rw [map_mul φ, he00, he01]
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      exact congrArg Subtype.val (hφ_inj h)
    have hAe00 : A * e00.1 = A := by
      have := (hφ_apply e00).1; rw [he00] at this; simpa using this
    have hAe01 : A * e01.1 = B := by
      have := (hφ_apply e01).1; rw [he01] at this; simpa using this
    have hrk : ∀ P Q : CMat n n,
        Module.finrank ℂ (LinearMap.range (Matrix.toLin' (P * Q))) ≤
          min (Module.finrank ℂ (LinearMap.range (Matrix.toLin' P)))
              (Module.finrank ℂ (LinearMap.range (Matrix.toLin' Q))) := fun P Q => by
      rw [Matrix.toLin'_mul]
      refine le_min (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)) ?_
      rw [LinearMap.range_comp]
      exact Submodule.finrank_map_le _ _
    let r0 := Module.finrank ℂ (LinearMap.range (Matrix.toLin' e00.1))
    let r1 := Module.finrank ℂ (LinearMap.range (Matrix.toLin' e11.1))
    have hr01 : r0 = r1 := le_antisymm
      (calc r0 ≤ Module.finrank ℂ (LinearMap.range (Matrix.toLin' e10.1)) := by
              have := hrk e01.1 e10.1; rw [h_01_10] at this; exact (le_min_iff.mp this).2
        _ ≤ r1 := by
              have := hrk e11.1 e10.1; rw [h_11_10] at this; exact (le_min_iff.mp this).1)
      (calc r1 ≤ Module.finrank ℂ (LinearMap.range (Matrix.toLin' e01.1)) := by
              have := hrk e10.1 e01.1; rw [h_10_01] at this; exact (le_min_iff.mp this).2
        _ ≤ r0 := by
              have := hrk e00.1 e01.1; rw [h_00_01] at this; exact (le_min_iff.mp this).1)
    have hsum_le : n ≤ r0 + r1 := by
      have htop : (⊤ : Submodule ℂ (CVec n)) ≤
          LinearMap.range (Matrix.toLin' e00.1) ⊔ LinearMap.range (Matrix.toLin' e11.1) := by
        intro v _
        have hv : e00.1 *ᵥ v + e11.1 *ᵥ v = v := by
          rw [← Matrix.add_mulVec, h_sum, Matrix.one_mulVec]
        rw [← hv]
        exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
      have h1 : n ≤ Module.finrank ℂ
          ↥(LinearMap.range (Matrix.toLin' e00.1) ⊔ LinearMap.range (Matrix.toLin' e11.1)) := by
        simpa [Module.finrank_pi] using Submodule.finrank_mono htop
      have h2 := Submodule.finrank_sup_add_finrank_inf_eq
        (LinearMap.range (Matrix.toLin' e00.1)) (LinearMap.range (Matrix.toLin' e11.1))
      omega
    have h_00_11 : e00.1 * e11.1 = 0 := by
      have h : φ (e00 * e11) = φ 0 := by
        rw [map_mul φ, map_zero φ, he00, he11]
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      exact congrArg Subtype.val (hφ_inj h)
    have hr0_add_r1 : r0 + r1 ≤ n := by
      have hle : LinearMap.range (Matrix.toLin' e11.1) ≤ LinearMap.ker (Matrix.toLin' e00.1) := by
        rintro _ ⟨v, rfl⟩
        simp [LinearMap.mem_ker, Matrix.mulVec_mulVec, h_00_11]
      have h1 := Submodule.finrank_mono hle
      have h2 := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' e00.1)
      rw [Module.finrank_pi, Fintype.card_fin] at h2
      omega
    have hAsurj : LinearMap.range (Matrix.toLin' A) = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro v
      have hv : v = A *ᵥ (Aᴴ *ᵥ v + e01.1 *ᵥ (Bᴴ *ᵥ v)) := by
        rw [Matrix.mulVec_add, Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec (Bᴴ *ᵥ v) A e01.1, hAe01,
          Matrix.mulVec_mulVec, ← Matrix.add_mulVec, hLpar, Matrix.one_mulVec]
      exact ⟨_, hv.symm⟩
    have hn_le_r0 : n ≤ r0 := by
      have h := (le_min_iff.mp (hrk A e00.1)).2
      rw [hAe00, hAsurj, finrank_top, Module.finrank_pi, Fintype.card_fin] at h
      exact h
    omega
  · -- `finrank A0 = 3`: find a nonzero `Y ∈ A0` with `Y^2 = 0`, contradicting `finrank ≤ 3`
    let trφ : A0 →ₗ[ℂ] ℂ :=
      { toFun := fun Y => φ Y 0 0 + φ Y 1 1
        map_add' := fun x y => by rw [map_add]; dsimp; ring
        map_smul' := fun c x => by rw [map_smul]; dsimp; ring }
    have hker_dim : 2 ≤ Module.finrank ℂ (LinearMap.ker trφ) := by
      have h1 := LinearMap.finrank_range_add_finrank_ker trφ
      have h2 : Module.finrank ℂ (LinearMap.range trφ) ≤ 1 := by
        simpa using Submodule.finrank_le (LinearMap.range trφ)
      omega
    obtain ⟨bK, hbK, hbKo⟩ := exists_mat_onb (Module.finrank ℂ (LinearMap.ker trφ))
      ((LinearMap.ker trφ).map A0.val.toLinearMap) (by
        exact A0.toSubmodule.finrank_map_subtype_eq (LinearMap.ker trφ))
    let i0 : Fin (Module.finrank ℂ (LinearMap.ker trφ)) := ⟨0, by omega⟩
    let i1 : Fin (Module.finrank ℂ (LinearMap.ker trφ)) := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by intro h; exact absurd (congrArg Fin.val h) (by norm_num)
    rcases hbK i0 with ⟨Y1, hY1k, hY1eq⟩
    rcases hbK i1 with ⟨Y2, hY2k, hY2eq⟩
    have hY12_li : ∀ z : ℂ, z • Y1 + Y2 ≠ 0 := by
      intro z hz
      have hv : matIP (bK i1) (z • Y1.1 + Y2.1) = 0 := by
        rw [show z • Y1.1 + Y2.1 = (z • Y1 + Y2).1 from rfl, hz]; exact matIP_zero_right _
      have h1eq : Y1.1 = bK i0 := hY1eq
      have h2eq : Y2.1 = bK i1 := hY2eq
      rw [matIP_add_right, matIP_smul_right, h1eq, h2eq, hbKo, hbKo,
        if_neg hi01.symm, if_pos rfl, mul_zero, zero_add] at hv
      exact one_ne_zero hv
    let M1 := φ Y1
    let M2 := φ Y2
    let qa : ℂ := M1 0 0 * M1 1 1 - M1 0 1 * M1 1 0
    let qb : ℂ := M1 0 0 * M2 1 1 + M2 0 0 * M1 1 1 - M1 0 1 * M2 1 0 - M2 0 1 * M1 1 0
    let qc : ℂ := M2 0 0 * M2 1 1 - M2 0 1 * M2 1 0
    have hex_nil : ∃ Y : A0, Y ≠ 0 ∧ Y * Y = 0 := by
      by_cases hqa : qa = 0
      · refine ⟨Y1, fun h => ?_, hφ_inj ?_⟩
        · have : matIP (bK i0) (bK i0) = 1 := by simp [hbKo]
          rw [← hY1eq, h] at this; simp [matIP_zero_left] at this
        · rw [map_mul, map_zero]
          exact end2_cayley_hamilton hY1k hqa
      · obtain ⟨z, hz⟩ := exists_quadratic_root qa qb qc hqa
        let Y : A0 := z • Y1 + Y2
        have htrY : φ Y 0 0 + φ Y 1 1 = 0 := LinearMap.mem_ker.mp
          ((LinearMap.ker trφ).add_mem ((LinearMap.ker trφ).smul_mem z hY1k) hY2k)
        have hdetY : φ Y 0 0 * φ Y 1 1 - φ Y 0 1 * φ Y 1 0 = 0 := by
          have hφY : φ Y = z • M1 + M2 := by
            change φ.toLinearMap (z • Y1 + Y2) = _; simp [M1, M2]
          rw [hφY]
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          linear_combination hz
        exact ⟨Y, hY12_li z, hφ_inj (by
          rw [map_mul, map_zero]; exact end2_cayley_hamilton htrY hdetY)⟩
    rcases hex_nil with ⟨Y, hYne, hYsq⟩
    have hli4 := nilpotent_star_four_li (by omega)
      (fun h => hYne (Subtype.ext h)) (congrArg Subtype.val hYsq)
    let f4 : Fin 4 → A0 :=
      ![⟨1, A0.one_mem⟩, Y, ⟨Y.1ᴴ, hA0_star Y.1 Y.2⟩,
        ⟨Y.1ᴴ * Y.1 - Y.1 * Y.1ᴴ,
          A0.sub_mem (A0.mul_mem (hA0_star Y.1 Y.2) Y.2) (A0.mul_mem Y.2 (hA0_star Y.1 Y.2))⟩]
    have hli4' : LinearIndependent ℂ f4 := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      exact Fintype.linearIndependent_iff.mp hli4 g
        (by simpa [f4, Fin.sum_univ_four] using congrArg Subtype.val hg)
    have h4le : 4 ≤ Module.finrank ℂ A0 := by simpa using hli4'.fintype_card_le_finrank
    omega
  · exact no_codim_two_dim2 hn ha hb hUdim hUinv hlow A0 hA0_U hA0_star hA0_inv
      (let ⟨Y0, hY, hne, htr⟩ := hVR_ne; ⟨Y0, Algebra.subset_adjoin hY, hne, htr⟩)
      bU φ hφ_inj (fun _ _ _ => rfl) hd2

/-- Core matrix obstruction: no group `G` has irreducible unitary actions `ρa, ρb` on `C^n`
(`n >= 3`) whose tensor-matrix representation `M_n(C)` contains an irreducible `(n^2 - 2)`-dim
invariant subspace `W`. -/
private theorem no_codim_two_irred_subspace {G : Type*} [Group G] {n : ℕ} (hn : 3 ≤ n)
    {ρa ρb : G →* Matrix.unitaryGroup (Fin n) ℂ} (ha : IsMatIrred ρa) (hb : IsMatIrred ρb)
    (W : Submodule ℂ (CMat n n)) (hWdim : Module.finrank ℂ W = n ^ 2 - 2)
    (hWinv : ∀ g : G, ∀ Y ∈ W, matAct (ρa g) (ρb g) Y ∈ W)
    (hWirr : ∀ W' : Submodule ℂ (CMat n n), W' ≤ W →
      (∀ g : G, ∀ Y ∈ W', matAct (ρa g) (ρb g) Y ∈ W') → W' = ⊥ ∨ W' = W) :
    False := by
  let U : Submodule ℂ (CMat n n) := matOrth W
  have hWU : IsCompl W U := isCompl_matOrth W
  have hUdim : Module.finrank ℂ U = 2 := by
    have h := finrank_add_finrank_matOrth W
    change Module.finrank ℂ W + Module.finrank ℂ U = n * n at h
    have hn2 : 2 ≤ n * n := by nlinarith
    rw [hWdim, sq] at h; omega
  have hUinv : ∀ g : G, ∀ X ∈ U, matAct (ρa g) (ρb g) X ∈ U := by
    intro g X hX Y hY
    have h1 := matIP_matAct (ρa g) (ρb g) (matAct (ρa g⁻¹) (ρb g⁻¹) Y) X
    have hcan : matAct (ρa g) (ρb g) (matAct (ρa g⁻¹) (ρb g⁻¹) Y) = Y := by
      simp only [matAct, map_inv]
      have ha1 : (ρa g : CMat n n) * ((ρa g)⁻¹ : Matrix.unitaryGroup (Fin n) ℂ) = 1 := by
        exact congrArg Subtype.val (mul_inv_cancel (ρa g))
      have hb1 : (((ρb g)⁻¹ : Matrix.unitaryGroup (Fin n) ℂ) : CMat n n)ᵀ *
          (ρb g : CMat n n)ᵀ = 1 := by
        rw [← Matrix.transpose_mul]
        have : (ρb g : CMat n n) * ((ρb g)⁻¹ : Matrix.unitaryGroup (Fin n) ℂ) = 1 := by
          exact congrArg Subtype.val (mul_inv_cancel (ρb g))
        rw [this, Matrix.transpose_one]
      calc (ρa g : CMat n n) *
            ((((ρa g)⁻¹ : Matrix.unitaryGroup (Fin n) ℂ) : CMat n n) * Y *
              (((ρb g)⁻¹ : Matrix.unitaryGroup (Fin n) ℂ) : CMat n n)ᵀ) *
            (ρb g : CMat n n)ᵀ
          = ((ρa g : CMat n n) * ((ρa g)⁻¹ : Matrix.unitaryGroup (Fin n) ℂ)) * Y *
            ((((ρb g)⁻¹ : Matrix.unitaryGroup (Fin n) ℂ) : CMat n n)ᵀ * (ρb g : CMat n n)ᵀ) := by
            simp only [Matrix.mul_assoc]
        _ = Y := by rw [ha1, hb1, one_mul, mul_one]
    have h2 : matIP Y (matAct (ρa g) (ρb g) X) = matIP (matAct (ρa g⁻¹) (ρb g⁻¹) Y) X := by
      rw [← h1, hcan]
    rw [h2]
    exact hX _ (hWinv g⁻¹ Y hY)
  -- Key low-dimension lemma: any invariant subspace `S` with `finrank S < n^2 - 2` lies in `U`
  have hlow : ∀ S : Submodule ℂ (CMat n n),
      (∀ g : G, ∀ Z ∈ S, matAct (ρa g) (ρb g) Z ∈ S) →
      Module.finrank ℂ S < n ^ 2 - 2 → S ≤ U := by
    intro S hSinv hSlt
    let pW : CMat n n →ₗ[ℂ] CMat n n := W.subtype.comp (W.projectionOnto U hWU)
    have hpW_eq : ∀ g : G, ∀ Z : CMat n n,
        pW (matAct (ρa g) (ρb g) Z) = matAct (ρa g) (ρb g) (pW Z) := by
      intro g Z
      rcases Submodule.mem_sup.mp (show Z ∈ W ⊔ U by rw [hWU.sup_eq_top]; trivial) with
        ⟨Y, hY, X, hX, rfl⟩
      have hact_add : matAct (ρa g) (ρb g) (Y + X) =
          matAct (ρa g) (ρb g) Y + matAct (ρa g) (ρb g) X := by
        simp [matAct, mul_add, add_mul]
      rw [hact_add]
      simp [pW, map_add, Submodule.projectionOnto_apply_of_mem_left hWU hY,
        Submodule.projectionOnto_apply_of_mem_right hWU hX,
        Submodule.projectionOnto_apply_of_mem_left hWU (hWinv g Y hY),
        Submodule.projectionOnto_apply_of_mem_right hWU (hUinv g X hX)]
    let W' : Submodule ℂ (CMat n n) := S.map pW
    have hW'le : W' ≤ W := by
      rintro _ ⟨Z, _, rfl⟩
      exact (W.projectionOnto U hWU Z).2
    have hW'inv : ∀ g : G, ∀ Y ∈ W', matAct (ρa g) (ρb g) Y ∈ W' := by
      rintro g _ ⟨Z, hZ, rfl⟩
      exact ⟨matAct (ρa g) (ρb g) Z, hSinv g Z hZ, hpW_eq g Z⟩
    have hW'lt : Module.finrank ℂ W' < Module.finrank ℂ W :=
      lt_of_le_of_lt (Submodule.finrank_map_le pW S) (by rwa [hWdim])
    have hW'bot : W' = ⊥ :=
      (hWirr W' hW'le hW'inv).resolve_right (fun h => ne_of_lt hW'lt (by rw [h]))
    intro Z hZ
    rcases Submodule.mem_sup.mp (show Z ∈ W ⊔ U by rw [hWU.sup_eq_top]; trivial) with
      ⟨Y, hY, X, hX, rfl⟩
    have hYpW : Y = pW (Y + X) := by
      simp [pW, map_add, Submodule.projectionOnto_apply_of_mem_left hWU hY,
        Submodule.projectionOnto_apply_of_mem_right hWU hX]
    have hY0 : Y = 0 := (Submodule.eq_bot_iff W').mp hW'bot Y (hYpW ▸ ⟨Y + X, hZ, rfl⟩)
    simpa [hY0] using hX
  -- Split into Case 1 (`U` has a 1D invariant subspace) and Case 2 (`U` is irreducible)
  by_cases hred : ∃ L : Submodule ℂ (CMat n n), L ≤ U ∧ Module.finrank ℂ L = 1 ∧
      ∀ g : G, ∀ X ∈ L, matAct (ρa g) (ρb g) X ∈ L
  · -- CASE 1: `U` is reducible, `U = C A_0 ⊕ C B_0`
    rcases hred with ⟨L1, hL1U, hL1dim, hL1inv⟩
    let L2 : Submodule ℂ (CMat n n) := U ⊓ matOrth L1
    obtain ⟨b1, hb1L, hb1o⟩ := exists_mat_onb 1 L1 hL1dim
    let A0 := b1 0
    have hA0L : A0 ∈ L1 := hb1L 0
    have hA0U : A0 ∈ U := hL1U hA0L
    have hA0A0 : matIP A0 A0 = 1 := by simpa using hb1o 0 0
    have hL2ne : ∃ B0 ∈ L2, B0 ≠ 0 := by
      have h1 := finrank_add_finrank_matOrth L1
      have h2 := Submodule.finrank_sup_add_finrank_inf_eq U (matOrth L1)
      have h3 : Module.finrank ℂ ↥(U ⊔ matOrth L1) ≤ n * n := by
        simpa [Module.finrank_matrix] using Submodule.finrank_le (U ⊔ matOrth L1)
      have hpos : 0 < Module.finrank ℂ L2 := by change 0 < Module.finrank ℂ ↥(U ⊓ _); omega
      obtain ⟨⟨B0, hB0⟩, hne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
      exact ⟨B0, hB0, fun h => hne (Subtype.ext h)⟩
    rcases hL2ne with ⟨B0, hB0L2, hB0ne⟩
    have hL2le : L2 ≤ Submodule.span ℂ {B0} := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq L1 L2
      have hdisj : L1 ⊓ L2 = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro X ⟨hX1, _, hX2⟩
        exact matIP_self_eq_zero.mp (hX2 X hX1)
      have hle : L1 ⊔ L2 ≤ U := sup_le hL1U inf_le_left
      have hsup : Module.finrank ℂ ↥(L1 ⊔ L2) ≤ 2 := hUdim ▸ Submodule.finrank_mono hle
      have hL2dim : Module.finrank ℂ L2 ≤ 1 := by
        rw [hdisj, finrank_bot, add_zero] at h1; omega
      have hsp : Submodule.span ℂ {B0} ≤ L2 := (Submodule.span_singleton_le_iff_mem _ _).mpr hB0L2
      exact (Submodule.eq_of_le_of_finrank_eq hsp (by
        rw [finrank_span_singleton hB0ne]
        have : 1 ≤ Module.finrank ℂ L2 := by
          simpa [finrank_span_singleton hB0ne] using Submodule.finrank_mono hsp
        omega)).symm.le
    have hL2inv : ∀ g : G, matAct (ρa g) (ρb g) B0 ∈ Submodule.span ℂ {B0} := by
      intro g
      apply hL2le
      refine ⟨hUinv g B0 hB0L2.1, fun X hX => ?_⟩
      have hinvX : matAct (ρa g⁻¹) (ρb g⁻¹) X ∈ L1 := hL1inv g⁻¹ X hX
      have h1 := matIP_matAct (ρa g) (ρb g) (matAct (ρa g⁻¹) (ρb g⁻¹) X) B0
      have hcan : matAct (ρa g) (ρb g) (matAct (ρa g⁻¹) (ρb g⁻¹) X) = X := by
        simp only [matAct, map_inv]
        have ha1 : (ρa g : CMat n n) * ((ρa g)⁻¹ : Matrix.unitaryGroup (Fin n) ℂ) = 1 := by
          exact congrArg Subtype.val (mul_inv_cancel (ρa g))
        have hb1 : (((ρb g)⁻¹ : Matrix.unitaryGroup (Fin n) ℂ) : CMat n n)ᵀ *
            (ρb g : CMat n n)ᵀ = 1 := by
          rw [← Matrix.transpose_mul]
          have : (ρb g : CMat n n) * ((ρb g)⁻¹ : Matrix.unitaryGroup (Fin n) ℂ) = 1 := by
            exact congrArg Subtype.val (mul_inv_cancel (ρb g))
          rw [this, Matrix.transpose_one]
        calc (ρa g : CMat n n) *
              ((((ρa g)⁻¹ : Matrix.unitaryGroup (Fin n) ℂ) : CMat n n) * X *
                (((ρb g)⁻¹ : Matrix.unitaryGroup (Fin n) ℂ) : CMat n n)ᵀ) *
              (ρb g : CMat n n)ᵀ
            = ((ρa g : CMat n n) * ((ρa g)⁻¹ : Matrix.unitaryGroup (Fin n) ℂ)) * X *
              ((((ρb g)⁻¹ : Matrix.unitaryGroup (Fin n) ℂ) : CMat n n)ᵀ *
                (ρb g : CMat n n)ᵀ) := by simp only [Matrix.mul_assoc]
          _ = X := by rw [ha1, hb1, one_mul, mul_one]
      have h2 : matIP X (matAct (ρa g) (ρb g) B0) = matIP (matAct (ρa g⁻¹) (ρb g⁻¹) X) B0 := by
        rw [← h1, hcan]
      rw [h2]
      exact hB0L2.2 _ hinvX
    have hL1span : L1 = Submodule.span ℂ {A0} :=
      (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hA0L) (by
        rw [finrank_span_singleton (fun h => by simp [h, matIP_zero_left] at hA0A0), hL1dim])).symm
    -- Rescale `A0` and `B0` to unitary matrices `A, B ∈ U(n)` with `trace (A^H * B) = 0`
    have hunit_of_line : ∀ X : CMat n n, X ≠ 0 →
        (∀ g : G, ∃ χ : ℂ, matAct (ρa g) (ρb g) X = χ • X) →
        ∃ (s : ℝ), 0 < s ∧ (((s : ℝ) : ℂ) • X) ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
          ∀ g : G, ∃ χ : ℂ, star χ * χ = 1 ∧
            matAct (ρa g) (ρb g) (((s : ℝ) : ℂ) • X) = χ • (((s : ℝ) : ℂ) • X) := by
      intro X hX0 hline
      have hchi : ∀ g : G, ∃ χ : ℂ, star χ * χ = 1 ∧ matAct (ρa g) (ρb g) X = χ • X := by
        intro g
        obtain ⟨χ, hχ⟩ := hline g
        have h1 := matIP_matAct (ρa g) (ρb g) X X
        rw [hχ, matIP_smul_left, matIP_smul_right, ← mul_assoc] at h1
        have hXne : matIP X X ≠ 0 := matIP_self_eq_zero.not.mpr hX0
        exact ⟨χ, mul_right_cancel₀ hXne (by simpa using h1), hχ⟩
      have hcomm : ∀ g : G,
          ((ρb g : CMat n n).map star) * (Xᴴ * X) = (Xᴴ * X) * ((ρb g : CMat n n).map star) := by
        intro g
        obtain ⟨χ, hχ1, hχ⟩ := hchi g
        have hconj : ((ρb g : CMat n n).map star) * (Xᴴ * X) * (ρb g : CMat n n)ᵀ = Xᴴ * X := by
          calc (ρb g : CMat n n).map star * (Xᴴ * X) * (ρb g : CMat n n)ᵀ
              = (matAct (ρa g) (ρb g) X)ᴴ * (matAct (ρa g) (ρb g) X) := by
                simp only [matAct, Matrix.conjTranspose_mul, conjTranspose_transpose_eq_map_star]
                calc (ρb g : CMat n n).map star * (Xᴴ * X) * (ρb g : CMat n n)ᵀ
                    = (ρb g : CMat n n).map star * Xᴴ *
                        ((ρa g : CMat n n)ᴴ * (ρa g : CMat n n)) * X * (ρb g : CMat n n)ᵀ := by
                      rw [unitary_conj_mul (ρa g), mul_one]; simp only [Matrix.mul_assoc]
                  _ = _ := by simp only [Matrix.mul_assoc]
            _ = (star χ * χ) • (Xᴴ * X) := by
                rw [hχ, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
            _ = Xᴴ * X := by rw [hχ1, one_smul]
        calc (ρb g : CMat n n).map star * (Xᴴ * X)
            = ((ρb g : CMat n n).map star * (Xᴴ * X) * (ρb g : CMat n n)ᵀ) *
                (ρb g : CMat n n).map star := by
              rw [Matrix.mul_assoc, unitary_transpose_mul_map_star (ρb g), mul_one]
          _ = (Xᴴ * X) * (ρb g : CMat n n).map star := by rw [hconj]
      obtain ⟨c, hc⟩ := schur_scalar (isMatIrred_conj hb) (Xᴴ * X) hcomm
      have hpos : 0 < (matIP X X).re := matIP_self_re_pos hX0
      have hc_eq : c = (((matIP X X).re / (n : ℝ) : ℝ) : ℂ) := by
        have ht := congrArg Matrix.trace hc
        rw [show (Xᴴ * X).trace = matIP X X from rfl, matIP_self_eq_ofReal, ← matIP_self_re,
          Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at ht
        have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp only [Complex.ofReal_div, Complex.ofReal_natCast]
        field_simp [hnc]
        linear_combination -ht
      let r : ℝ := (matIP X X).re / (n : ℝ)
      have hr : 0 < r := div_pos hpos (Nat.cast_pos.mpr (by omega))
      let s : ℝ := (Real.sqrt r)⁻¹
      have hs : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr hr)
      have hsr : s * s * r = 1 := by
        have hsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt (le_of_lt hr)
        dsimp only [s]
        rw [← mul_inv, hsq, inv_mul_cancel₀ (ne_of_gt hr)]
      have hU1 : (((s : ℝ) : ℂ) • X)ᴴ * (((s : ℝ) : ℂ) • X) = 1 := by
        rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc, hc_eq,
          smul_smul, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
          ← Complex.ofReal_mul, hsr, Complex.ofReal_one, one_smul]
      refine ⟨s, hs, Matrix.mem_unitaryGroup_iff'.mpr (by
        simpa [Matrix.star_eq_conjTranspose] using hU1), fun g => ?_⟩
      obtain ⟨χ, hχ1, hχ⟩ := hchi g
      refine ⟨χ, hχ1, ?_⟩
      simp only [matAct, Matrix.mul_smul, Matrix.smul_mul]
      rw [show (ρa g : CMat n n) * X * (ρb g : CMat n n)ᵀ = matAct (ρa g) (ρb g) X from rfl,
        hχ, smul_comm]
    have hA0ne : A0 ≠ 0 := fun h => by simp [h, matIP_zero_left] at hA0A0
    obtain ⟨sA, hsA, hAU, hAchi⟩ := hunit_of_line A0 hA0ne (fun g => by
      have hm := hL1inv g A0 hA0L
      rw [hL1span, Submodule.mem_span_singleton] at hm
      rcases hm with ⟨χ, hχ⟩; exact ⟨χ, hχ.symm⟩)
    obtain ⟨sB, hsB, hBU, hBchi⟩ := hunit_of_line B0 hB0ne (fun g => by
      rcases Submodule.mem_span_singleton.mp (hL2inv g) with ⟨χ, hχ⟩
      exact ⟨χ, hχ.symm⟩)
    let A : Matrix.unitaryGroup (Fin n) ℂ := ⟨((sA : ℝ) : ℂ) • A0, hAU⟩
    let B : Matrix.unitaryGroup (Fin n) ℂ := ⟨((sB : ℝ) : ℂ) • B0, hBU⟩
    let T : Matrix.unitaryGroup (Fin n) ℂ := B * A⁻¹
    have hTval : (T : CMat n n) = (B : CMat n n) * (A : CMat n n)ᴴ := rfl
    have hTtr : (T : CMat n n).trace = 0 := by
      rw [hTval, Matrix.trace_mul_comm]
      change matIP (A : CMat n n) (B : CMat n n) = 0
      simp only [A, B, matIP_smul_left, matIP_smul_right, hB0L2.2 A0 hA0L, mul_zero]
    have hTns : ∀ c : ℂ, (T : CMat n n) ≠ c • 1 := by
      intro c hc
      have ht := congrArg Matrix.trace hc
      rw [hTtr, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at ht
      have hc0 : c = 0 :=
        (mul_eq_zero.mp ht.symm).resolve_right (Nat.cast_ne_zero.mpr (by omega))
      rw [hc0, zero_smul] at hc
      have h1 := unitary_mul_conj T
      rw [hc, zero_mul] at h1
      have h00 := congrFun (congrFun h1 ⟨0, by omega⟩) ⟨0, by omega⟩
      simp at h00
    obtain ⟨hCT_ge, hCT_lt⟩ := unitary_commutant_bounds hn T hTns
    let CT : Submodule ℂ (CMat n n) :=
      { carrier := {X | (T : CMat n n) * X = X * (T : CMat n n)}
        zero_mem' := by simp
        add_mem' := fun {X1 X2} h1 h2 => by
          change _ * (X1 + X2) = (X1 + X2) * _; rw [mul_add, add_mul, h1, h2]
        smul_mem' := fun c X hX => by
          change _ * (c • X) = (c • X) * _; rw [Matrix.mul_smul, Matrix.smul_mul, hX] }
    let S0 : Submodule ℂ (CMat n n) :=
      { carrier := {Y | Y * (A : CMat n n)ᴴ ∈ CT}
        zero_mem' := by simp [CT]
        add_mem' := fun {Y1 Y2} h1 h2 => by
          change (Y1 + Y2) * _ ∈ CT; rw [add_mul]; exact CT.add_mem h1 h2
        smul_mem' := fun c Y hY => by
          change (c • Y) * _ ∈ CT; rw [Matrix.smul_mul]; exact CT.smul_mem c hY }
    have hS0_iso : Nonempty (S0 ≃ₗ[ℂ] CT) :=
      ⟨{ toFun := fun Y => ⟨Y.1 * (A : CMat n n)ᴴ, Y.2⟩
         map_add' := fun Y Z => Subtype.ext (add_mul _ _ _)
         map_smul' := fun c Y => Subtype.ext (Matrix.smul_mul _ _ _)
         invFun := fun X => ⟨X.1 * (A : CMat n n), by
           change X.1 * (A : CMat n n) * (A : CMat n n)ᴴ ∈ CT
           rw [Matrix.mul_assoc, unitary_mul_conj A, mul_one]; exact X.2⟩
         left_inv := fun Y => Subtype.ext (by
           simp [Matrix.mul_assoc, unitary_conj_mul A])
         right_inv := fun X => Subtype.ext (by
           simp [Matrix.mul_assoc, unitary_mul_conj A]) }⟩
    have hS0_dim : Module.finrank ℂ S0 = Module.finrank ℂ CT :=
      LinearEquiv.finrank_eq (Classical.choice hS0_iso)
    have hS0_inv : ∀ g : G, ∀ Y ∈ S0, matAct (ρa g) (ρb g) Y ∈ S0 := by
      intro g Y hY
      obtain ⟨χA, hχA1, hχA⟩ := hAchi g
      obtain ⟨χB, hχB1, hχB⟩ := hBchi g
      have hρbA : (ρb g : CMat n n)ᵀ * (A : CMat n n)ᴴ =
          χA • ((A : CMat n n)ᴴ * (ρa g : CMat n n)ᴴ) := by
        have h1 : (A : CMat n n) * (ρb g : CMat n n)ᵀ =
            χA • ((ρa g : CMat n n)ᴴ * (A : CMat n n)) := by
          calc (A : CMat n n) * (ρb g : CMat n n)ᵀ
              = (ρa g : CMat n n)ᴴ * matAct (ρa g) (ρb g) A := by
                simp only [matAct, ← Matrix.mul_assoc, unitary_conj_mul (ρa g), Matrix.one_mul]
            _ = χA • ((ρa g : CMat n n)ᴴ * (A : CMat n n)) := by rw [hχA, Matrix.mul_smul]
        calc (ρb g : CMat n n)ᵀ * (A : CMat n n)ᴴ
            = (A : CMat n n)ᴴ * ((A : CMat n n) * (ρb g : CMat n n)ᵀ) * (A : CMat n n)ᴴ := by
              simp only [← Matrix.mul_assoc, unitary_conj_mul A, Matrix.one_mul]
          _ = χA • ((A : CMat n n)ᴴ * (ρa g : CMat n n)ᴴ) := by
              rw [h1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc,
                unitary_mul_conj A, mul_one]
      have hTconj : (ρa g : CMat n n) * (T : CMat n n) * (ρa g : CMat n n)ᴴ =
          (χB * star χA) • (T : CMat n n) := by
        calc (ρa g : CMat n n) * ((B : CMat n n) * (A : CMat n n)ᴴ) * (ρa g : CMat n n)ᴴ
            = (matAct (ρa g) (ρb g) (B : CMat n n)) * (matAct (ρa g) (ρb g) (A : CMat n n))ᴴ := by
              simp only [matAct, Matrix.conjTranspose_mul, conjTranspose_transpose_eq_map_star]
              calc (ρa g : CMat n n) * ((B : CMat n n) * (A : CMat n n)ᴴ) * (ρa g : CMat n n)ᴴ
                  = (ρa g : CMat n n) * (B : CMat n n) *
                    ((ρb g : CMat n n)ᵀ * (ρb g : CMat n n).map star) *
                    (A : CMat n n)ᴴ * (ρa g : CMat n n)ᴴ := by
                    rw [unitary_transpose_mul_map_star (ρb g), mul_one]
                    simp only [Matrix.mul_assoc]
                _ = _ := by simp only [Matrix.mul_assoc]
          _ = (χB * star χA) • (T : CMat n n) := by
              rw [hχB, hχA, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
                smul_smul, hTval]
      let μ : ℂ := χB * star χA
      have hμ_ne : μ ≠ 0 := by
        intro h0
        have : star μ * μ = 1 := by
          calc star (χB * star χA) * (χB * star χA)
              = (star χB * χB) * (star χA * χA) := by simp [star_mul]; ring
            _ = 1 := by rw [hχB1, hχA1, mul_one]
        rw [h0, mul_zero] at this
        exact zero_ne_one this
      have hTpull : (T : CMat n n) * (ρa g : CMat n n) =
          μ⁻¹ • ((ρa g : CMat n n) * (T : CMat n n)) := by
        have h1 := congrArg (· * (ρa g : CMat n n)) hTconj
        simp only [Matrix.mul_assoc, unitary_conj_mul (ρa g), mul_one, Matrix.smul_mul] at h1
        have h2 := congrArg (μ⁻¹ • ·) h1
        rw [smul_smul, inv_mul_cancel₀ hμ_ne, one_smul] at h2
        exact h2.symm
      have hYA : (T : CMat n n) * (Y * (A : CMat n n)ᴴ) =
          (Y * (A : CMat n n)ᴴ) * (T : CMat n n) := hY
      change (T : CMat n n) * (matAct (ρa g) (ρb g) Y * (A : CMat n n)ᴴ) =
        (matAct (ρa g) (ρb g) Y * (A : CMat n n)ᴴ) * (T : CMat n n)
      have hrew : matAct (ρa g) (ρb g) Y * (A : CMat n n)ᴴ =
          χA • ((ρa g : CMat n n) * (Y * (A : CMat n n)ᴴ) * (ρa g : CMat n n)ᴴ) := by
        calc (ρa g : CMat n n) * Y * (ρb g : CMat n n)ᵀ * (A : CMat n n)ᴴ
            = (ρa g : CMat n n) * Y * ((ρb g : CMat n n)ᵀ * (A : CMat n n)ᴴ) := by
              simp only [Matrix.mul_assoc]
          _ = χA • ((ρa g : CMat n n) * (Y * (A : CMat n n)ᴴ) * (ρa g : CMat n n)ᴴ) := by
              rw [hρbA, Matrix.mul_smul]; simp only [Matrix.mul_assoc]
      rw [hrew, Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      calc (T : CMat n n) * ((ρa g : CMat n n) * (Y * (A : CMat n n)ᴴ) * (ρa g : CMat n n)ᴴ)
          = ((T : CMat n n) * (ρa g : CMat n n)) * (Y * (A : CMat n n)ᴴ) * (ρa g : CMat n n)ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = μ⁻¹ • ((ρa g : CMat n n) * ((T : CMat n n) * (Y * (A : CMat n n)ᴴ)) *
              (ρa g : CMat n n)ᴴ) := by
            rw [hTpull, Matrix.smul_mul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]
        _ = μ⁻¹ • ((ρa g : CMat n n) * (Y * (A : CMat n n)ᴴ) *
              ((T : CMat n n) * (ρa g : CMat n n)ᴴ)) := by
            rw [hYA]; simp only [Matrix.mul_assoc]
        _ = (ρa g : CMat n n) * (Y * (A : CMat n n)ᴴ) * (ρa g : CMat n n)ᴴ * (T : CMat n n) := by
            have hTr : μ⁻¹ • ((T : CMat n n) * (ρa g : CMat n n)ᴴ) =
                (ρa g : CMat n n)ᴴ * (T : CMat n n) := by
              calc μ⁻¹ • ((T : CMat n n) * (ρa g : CMat n n)ᴴ)
                  = (ρa g : CMat n n)ᴴ * (μ⁻¹ • ((ρa g : CMat n n) * (T : CMat n n))) *
                      (ρa g : CMat n n)ᴴ := by
                    rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc,
                      unitary_conj_mul (ρa g), Matrix.one_mul]
                _ = (ρa g : CMat n n)ᴴ * (T : CMat n n) := by
                    rw [← hTpull, Matrix.mul_assoc, Matrix.mul_assoc,
                      unitary_mul_conj (ρa g), mul_one]
            rw [← Matrix.mul_smul, hTr]
            simp only [Matrix.mul_assoc]
    have hS0_le : S0 ≤ U := hlow S0 hS0_inv (hS0_dim ▸ hCT_lt)
    have hle2 : Module.finrank ℂ S0 ≤ 2 := hUdim ▸ Submodule.finrank_mono hS0_le
    change 3 ≤ Module.finrank ℂ CT at hCT_ge
    omega
  · exact no_codim_two_irred_case2 hn ha hb hUdim hUinv hlow

/-! ### Section 5: Bridge to `Representation.tprod` and `Representation.IsIrreducible` -/

private noncomputable def stdRep (n : ℕ) :
    Representation ℂ (Matrix.unitaryGroup (Fin n) ℂ) (Fin n → ℂ) :=
  (Units.coeHom (Module.End ℂ (Fin n → ℂ))).comp
    (Matrix.UnitaryGroup.embeddingGL (n := Fin n) (α := ℂ))

private lemma stdRep_apply {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (v : CVec n) :
    stdRep n U v = (U : CMat n n) *ᵥ v := rfl

private lemma isMatIrred_iff_isIrreducible {G : Type*} [Group G] {n : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin n) ℂ) :
    IsMatIrred ρ ↔ Representation.IsIrreducible ((stdRep n).comp ρ) := by
  let σ : Representation ℂ G (CVec n) := (stdRep n).comp ρ
  constructor
  · rintro ⟨hn, hirr⟩
    refine { exists_pair_ne := ⟨⊥, ⊤, fun h => ?_⟩, eq_bot_or_eq_top := fun sr => ?_ }
    · have h0 : Fin n := ⟨0, hn⟩
      have hm : (fun i : Fin n => if i = h0 then (1 : ℂ) else 0) ∈ (⊥ : Submodule ℂ (CVec n)) := by
        change _ ∈ (⊥ : Subrepresentation σ).toSubmodule
        rw [h]; exact Submodule.mem_top
      have hz : (fun i : Fin n => if i = h0 then (1 : ℂ) else 0) = 0 := (Submodule.mem_bot ℂ).mp hm
      have h10 : (1 : ℂ) = 0 := by simpa using congrFun hz h0
      exact one_ne_zero h10
    · rcases hirr sr.toSubmodule (fun g v hv => sr.apply_mem_toSubmodule g hv) with hb | ht
      · exact Or.inl (Subrepresentation.toSubmodule_injective hb)
      · exact Or.inr (Subrepresentation.toSubmodule_injective ht)
  · intro hirr
    refine ⟨?_, fun S hS => ?_⟩
    · by_contra hn0
      have hz : n = 0 := by omega
      subst hz
      have hbt : (⊥ : Subrepresentation σ) = ⊤ :=
        Subrepresentation.toSubmodule_injective
          (Submodule.ext fun v => by
            have hv : v = 0 := funext fun i => Fin.elim0 i
            rw [hv]
            exact ⟨fun _ => (⊤ : Subrepresentation σ).toSubmodule.zero_mem,
              fun _ => (⊥ : Subrepresentation σ).toSubmodule.zero_mem⟩)
      exact hirr.bot_ne_top hbt
    · let sr : Subrepresentation σ :=
        { toSubmodule := S
          apply_mem_toSubmodule := fun g _ hv => hS g _ hv }
      rcases hirr.eq_bot_or_eq_top sr with hb | ht
      · exact Or.inl (congrArg Subrepresentation.toSubmodule hb)
      · exact Or.inr (congrArg Subrepresentation.toSubmodule ht)

/-- Bilinearly convert a tripartite tensor in `(C^a (x) C^b) (x) C^c` into a linear map
`C^c -> CMat a b` sending `w` to the contraction against `w`. -/
private noncomputable def pairCoord {a b : ℕ} (i : Fin a) (j : Fin b) :
    (CVec a ⊗[ℂ] CVec b) →ₗ[ℂ] ℂ :=
  TensorProduct.lift
    { toFun := fun x =>
        { toFun := fun y => x i * y j
          map_add' := fun y1 y2 => by dsimp; ring
          map_smul' := fun r y => by dsimp; ring }
      map_add' := fun x1 x2 => LinearMap.ext fun y => by dsimp; ring
      map_smul' := fun r x => LinearMap.ext fun y => by dsimp; ring }

private noncomputable def tensorToMat {a b c : ℕ} :
    ((CVec a ⊗[ℂ] CVec b) ⊗[ℂ] CVec c) →ₗ[ℂ] (CVec c → CMat a b) :=
  TensorProduct.lift
    { toFun := fun xy =>
        { toFun := fun z w i j => pairCoord i j xy * ∑ k : Fin c, z k * w k
          map_add' := fun z1 z2 => by
            funext w; ext i j
            change pairCoord i j xy * ∑ k, (z1 k + z2 k) * w k =
              pairCoord i j xy * (∑ k, z1 k * w k) + pairCoord i j xy * ∑ k, z2 k * w k
            simp only [add_mul, Finset.sum_add_distrib, mul_add]
          map_smul' := fun r z => by
            funext w; ext i j
            change pairCoord i j xy * ∑ k, (r * z k) * w k =
              r * (pairCoord i j xy * ∑ k, z k * w k)
            simp only [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by ring }
      map_add' := fun xy1 xy2 => LinearMap.ext fun z => by
        funext w; ext i j; simp only [map_add, add_mul]; rfl
      map_smul' := fun r xy => LinearMap.ext fun z => by
        funext w; ext i j; simp only [map_smul, smul_eq_mul, mul_assoc]; rfl }

private lemma tensorToMat_tmul {a b c : ℕ} (x : CVec a) (y : CVec b) (z w : CVec c)
    (i : Fin a) (j : Fin b) :
    tensorToMat ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z) w i j = x i * y j * ∑ k : Fin c, z k * w k := rfl

private lemma tensorToMat_injective {a b c : ℕ} :
    Function.Injective (tensorToMat (a := a) (b := b) (c := c)) := by
  -- Construct a left inverse expanding `v` in the standard basis `(e_i (x) e_j) (x) e_k`
  let invMap : (CVec c → CMat a b) → ((CVec a ⊗[ℂ] CVec b) ⊗[ℂ] CVec c) := fun F =>
    ∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c,
      (F (Pi.single k 1) i j) • ((Pi.single i (1 : ℂ) ⊗ₜ[ℂ] Pi.single j (1 : ℂ)) ⊗ₜ[ℂ]
        Pi.single k (1 : ℂ))
  have hleft : ∀ v : (CVec a ⊗[ℂ] CVec b) ⊗[ℂ] CVec c, invMap (tensorToMat v) = v := by
    have hadd : ∀ u1 u2, invMap (tensorToMat u1) = u1 → invMap (tensorToMat u2) = u2 →
        invMap (tensorToMat (u1 + u2)) = u1 + u2 := fun u1 u2 h1 h2 => by
      simp only [invMap, map_add, Pi.add_apply, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) h1 h2
    intro v
    induction v using TensorProduct.induction_on with
    | zero => simp [invMap]
    | add u1 u2 h1 h2 => exact hadd u1 u2 h1 h2
    | tmul xy z =>
      induction xy using TensorProduct.induction_on with
      | zero => simp [invMap]
      | add p1 p2 h1 h2 => rw [TensorProduct.add_tmul]; exact hadd _ _ h1 h2
      | tmul x y =>
        have hx : x = ∑ i : Fin a, x i • Pi.single i (1 : ℂ) := by
          funext i; simp [Pi.single_apply]
        have hy : y = ∑ j : Fin b, y j • Pi.single j (1 : ℂ) := by
          funext j; simp [Pi.single_apply]
        have hz : z = ∑ k : Fin c, z k • Pi.single k (1 : ℂ) := by
          funext k; simp [Pi.single_apply]
        simp only [invMap, tensorToMat_tmul, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        conv_rhs => rw [hx, hy, hz]
        let term : Fin a → Fin b → Fin c →
            TensorProduct ℂ (TensorProduct ℂ (CVec a) (CVec b)) (CVec c) :=
          fun i j k => (((x i * y j * z k) • (Pi.single i (1 : ℂ) : CVec a)) ⊗ₜ[ℂ]
            (Pi.single j (1 : ℂ) : CVec b)) ⊗ₜ[ℂ] (Pi.single k (1 : ℂ) : CVec c)
        have hsum3 : (∑ k : Fin c, ∑ j : Fin b, ∑ i : Fin a,
              (((z k * (y j * x i)) • (Pi.single i (1 : ℂ) : CVec a)) ⊗ₜ[ℂ]
                (Pi.single j (1 : ℂ) : CVec b)) ⊗ₜ[ℂ] (Pi.single k (1 : ℂ) : CVec c)) =
            ∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c, term i j k := by
          have h1 : (∑ k : Fin c, ∑ j : Fin b, ∑ i : Fin a,
                (((z k * (y j * x i)) • (Pi.single i (1 : ℂ) : CVec a)) ⊗ₜ[ℂ]
                  (Pi.single j (1 : ℂ) : CVec b)) ⊗ₜ[ℂ] (Pi.single k (1 : ℂ) : CVec c)) =
              ∑ k : Fin c, ∑ j : Fin b, ∑ i : Fin a, term i j k :=
            Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun i _ => by
                dsimp only [term]; rw [show z k * (y j * x i) = x i * y j * z k by ring]
          rw [h1, Finset.sum_comm]
          calc (∑ j : Fin b, ∑ k : Fin c, ∑ i : Fin a, term i j k)
              = ∑ j : Fin b, ∑ i : Fin a, ∑ k : Fin c, term i j k :=
                Finset.sum_congr rfl fun j _ => Finset.sum_comm
            _ = ∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c, term i j k := Finset.sum_comm
        simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul',
          TensorProduct.tmul_smul, smul_smul, Finset.smul_sum]
        exact hsum3.symm
  exact Function.LeftInverse.injective hleft

private lemma tensorToMat_tprod {a b c : ℕ} (Ua : Matrix.unitaryGroup (Fin a) ℂ)
    (Ub : Matrix.unitaryGroup (Fin b) ℂ) (Uc : Matrix.unitaryGroup (Fin c) ℂ)
    (v : (CVec a ⊗[ℂ] CVec b) ⊗[ℂ] CVec c) (w : CVec c) :
    tensorToMat (TensorProduct.map (TensorProduct.map (stdRep a Ua) (stdRep b Ub))
      (stdRep c Uc) v) w = matAct Ua Ub (tensorToMat v ((Uc : CMat c c)ᵀ *ᵥ w)) := by
  induction v using TensorProduct.induction_on with
  | zero => simp [matAct]
  | add u1 u2 h1 h2 =>
    simp only [map_add, Pi.add_apply, h1, h2, matAct, Matrix.mul_add, Matrix.add_mul]
  | tmul xy z =>
    induction xy using TensorProduct.induction_on with
    | zero => simp [matAct]
    | add p1 p2 h1 h2 =>
      simp only [TensorProduct.add_tmul, map_add, Pi.add_apply, h1, h2, matAct,
        Matrix.mul_add, Matrix.add_mul]
    | tmul x y =>
      ext i j
      simp only [TensorProduct.map_tmul, tensorToMat_tmul, stdRep_apply, matAct, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.mulVec, dotProduct]
      have hz : ∑ k : Fin c, (∑ l : Fin c, (Uc : CMat c c) k l * z l) * w k =
          ∑ l : Fin c, z l * ∑ k : Fin c, (Uc : CMat c c) k l * w k := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [hz]
      let sZ : ℂ := ∑ l : Fin c, z l * ∑ k : Fin c, (Uc : CMat c c) k l * w k
      change (∑ p : Fin a, (Ua : CMat a a) i p * x p) *
          (∑ q : Fin b, (Ub : CMat b b) j q * y q) * sZ =
          ∑ q : Fin b, (∑ p : Fin a, (Ua : CMat a a) i p * (x p * y q * sZ)) *
            (Ub : CMat b b) j q
      have hstep : (∑ p : Fin a, (Ua : CMat a a) i p * x p) *
              (∑ q : Fin b, (Ub : CMat b b) j q * y q) * sZ =
            ∑ p : Fin a, ∑ q : Fin b,
              (Ua : CMat a a) i p * (x p * y q * sZ) * (Ub : CMat b b) j q := by
        have hinner : ∀ p : Fin a,
            (∑ q : Fin b, (Ua : CMat a a) i p * x p * ((Ub : CMat b b) j q * y q) * sZ) =
            ∑ q : Fin b, (Ua : CMat a a) i p * (x p * y q * sZ) * (Ub : CMat b b) j q :=
          fun p => Finset.sum_congr rfl fun q _ => by ring
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ => hinner p
      calc (∑ p : Fin a, (Ua : CMat a a) i p * x p) *
              (∑ q : Fin b, (Ub : CMat b b) j q * y q) * sZ
          = ∑ p : Fin a, ∑ q : Fin b,
              (Ua : CMat a a) i p * (x p * y q * sZ) * (Ub : CMat b b) j q := hstep
        _ = ∑ q : Fin b, (∑ p : Fin a, (Ua : CMat a a) i p * (x p * y q * sZ)) *
              (Ub : CMat b b) j q := by
            rw [Finset.sum_comm]
            simp only [Finset.sum_mul]

private theorem no_invariant_tensor_matrix {G : Type*} [Group G] {n : ℕ} (hn : 3 ≤ n)
    (ρa ρb : G →* Matrix.unitaryGroup (Fin n) ℂ)
    (ρc : G →* Matrix.unitaryGroup (Fin (n ^ 2 - 2)) ℂ)
    (ha : Representation.IsIrreducible ((stdRep n).comp ρa))
    (hb : Representation.IsIrreducible ((stdRep n).comp ρb))
    (hc : Representation.IsIrreducible ((stdRep (n ^ 2 - 2)).comp ρc))
    (v : (CVec n ⊗[ℂ] CVec n) ⊗[ℂ] CVec (n ^ 2 - 2)) (hv0 : v ≠ 0)
    (hinv : ∀ g : G,
      Representation.tprod (Representation.tprod ((stdRep n).comp ρa) ((stdRep n).comp ρb))
        ((stdRep (n ^ 2 - 2)).comp ρc) g v = v) :
    False := by
  have ha' : IsMatIrred ρa := (isMatIrred_iff_isIrreducible ρa).mpr ha
  have hb' : IsMatIrred ρb := (isMatIrred_iff_isIrreducible ρb).mpr hb
  have hc' : IsMatIrred ((mapStarHom (n ^ 2 - 2)).comp ρc) :=
    isMatIrred_conj ((isMatIrred_iff_isIrreducible ρc).mpr hc)
  let Φ : CVec (n ^ 2 - 2) →ₗ[ℂ] CMat n n :=
    { toFun := fun w => tensorToMat v w
      map_add' := fun w1 w2 => by
        have hlin : ∀ u : (CVec n ⊗[ℂ] CVec n) ⊗[ℂ] CVec (n ^ 2 - 2),
            tensorToMat u (w1 + w2) = tensorToMat u w1 + tensorToMat u w2 := fun u => by
          induction u using TensorProduct.induction_on with
          | zero => simp
          | add u1 u2 h1 h2 =>
            simp only [map_add, Pi.add_apply, h1, h2]
            ext i j; simp only [Matrix.add_apply]; ring
          | tmul xy z =>
            induction xy using TensorProduct.induction_on with
            | zero => simp
            | add p1 p2 h1 h2 =>
              simp only [TensorProduct.add_tmul, map_add, Pi.add_apply, h1, h2]
              ext i j; simp only [Matrix.add_apply]; ring
            | tmul x y =>
              ext i j; simp [tensorToMat_tmul, mul_add, Finset.sum_add_distrib]
        exact hlin v
      map_smul' := fun r w => by
        have hlin : ∀ u : (CVec n ⊗[ℂ] CVec n) ⊗[ℂ] CVec (n ^ 2 - 2),
            tensorToMat u (r • w) = r • tensorToMat u w := fun u => by
          induction u using TensorProduct.induction_on with
          | zero => simp
          | add u1 u2 h1 h2 => simp only [map_add, Pi.add_apply, h1, h2, smul_add]
          | tmul xy z =>
            induction xy using TensorProduct.induction_on with
            | zero => simp
            | add p1 p2 h1 h2 =>
              simp only [TensorProduct.add_tmul, map_add, Pi.add_apply, h1, h2, smul_add]
            | tmul x y =>
              ext i j; simp [tensorToMat_tmul, mul_left_comm, Finset.mul_sum]
        exact hlin v }
  have hΦ_eq : ∀ g : G, ∀ w : CVec (n ^ 2 - 2),
      matAct (ρa g) (ρb g) (Φ w) = Φ ((ρc g : CMat (n ^ 2 - 2) (n ^ 2 - 2)).map star *ᵥ w) := by
    intro g w
    have h1 := tensorToMat_tprod (ρa g) (ρb g) (ρc g) v
      ((ρc g : CMat (n ^ 2 - 2) (n ^ 2 - 2)).map star *ᵥ w)
    have h2 : Representation.tprod
        (Representation.tprod ((stdRep n).comp ρa) ((stdRep n).comp ρb))
        ((stdRep (n ^ 2 - 2)).comp ρc) g v =
        TensorProduct.map (TensorProduct.map (stdRep n (ρa g)) (stdRep n (ρb g)))
          (stdRep (n ^ 2 - 2) (ρc g)) v := rfl
    rw [← h2, hinv g, Matrix.mulVec_mulVec, unitary_transpose_mul_map_star (ρc g),
      Matrix.one_mulVec] at h1
    exact h1.symm
  have hΦ_ne : LinearMap.ker Φ ≠ ⊤ := by
    intro htop
    apply hv0
    apply tensorToMat_injective
    rw [map_zero]
    funext w
    exact (LinearMap.mem_ker.mp (by rw [htop]; trivial))
  have hker_inv : ∀ g : G, ∀ w ∈ LinearMap.ker Φ,
      (((mapStarHom (n ^ 2 - 2)).comp ρc) g : CMat (n ^ 2 - 2) (n ^ 2 - 2)) *ᵥ w ∈
        LinearMap.ker Φ := by
    intro g w hw
    change Φ ((ρc g : CMat (n ^ 2 - 2) (n ^ 2 - 2)).map star *ᵥ w) = 0
    rw [← hΦ_eq g w, LinearMap.mem_ker.mp hw]
    simp [matAct]
  have hΦ_inj : Function.Injective Φ := LinearMap.ker_eq_bot.mp
    ((hc'.2 _ hker_inv).resolve_right hΦ_ne)
  let W : Submodule ℂ (CMat n n) := LinearMap.range Φ
  have hWdim : Module.finrank ℂ W = n ^ 2 - 2 := by
    rw [LinearMap.finrank_range_of_inj hΦ_inj, Module.finrank_pi, Fintype.card_fin]
  have hWinv : ∀ g : G, ∀ Y ∈ W, matAct (ρa g) (ρb g) Y ∈ W := by
    rintro g _ ⟨w, rfl⟩
    exact ⟨_, (hΦ_eq g w).symm⟩
  have hWirr : ∀ W' : Submodule ℂ (CMat n n), W' ≤ W →
      (∀ g : G, ∀ Y ∈ W', matAct (ρa g) (ρb g) Y ∈ W') → W' = ⊥ ∨ W' = W := by
    intro W' hW'le hW'inv
    let S : Submodule ℂ (CVec (n ^ 2 - 2)) := W'.comap Φ
    have hSinv : ∀ g : G, ∀ w ∈ S,
        (((mapStarHom (n ^ 2 - 2)).comp ρc) g : CMat (n ^ 2 - 2) (n ^ 2 - 2)) *ᵥ w ∈ S := by
      intro g w hw
      change Φ ((ρc g : CMat (n ^ 2 - 2) (n ^ 2 - 2)).map star *ᵥ w) ∈ W'
      rw [← hΦ_eq g w]
      exact hW'inv g (Φ w) hw
    rcases hc'.2 S hSinv with hbot | htop
    · left
      rw [Submodule.eq_bot_iff]
      intro Y hY
      obtain ⟨w, rfl⟩ := hW'le hY
      have hw : w = 0 := (Submodule.eq_bot_iff S).mp hbot w hY
      rw [hw, map_zero]
    · right
      refine le_antisymm hW'le ?_
      rintro _ ⟨w, rfl⟩
      exact show w ∈ S by rw [htop]; trivial
  exact no_codim_two_irred_subspace hn ha' hb' W hWdim hWinv hWirr

/-! ### Section 6: Arithmetic of the squared and unsquared dimension criteria -/

private lemma gcd_sq_sub_two (n : ℕ) (hn : 2 ≤ n) :
    Nat.gcd n (n ^ 2 - 2) = Nat.gcd n 2 := by
  have h1 : n ^ 2 - 2 + 2 = n * n := by
    have h4 : 4 ≤ n * n := by nlinarith
    rw [sq]; omega
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
    have hd1 : Nat.gcd n (n ^ 2 - 2) ∣ n * n :=
      dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) n
    have hd2 : Nat.gcd n (n ^ 2 - 2) ∣ n ^ 2 - 2 := Nat.gcd_dvd_right _ _
    rwa [← h1, Nat.dvd_add_right hd2] at hd1
  · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
    have hd1 : Nat.gcd n 2 ∣ n * n := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) n
    have hd2 : Nat.gcd n 2 ∣ 2 := Nat.gcd_dvd_right _ _
    rwa [← h1, Nat.dvd_add_left hd2] at hd1

private lemma strict_dimensionCriterion_codim_two (n : ℕ) (hn : 3 ≤ n) :
    n ^ 2 + n ^ 2 + (n ^ 2 - 2) ^ 2 + (Nat.gcd (Nat.gcd n n) (n ^ 2 - 2)) ^ 2 <
      n * n * (n ^ 2 - 2) + (Nat.gcd n n) ^ 2 +
        (Nat.gcd n (n ^ 2 - 2)) ^ 2 + (Nat.gcd n (n ^ 2 - 2)) ^ 2 := by
  rw [Nat.gcd_self, gcd_sq_sub_two n (by omega)]
  let g := Nat.gcd n 2
  have hg : 1 ≤ g := Nat.gcd_pos_of_pos_right n (by norm_num)
  have h1 : 2 ≤ n ^ 2 := by nlinarith
  zify [h1]
  nlinarith

private lemma unsquared_criterion_codim_two (n : ℕ) (hn : 3 ≤ n) :
    n ^ 2 + n ^ 2 + (n ^ 2 - 2) ^ 2 + Nat.gcd (Nat.gcd n n) (n ^ 2 - 2) ≤
      n * n * (n ^ 2 - 2) + Nat.gcd n n +
        Nat.gcd n (n ^ 2 - 2) + Nat.gcd n (n ^ 2 - 2) := by
  rw [Nat.gcd_self, gcd_sq_sub_two n (by omega)]
  have hg : 1 ≤ Nat.gcd n 2 := Nat.gcd_pos_of_pos_right n (by norm_num)
  have h1 : 2 ≤ n ^ 2 := by nlinarith
  zify [h1]
  nlinarith

private lemma strict_unsquared_criterion_codim_two (n : ℕ) (hn : 4 ≤ n) :
    n ^ 2 + n ^ 2 + (n ^ 2 - 2) ^ 2 + Nat.gcd (Nat.gcd n n) (n ^ 2 - 2) <
      n * n * (n ^ 2 - 2) + Nat.gcd n n +
        Nat.gcd n (n ^ 2 - 2) + Nat.gcd n (n ^ 2 - 2) := by
  rw [Nat.gcd_self, gcd_sq_sub_two n (by omega)]
  have hg : 1 ≤ Nat.gcd n 2 := Nat.gcd_pos_of_pos_right n (by norm_num)
  have h1 : 2 ≤ n ^ 2 := by nlinarith
  zify [h1]
  nlinarith

/-! ### Section 7: Explicit realizations, sharpness, and `(3, 3, c)` for `1 <= c <= 9` -/

private lemma isCompact_unitaryGroup (n : ℕ) :
    CompactSpace (Matrix.unitaryGroup (Fin n) ℂ) := by
  refine ⟨?_⟩
  rw [← isCompact_iff_isCompact_univ]
  let box : Set (CMat n n) :=
    Set.pi Set.univ fun _ : Fin n => Set.pi Set.univ fun _ : Fin n =>
      Metric.closedBall (0 : ℂ) 1
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1
  have hsub : (Matrix.unitaryGroup (Fin n) ℂ : Set (CMat n n)) ⊆ box := by
    intro U hU i _ j _
    rw [Metric.mem_closedBall, dist_zero_right]
    have hcol : ∑ k : Fin n, Complex.normSq (U k j) = 1 := by
      have h1 : (Uᴴ * U) j j = 1 := by
        have := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hU) j) j
        simpa [Matrix.star_eq_conjTranspose] using this
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_mul_self_eq_normSq,
        ← Complex.ofReal_sum] at h1
      simpa using congrArg Complex.re h1
    have hle : Complex.normSq (U i j) ≤ 1 := by
      rw [← hcol]
      exact Finset.single_le_sum (fun k _ => Complex.normSq_nonneg (U k j)) (Finset.mem_univ i)
    rw [← Complex.norm_mul_self_eq_normSq] at hle
    nlinarith [norm_nonneg (U i j)]
  have hclosed : IsClosed (Matrix.unitaryGroup (Fin n) ℂ : Set (CMat n n)) := by
    have hset : (Matrix.unitaryGroup (Fin n) ℂ : Set (CMat n n)) =
        {U : CMat n n | U * Uᴴ = 1} ∩ {U : CMat n n | Uᴴ * U = 1} := by
      ext U
      constructor
      · intro h
        exact ⟨by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp h,
          by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp h⟩
      · rintro ⟨h1, _⟩
        exact Matrix.mem_unitaryGroup_iff.mpr (by simpa [Matrix.star_eq_conjTranspose] using h1)
    have hc_mul1 : Continuous (fun U : CMat n n => U * Uᴴ) := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine continuous_finsetSum _ fun k _ => ?_
      have h1 : Continuous (fun U : CMat n n => U i k) :=
        (continuous_apply k).comp (continuous_apply i)
      have h2 : Continuous (fun U : CMat n n => U j k) :=
        (continuous_apply k).comp (continuous_apply j)
      exact h1.mul (continuous_star.comp h2)
    have hc_mul2 : Continuous (fun U : CMat n n => Uᴴ * U) := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine continuous_finsetSum _ fun k _ => ?_
      have h1 : Continuous (fun U : CMat n n => U k i) :=
        (continuous_apply i).comp (continuous_apply k)
      have h2 : Continuous (fun U : CMat n n => U k j) :=
        (continuous_apply j).comp (continuous_apply k)
      exact (continuous_star.comp h1).mul h2
    rw [hset]
    exact (isClosed_eq hc_mul1 continuous_const).inter (isClosed_eq hc_mul2 continuous_const)
  exact hbox.of_isClosed_subset hclosed hsub

/-- Build a closed subgroup of `U(a) × U(b) × U(c)` realizing `(a, b, c)` from an orthonormal
invariant family `B : Fin c → CMat a b` under a group `G` (either finite or compact with
continuous representations). -/
private lemma realize_from_onb {G : Type*} [Group G] {a b c : ℕ}
    (ρa : G →* Matrix.unitaryGroup (Fin a) ℂ)
    (ρb : G →* Matrix.unitaryGroup (Fin b) ℂ)
    (B : Fin c → CMat a b)
    (hBo : ∀ k l, matIP (B k) (B l) = if k = l then 1 else 0)
    (hBinv : ∀ g : G, ∀ k : Fin c,
      matAct (ρa g) (ρb g) (B k) ∈ Submodule.span ℂ (Set.range B))
    (ha : IsMatIrred ρa) (hb : IsMatIrred ρb)
    (hc : 0 < c ∧ ∀ S : Submodule ℂ (CMat a b), S ≤ Submodule.span ℂ (Set.range B) →
      (∀ g : G, ∀ X ∈ S, matAct (ρa g) (ρb g) X ∈ S) →
      S = ⊥ ∨ S = Submodule.span ℂ (Set.range B))
    (hclosed_cond : Finite G ∨
      ∃ (_ : TopologicalSpace G), CompactSpace G ∧ Continuous ρa ∧ Continuous ρb) :
    ∃ H : Subgroup (Matrix.unitaryGroup (Fin a) ℂ ×
        Matrix.unitaryGroup (Fin b) ℂ × Matrix.unitaryGroup (Fin c) ℂ),
      IsClosed (SetLike.coe H) ∧
      let left : H →* Matrix.unitaryGroup (Fin a) ℂ := (MonoidHom.fst _ _).comp H.subtype
      let right : H →* Matrix.unitaryGroup (Fin b) ℂ × Matrix.unitaryGroup (Fin c) ℂ :=
        (MonoidHom.snd _ _).comp H.subtype
      let ra := (stdRep a).comp left
      let rb := (stdRep b).comp ((MonoidHom.fst _ _).comp right)
      let rc := (stdRep c).comp ((MonoidHom.snd _ _).comp right)
      Representation.IsIrreducible ra ∧ Representation.IsIrreducible rb ∧
        Representation.IsIrreducible rc ∧
        ∃ v, v ≠ 0 ∧ ∀ h : H,
          Representation.tprod (Representation.tprod ra rb) rc h v = v := by
  let W : Submodule ℂ (CMat a b) := Submodule.span ℂ (Set.range B)
  have hBW : ∀ k, B k ∈ W := fun k => Submodule.subset_span ⟨k, rfl⟩
  have hWdim : Module.finrank ℂ W = c := by
    rw [finrank_span_eq_card (mat_onb_li hBo), Fintype.card_fin]
  have hexp : ∀ g : G, ∀ k : Fin c,
      matAct (ρa g) (ρb g) (B k) = ∑ l : Fin c, matIP (B l) (matAct (ρa g) (ρb g) (B k)) • B l :=
    fun g k => mat_onb_expand hBW hBo hWdim (hBinv g k)
  let mc : G → CMat c c := fun g l k => star (matIP (B l) (matAct (ρa g) (ρb g) (B k)))
  have hmc_one : mc 1 = 1 := by
    ext l k; simp [mc, matAct, hBo, Matrix.one_apply]
  have hmc_mul : ∀ g1 g2 : G, mc (g1 * g2) = mc g1 * mc g2 := by
    intro g1 g2
    ext l k
    have hact_mul : matAct (ρa (g1 * g2)) (ρb (g1 * g2)) (B k) =
        matAct (ρa g1) (ρb g1) (matAct (ρa g2) (ρb g2) (B k)) := by
      simp [matAct, Matrix.transpose_mul, Matrix.mul_assoc]
    have hlin : matAct (ρa g1) (ρb g1) (matAct (ρa g2) (ρb g2) (B k)) =
        ∑ m : Fin c, matIP (B m) (matAct (ρa g2) (ρb g2) (B k)) •
          matAct (ρa g1) (ρb g1) (B m) := by
      conv_lhs => rw [hexp g2 k]
      simp [matAct, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    change mc (g1 * g2) l k = ∑ m : Fin c, mc g1 l m * mc g2 m k
    dsimp only [mc]
    rw [hact_mul, hlin, matIP_sum_right, star_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [matIP_smul_right, star_mul, mul_comm]
  have hmc_unit : ∀ g : G, mc g ∈ Matrix.unitaryGroup (Fin c) ℂ := by
    intro g
    have h1 : (mc g)ᴴ * mc g = 1 := by
      ext k1 k2
      have hip : matIP (matAct (ρa g) (ρb g) (B k2)) (matAct (ρa g) (ρb g) (B k1)) =
          if k1 = k2 then 1 else 0 := by
        rw [matIP_matAct, hBo]; by_cases h : k1 = k2 <;> simp [h, eq_comm]
      rw [hexp g k2, hexp g k1] at hip
      have hterm : ∀ m : Fin c,
          matIP (∑ l, matIP (B l) (matAct (ρa g) (ρb g) (B k2)) • B l) (B m) =
            star (matIP (B m) (matAct (ρa g) (ρb g) (B k2))) := fun m => by
        rw [← matIP_conj_symm, matIP_sum_right]
        simp [matIP_smul_right, hBo]
      rw [matIP_sum_right] at hip
      simp only [matIP_smul_right, hterm] at hip
      change ∑ m : Fin c, star (mc g m k1) * mc g m k2 = if k1 = k2 then 1 else 0
      rw [← hip]
      refine Finset.sum_congr rfl fun m _ => ?_
      dsimp only [mc]; rw [star_star, mul_comm]
    refine Matrix.mem_unitaryGroup_iff'.mpr ?_
    simpa [Matrix.star_eq_conjTranspose] using h1
  let ρc : G →* Matrix.unitaryGroup (Fin c) ℂ :=
    { toFun := fun g => ⟨mc g, hmc_unit g⟩
      map_one' := Subtype.ext hmc_one
      map_mul' := fun g1 g2 => Subtype.ext (hmc_mul g1 g2) }
  let Φ : G →* Matrix.unitaryGroup (Fin a) ℂ ×
      Matrix.unitaryGroup (Fin b) ℂ × Matrix.unitaryGroup (Fin c) ℂ :=
    { toFun := fun g => (ρa g, ρb g, ρc g)
      map_one' := by simp
      map_mul' := fun g1 g2 => by simp }
  let H := Φ.range
  have hHclosed : IsClosed (SetLike.coe H) := by
    rcases hclosed_cond with hfin | ⟨tG, hcomp, hca, hcb⟩
    · exact (@Set.finite_range _ _ Φ hfin).isClosed
    · have hcc : @Continuous G _ tG _ ρc := by
        exact (fun [inst : TopologicalSpace G] (h1 : Continuous ρa) (h2 : Continuous ρb) =>
          show Continuous ρc from Continuous.subtype_mk
            (continuous_pi fun l => continuous_pi fun k => by
              simp only [mc, matIP_eq_sum, matAct, Matrix.mul_apply, Matrix.transpose_apply]
              refine continuous_star.comp (continuous_finsetSum _ fun i _ =>
                continuous_finsetSum _ fun j _ => continuous_const.mul ?_)
              refine continuous_finsetSum _ fun q _ =>
                (continuous_finsetSum _ fun p _ => ?_).mul ?_
              · have hpi : Continuous (fun M : CMat a a => M i p) :=
                  (continuous_apply p).comp (continuous_apply i)
                exact (hpi.comp (continuous_subtype_val.comp h1)).mul continuous_const
              · have hqj : Continuous (fun M : CMat b b => M j q) :=
                  (continuous_apply q).comp (continuous_apply j)
                exact hqj.comp (continuous_subtype_val.comp h2)) _) (inst := tG) hca hcb
      have hcΦ : @Continuous G _ tG _ Φ := hca.prodMk (hcb.prodMk hcc)
      have hrange : (H : Set _) = Set.range Φ := rfl
      rw [hrange, ← Set.image_univ]
      exact (@IsCompact.image _ _ tG _ Set.univ Φ (@CompactSpace.isCompact_univ G tG hcomp)
        hcΦ).isClosed
  -- Transfer irreducibility from `G` to `H = Φ.range`
  have hirr_of : ∀ {d : ℕ} (π : (Matrix.unitaryGroup (Fin a) ℂ ×
      Matrix.unitaryGroup (Fin b) ℂ × Matrix.unitaryGroup (Fin c) ℂ) →*
      Matrix.unitaryGroup (Fin d) ℂ),
      IsMatIrred (π.comp Φ) →
        Representation.IsIrreducible ((stdRep d).comp (π.comp H.subtype)) := by
    intro d π h
    rw [← isMatIrred_iff_isIrreducible]
    refine ⟨h.1, fun S hS => h.2 S fun g v hv => hS ⟨Φ g, ⟨g, rfl⟩⟩ v hv⟩
  have hc_irred : IsMatIrred ρc := by
    have hconj_irr : IsMatIrred ((mapStarHom c).comp ρc) := by
      refine ⟨hc.1, fun S hS => ?_⟩
      let emb : CVec c →ₗ[ℂ] CMat a b :=
        { toFun := fun w => ∑ k : Fin c, w k • B k
          map_add' := fun w1 w2 => by simp [add_smul, Finset.sum_add_distrib]
          map_smul' := fun r w => by simp [smul_smul, Finset.smul_sum] }
      have hemb_inj : Function.Injective emb := fun w1 w2 h => by
        funext k
        exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp (mat_onb_li hBo) (w1 - w2)
          (by simpa [emb, sub_smul, Finset.sum_sub_distrib, sub_eq_zero] using h) k)
      have hemb_eq : ∀ g : G, ∀ w : CVec c,
          matAct (ρa g) (ρb g) (emb w) = emb ((mc g).map star *ᵥ w) := by
        intro g w
        simp only [emb, LinearMap.coe_mk, AddHom.coe_mk, matAct, Matrix.mul_sum, Matrix.sum_mul,
          Matrix.mul_smul, Matrix.smul_mul]
        have : ∀ k, (ρa g : CMat a a) * B k * (ρb g : CMat b b)ᵀ =
            ∑ l, matIP (B l) (matAct (ρa g) (ρb g) (B k)) • B l := hexp g
        simp only [this, Finset.smul_sum, smul_smul, Matrix.mulVec, dotProduct,
          Finset.sum_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
        congr 1
        change w k * matIP (B l) (matAct (ρa g) (ρb g) (B k)) = star (mc g l k) * w k
        simp only [mc, star_star]
        ring
      let SW := S.map emb
      have hSW_le : SW ≤ W := by
        rintro _ ⟨w, _, rfl⟩
        change ∑ k : Fin c, w k • B k ∈ W
        exact Submodule.sum_mem W fun k _ => W.smul_mem (w k) (hBW k)
      have hSW_inv : ∀ g : G, ∀ X ∈ SW, matAct (ρa g) (ρb g) X ∈ SW := by
        rintro g _ ⟨w, hw, rfl⟩
        exact ⟨_, hS g w hw, (hemb_eq g w).symm⟩
      rcases hc.2 SW hSW_le hSW_inv with hbot | htop
      · left
        rw [Submodule.eq_bot_iff]
        intro w hw
        exact hemb_inj (by rw [map_zero]; exact (Submodule.eq_bot_iff SW).mp hbot _ ⟨w, hw, rfl⟩)
      · right
        rw [Submodule.eq_top_iff']
        intro w
        have hmw : emb w ∈ SW := by
          rw [htop]
          change ∑ k : Fin c, w k • B k ∈ W
          exact Submodule.sum_mem W fun k _ => W.smul_mem (w k) (hBW k)
        rcases hmw with ⟨w', hw', hww'⟩
        rwa [← hemb_inj hww']
    have := isMatIrred_conj hconj_irr
    have hcomp : (mapStarHom c).comp ((mapStarHom c).comp ρc) = ρc := by
      ext g i j; change star (star (mc g i j)) = mc g i j; simp
    rwa [hcomp] at this
  refine ⟨H, hHclosed,
    hirr_of (MonoidHom.fst _ _) ha,
    hirr_of ((MonoidHom.fst _ _).comp (MonoidHom.snd _ _)) hb,
    hirr_of ((MonoidHom.snd _ _).comp (MonoidHom.snd _ _)) hc_irred, ?_⟩
  -- Invariant vector `v = ∑ k, ∑ i, ∑ j, B k i j • ((e_i (x) e_j) (x) e_k)`
  let v : (CVec a ⊗[ℂ] CVec b) ⊗[ℂ] CVec c :=
    ∑ k : Fin c, ∑ i : Fin a, ∑ j : Fin b,
      (B k i j) • ((Pi.single i (1 : ℂ) ⊗ₜ[ℂ] Pi.single j (1 : ℂ)) ⊗ₜ[ℂ] Pi.single k (1 : ℂ))
  have hv_mat : ∀ w : CVec c, tensorToMat v w = ∑ k : Fin c, w k • B k := by
    intro w
    ext i j
    simp only [v, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply,
      Matrix.smul_apply, tensorToMat_tmul, Pi.single_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp [mul_comm]
      · intro b _ hb; simp [hb.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by simp [ha.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨v, ?_, ?_⟩
  · intro hv0
    let k0 : Fin c := ⟨0, hc.1⟩
    have h0 := congrArg (fun u => tensorToMat u (Pi.single k0 1)) hv0
    rw [map_zero, hv_mat] at h0
    simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at h0
    have : matIP (B k0) (B k0) = 1 := by simp [hBo]
    have hBk0 : B k0 = 0 := h0
    rw [hBk0, matIP_zero_left] at this
    exact zero_ne_one this
  · rintro ⟨_, g, rfl⟩
    apply tensorToMat_injective
    funext w
    have h1 := tensorToMat_tprod (ρa g) (ρb g) (ρc g) v w
    change tensorToMat (TensorProduct.map (TensorProduct.map (stdRep a (ρa g)) (stdRep b (ρb g)))
      (stdRep c (ρc g)) v) w = tensorToMat v w
    rw [h1, hv_mat, hv_mat]
    simp only [matAct, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    have hexp' : ∀ k, (ρa g : CMat a a) * B k * (ρb g : CMat b b)ᵀ =
        ∑ l, matIP (B l) (matAct (ρa g) (ρb g) (B k)) • B l := hexp g
    simp only [hexp', Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    have hswap_sum : (∑ x : Fin c, (∑ j : Fin c, mc g j x * w j) *
          matIP (B l) (matAct (ρa g) (ρb g) (B x))) =
        ∑ j : Fin c, w j * ∑ x : Fin c, mc g j x * star (mc g l x) := by
      simp only [mc, star_star, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun x _ => by ring))
    change (∑ x : Fin c, (∑ j : Fin c, mc g j x * w j) *
      matIP (B l) (matAct (ρa g) (ρb g) (B x))) = w l
    rw [hswap_sum]
    have huu : mc g * (mc g)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (hmc_unit g)
    have hrow : ∀ j : Fin c, ∑ x : Fin c, mc g j x * star (mc g l x) =
        if j = l then 1 else 0 := fun j => by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
        congrFun (congrFun huu j) l
    simp only [hrow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Diagonal sign unitary matrix on `CVec n`. -/
private def diagUnitary {n : ℕ} (s : Fin n → ℂ) (hs : ∀ i, star (s i) * s i = 1) :
    Matrix.unitaryGroup (Fin n) ℂ :=
  ⟨Matrix.diagonal s, by
    refine Matrix.mem_unitaryGroup_iff'.mpr ?_
    ext i j
    simp only [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Pi.star_apply, hs, Matrix.one_apply]⟩

/-- Permutation unitary matrix on `CVec n`. -/
private def permUnitary {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix.unitaryGroup (Fin n) ℂ :=
  ⟨Matrix.of fun i j => if i = σ j then 1 else 0, by
    refine Matrix.mem_unitaryGroup_iff'.mpr ?_
    ext i j
    simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (σ i)]
    · simp [σ.injective.eq_iff]
    · intro k _ hk; rw [if_neg hk]
    · intro h; exact absurd (Finset.mem_univ _) h⟩

/-- Standard action of `U(n)` on `CVec n` is irreducible for `n >= 1`. -/
private lemma isMatIrred_id {n : ℕ} (hn : 0 < n) :
    IsMatIrred (MonoidHom.id (Matrix.unitaryGroup (Fin n) ℂ)) := by
  refine ⟨hn, fun S hS => ?_⟩
  by_cases hbot : S = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨v, hvS, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hex : ∃ i0 : Fin n, v i0 ≠ 0 := by
      by_contra hall
      exact hv0 (funext fun i => not_not.mp fun h => hall ⟨i, h⟩)
    rcases hex with ⟨i0, hi0⟩
    -- Project onto `e_{i0}` using `1 - diag(-1 at i0, 1 elsewhere)`
    let U0 := diagUnitary (fun i : Fin n => if i = i0 then (-1 : ℂ) else 1)
      (fun i => by split_ifs <;> norm_num)
    have hdiff : v - (U0 : CMat n n) *ᵥ v = (2 * v i0) • Pi.single i0 (1 : ℂ) := by
      funext i
      simp only [U0, diagUnitary, Pi.sub_apply, Matrix.mulVec_diagonal, Pi.smul_apply,
        Pi.single_apply, smul_eq_mul]
      split_ifs with h
      · subst h; ring
      · ring
    have hei0 : Pi.single i0 (1 : ℂ) ∈ S := by
      have h1 : (2 * v i0) • Pi.single i0 (1 : ℂ) ∈ S := by
        rw [← hdiff]; exact S.sub_mem hvS (hS U0 v hvS)
      have hne : 2 * v i0 ≠ 0 := mul_ne_zero two_ne_zero hi0
      have hsm := S.smul_mem (2 * v i0)⁻¹ h1
      rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hsm
    have hall : ∀ j : Fin n, Pi.single j (1 : ℂ) ∈ S := by
      intro j
      have h1 := hS (permUnitary (Equiv.swap i0 j)) (Pi.single i0 1) hei0
      have heq : (permUnitary (Equiv.swap i0 j) : CMat n n) *ᵥ Pi.single i0 (1 : ℂ) =
          Pi.single j (1 : ℂ) := by
        funext k; simp [permUnitary, Matrix.mulVec, dotProduct, Pi.single_apply]
      exact Set.mem_of_eq_of_mem heq.symm h1
    rw [Submodule.eq_top_iff']
    intro w
    have hw : w = ∑ j : Fin n, w j • Pi.single j (1 : ℂ) := by
      funext j; simp [Pi.single_apply]
    rw [hw]
    exact Submodule.sum_mem S fun j _ => S.smul_mem _ (hall j)

/-- Codimension-zero realization: `(n, n, n^2)` is realizable for all `n >= 1`. -/
private lemma realize_codim_zero_aux (n : ℕ) (hn : 1 ≤ n) :
    ∃ H : Subgroup (Matrix.unitaryGroup (Fin n) ℂ ×
        Matrix.unitaryGroup (Fin n) ℂ × Matrix.unitaryGroup (Fin (n ^ 2)) ℂ),
      IsClosed (SetLike.coe H) ∧
      let left := (MonoidHom.fst _ _).comp H.subtype
      let right := (MonoidHom.snd _ _).comp H.subtype
      let ra := (stdRep n).comp left
      let rb := (stdRep n).comp ((MonoidHom.fst _ _).comp right)
      let rc := (stdRep (n ^ 2)).comp ((MonoidHom.snd _ _).comp right)
      Representation.IsIrreducible ra ∧ Representation.IsIrreducible rb ∧
        Representation.IsIrreducible rc ∧
        ∃ v, v ≠ 0 ∧ ∀ h : H,
          Representation.tprod (Representation.tprod ra rb) rc h v = v := by
  let G := Matrix.unitaryGroup (Fin n) ℂ × Matrix.unitaryGroup (Fin n) ℂ
  have hcompU : CompactSpace (Matrix.unitaryGroup (Fin n) ℂ) :=
    isCompact_unitaryGroup n
  have hcompG : CompactSpace G := @instCompactSpaceProd _ _ _ _ hcompU hcompU
  let eqv : Fin (n ^ 2) ≃ Fin n × Fin n :=
    (finCongr (sq n)).trans finProdFinEquiv.symm
  let B : Fin (n ^ 2) → CMat n n := fun k => Matrix.single (eqv k).1 (eqv k).2 1
  have hBo : ∀ k l, matIP (B k) (B l) = if k = l then 1 else 0 := by
    intro k l
    simp only [B, matIP_eq_sum, Matrix.single_apply, apply_ite star, star_one, star_zero,
      ite_mul, one_mul, zero_mul]
    by_cases hkl : k = l
    · subst hkl
      rw [if_pos rfl, Finset.sum_eq_single (eqv k).1]
      · rw [Finset.sum_eq_single (eqv k).2]
        · simp
        · intro j _ hj; simp [hj.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hi; exact Finset.sum_eq_zero fun j _ => by simp [hi.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hne : eqv k ≠ eqv l := fun h => hkl (eqv.injective h)
      rw [if_neg hkl]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      split_ifs with h1 h2
      · exfalso; apply hne; exact Prod.ext (h1.1.trans h2.1.symm) (h1.2.trans h2.2.symm)
      · rfl
      · rfl
  have hBtop : Submodule.span ℂ (Set.range B) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card (mat_onb_li hBo), Module.finrank_matrix, Fintype.card_fin,
        Fintype.card_fin, Module.finrank_self, mul_one, sq])
  have hirr_fst : IsMatIrred (MonoidHom.fst (Matrix.unitaryGroup (Fin n) ℂ)
      (Matrix.unitaryGroup (Fin n) ℂ)) :=
    ⟨by omega, fun S hS => (isMatIrred_id (by omega)).2 S fun U v hv => hS (U, 1) v hv⟩
  have hirr_snd : IsMatIrred (MonoidHom.snd (Matrix.unitaryGroup (Fin n) ℂ)
      (Matrix.unitaryGroup (Fin n) ℂ)) :=
    ⟨by omega, fun S hS => (isMatIrred_id (by omega)).2 S fun U v hv => hS (1, U) v hv⟩
  refine realize_from_onb (MonoidHom.fst _ _) (MonoidHom.snd _ _) B hBo
    (fun _ _ => by rw [hBtop]; trivial) hirr_fst hirr_snd ⟨by nlinarith, ?_⟩
    (Or.inr ⟨inferInstance, hcompG, continuous_fst, continuous_snd⟩)
  intro S _ hS
  by_cases hbot : S = ⊥
  · exact Or.inl hbot
  · right
    rw [hBtop, Submodule.eq_top_iff']
    obtain ⟨X, hXS, hX0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hex : ∃ i0 j0 : Fin n, X i0 j0 ≠ 0 := by
      by_contra hall
      exact hX0 (Matrix.ext fun i j => not_not.mp fun h => hall ⟨i, j, h⟩)
    rcases hex with ⟨i0, j0, hij0⟩
    -- Project onto the `(i0, j0)` entry using left and right diagonal sign flips
    let Ui := diagUnitary (fun i : Fin n => if i = i0 then (-1 : ℂ) else 1)
      (fun i => by split_ifs <;> norm_num)
    let Uj := diagUnitary (fun j : Fin n => if j = j0 then (-1 : ℂ) else 1)
      (fun j => by split_ifs <;> norm_num)
    let X1 := X - matAct Ui 1 X
    have hX1S : X1 ∈ S := S.sub_mem hXS (hS (Ui, 1) X hXS)
    let X2 := X1 - matAct 1 Uj X1
    have hX2S : X2 ∈ S := S.sub_mem hX1S (hS (1, Uj) X1 hX1S)
    have hX2eq : X2 = (4 * X i0 j0) • Matrix.single i0 j0 (1 : ℂ) := by
      ext i j
      have h1U : ((1 : Matrix.unitaryGroup (Fin n) ℂ) : CMat n n) = 1 := rfl
      simp only [X2, X1, matAct, Ui, Uj, diagUnitary, h1U, Matrix.transpose_one,
        Matrix.mul_one, Matrix.one_mul, Matrix.diagonal_transpose, Matrix.mul_diagonal,
        Matrix.diagonal_mul, Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply,
        smul_eq_mul]
      by_cases hi : i = i0 <;> by_cases hj : j = j0
      · subst hi hj; simp; ring
      · simp [hi, hj, ne_comm.mp hj]
      · simp [hi, ne_comm.mp hi, hj]
      · simp [hi, ne_comm.mp hi, hj, ne_comm.mp hj]
    have hE0 : Matrix.single i0 j0 (1 : ℂ) ∈ S := by
      rw [hX2eq] at hX2S
      have hne : 4 * X i0 j0 ≠ 0 := mul_ne_zero (by norm_num) hij0
      have hsm := S.smul_mem (4 * X i0 j0)⁻¹ hX2S
      rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hsm
    have hEall : ∀ i j : Fin n, Matrix.single i j (1 : ℂ) ∈ S := by
      intro i j
      have h1 := hS (permUnitary (Equiv.swap i0 i), permUnitary (Equiv.swap j0 j)) _ hE0
      have heq : matAct (permUnitary (Equiv.swap i0 i)) (permUnitary (Equiv.swap j0 j))
          (Matrix.single i0 j0 1) = Matrix.single i j 1 := by
        ext p q
        change ∑ b : Fin n, (∑ a : Fin n, (if p = Equiv.swap i0 i a then (1 : ℂ) else 0) *
            Matrix.single i0 j0 (1 : ℂ) a b) * (if q = Equiv.swap j0 j b then 1 else 0) =
          Matrix.single i j (1 : ℂ) p q
        rw [Finset.sum_eq_single j0]
        · rw [Finset.sum_eq_single i0]
          · simp only [Matrix.single_apply, ↓reduceIte, and_self, mul_one, Equiv.swap_apply_left]
            by_cases hp : p = i <;> by_cases hq : q = j
            · subst hp hq; simp
            · simp [hp, hq, ne_comm.mp hq]
            · simp [hp, hq, ne_comm.mp hp]
            · simp [hp, hq, ne_comm.mp hp, ne_comm.mp hq]
          · intro a _ ha
            have ha' : Matrix.single i0 j0 (1 : ℂ) a j0 = 0 :=
              by rw [Matrix.single_apply, if_neg (fun h => ha h.1.symm)]
            rw [ha', mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro b _ hb
          have hz : ∀ a : Fin n, Matrix.single i0 j0 (1 : ℂ) a b = 0 := fun a => by
            rw [Matrix.single_apply, if_neg (fun h => hb h.2.symm)]
          simp [hz]
        · intro h; exact absurd (Finset.mem_univ _) h
      exact heq ▸ h1
    intro Y
    have hY : Y = ∑ i : Fin n, ∑ j : Fin n, Y i j • Matrix.single i j (1 : ℂ) := by
      ext i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by simp [ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hY]
    exact Submodule.sum_mem S fun i _ => Submodule.sum_mem S fun j _ => S.smul_mem _ (hEall i j)

private lemma sl_irred_aux {n : ℕ} (hn : 2 ≤ n) (S : Submodule ℂ (CMat n n))
    (hSle : S ≤ LinearMap.ker (Matrix.traceLinearMap (Fin n) ℂ ℂ))
    (hS : ∀ U : Matrix.unitaryGroup (Fin n) ℂ, ∀ X ∈ S,
      matAct U (mapStarHom n U) X ∈ S) :
    S = ⊥ ∨ S = LinearMap.ker (Matrix.traceLinearMap (Fin n) ℂ ℂ) := by
  let sl : Submodule ℂ (CMat n n) := LinearMap.ker (Matrix.traceLinearMap (Fin n) ℂ ℂ)
  have hact_adj : ∀ U : Matrix.unitaryGroup (Fin n) ℂ, ∀ X : CMat n n,
      matAct U (mapStarHom n U) X = (U : CMat n n) * X * (U : CMat n n)ᴴ := fun U X => by
    ext i j; simp [matAct, mapStarHom, Matrix.mul_apply]
  by_cases hbot : S = ⊥
  · exact Or.inl hbot
  refine Or.inr ?_
  -- First show `S` contains a nonzero off-diagonal `E_{p, q}` (`p ≠ q`)
  obtain ⟨X, hXS, hX0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have hE_from_off : ∀ Y ∈ S, ∀ p q : Fin n, p ≠ q → Y p q ≠ 0 →
      Matrix.single p q (1 : ℂ) ∈ S := by
    intro Y hYS p q hpq hypq
    let Up := diagUnitary (fun r : Fin n => if r = p then Complex.I else 1)
      (fun r => by split_ifs <;> simp)
    let Y1 := Y - matAct Up (mapStarHom n Up) Y
    have hY1S : Y1 ∈ S := S.sub_mem hYS (hS Up Y hYS)
    let Y2' := Y1 - Complex.I • matAct Up (mapStarHom n Up) Y1
    have hY2'S : Y2' ∈ S := S.sub_mem hY1S (S.smul_mem _ (hS Up Y1 hY1S))
    -- Now isolate `s = q` using `Uq = diag(-1 at q, 1 elsewhere)` (since `q ≠ p`)
    let Uq := diagUnitary (fun r : Fin n => if r = q then (-1 : ℂ) else 1)
      (fun r => by split_ifs <;> norm_num)
    let Y3 := Y2' - matAct Uq (mapStarHom n Uq) Y2'
    have hY3S : Y3 ∈ S := S.sub_mem hY2'S (hS Uq Y2' hY2'S)
    have hY3eq : Y3 = ((4 * (1 - Complex.I)) * Y p q) • Matrix.single p q (1 : ℂ) := by
      ext r s
      have hval : ∀ (d : Fin n → ℂ) (hd : ∀ k, star (d k) * d k = 1) (Z : CMat n n),
          matAct (diagUnitary d hd) (mapStarHom n (diagUnitary d hd)) Z r s =
            d r * Z r s * star (d s) := fun d hd Z => by
        rw [hact_adj]
        simp [diagUnitary, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul,
          Matrix.mul_diagonal]
      simp only [Y3, Y2', Y1, Up, Uq, Matrix.sub_apply, Matrix.smul_apply, hval, smul_eq_mul,
        Matrix.single_apply]
      have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_three, Complex.I_mul_I, mul_neg_one]
      have hne_sym : ∀ {x y : Fin n}, x ≠ y → (y = x ↔ False) :=
        fun h => iff_false_intro h.symm
      by_cases hrp : r = p <;> by_cases hsp : s = p <;>
        by_cases hrq : r = q <;> by_cases hsq : s = q
      all_goals try (exfalso; exact hpq (hrp.symm.trans hrq))
      all_goals try (exfalso; exact hpq (hsp.symm.trans hsq))
      all_goals (
        simp only [hrp, hsp, hrq, hsq, and_self, ↓reduceIte]
        try simp only [hpq, hpq.symm, true_and, and_true, and_false, false_and, ↓reduceIte]
        try simp only [hne_sym hrp, false_and, ↓reduceIte]
        try simp only [hne_sym hsq, ↓reduceIte]
        try simp only [star_one]
        try simp only [star_neg]
        try simp only [Complex.star_def, Complex.conj_I]
        try simp only [map_one]
        first | ring1 | (
          ring_nf
          repeat (rw [Complex.I_sq])
          repeat (rw [hI3])
          ring1))
    rw [hY3eq] at hY3S
    have h1I : (1 : ℂ) - Complex.I ≠ 0 := fun h => by
      have := congrArg Complex.re h; norm_num at this
    have hne : 4 * (1 - Complex.I) * Y p q ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) h1I) hypq
    have hsm := S.smul_mem (4 * (1 - Complex.I) * Y p q)⁻¹ hY3S
    rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hsm
  have hex_off : ∃ p q : Fin n, p ≠ q ∧ Matrix.single p q (1 : ℂ) ∈ S := by
    by_cases hoff : ∃ p q : Fin n, p ≠ q ∧ X p q ≠ 0
    · rcases hoff with ⟨p, q, hpq, hne⟩
      exact ⟨p, q, hpq, hE_from_off X hXS p q hpq hne⟩
    · -- `X` is diagonal, traceless, and nonzero: pick `p ≠ q` with `X p p ≠ X q q`,
      -- and apply the `(p, q)` Hadamard unitary rotation to create a nonzero `(p, q)` entry!
      have hdiag : ∀ p q : Fin n, p ≠ q → X p q = 0 :=
        fun p q hpq => not_not.mp fun h => hoff ⟨p, q, hpq, h⟩
      have hneq : ∃ p q : Fin n, p ≠ q ∧ X p p ≠ X q q := by
        by_contra hsame
        let i0 : Fin n := ⟨0, by omega⟩
        have hall : ∀ p : Fin n, X p p = X i0 i0 := fun p => by
          by_cases hp : p = i0
          · rw [hp]
          · exact not_not.mp fun h => hsame ⟨p, i0, hp, h⟩
        have htr : X.trace = 0 := hSle hXS
        simp only [Matrix.trace, Matrix.diag, hall, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_eq_zero, Nat.cast_eq_zero] at htr
        have h0 : X i0 i0 = 0 := htr.resolve_left (by omega)
        apply hX0; ext p q
        by_cases hpq : p = q
        · rw [hpq, hall q, h0]; rfl
        · exact hdiag p q hpq
      rcases hneq with ⟨p, q, hpq, hdiff⟩
      let r2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
      have hr2_sq : r2 * r2 = (2⁻¹ : ℂ) := by
        have : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        simp only [r2, ← mul_inv, ← Complex.ofReal_mul, this, Complex.ofReal_ofNat]
      have hr2_star : star r2 = r2 := by simp [r2]
      let UH : Matrix.unitaryGroup (Fin n) ℂ :=
        ⟨Matrix.of fun i j =>
          if i = p ∧ j = p then r2
          else if i = p ∧ j = q then r2
          else if i = q ∧ j = p then r2
          else if i = q ∧ j = q then -r2
          else if i = j then 1 else 0, by
          refine Matrix.mem_unitaryGroup_iff'.mpr ?_
          ext i j
          simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Matrix.of_apply, Matrix.one_apply]
          have hsum_pq : ∀ f : Fin n → ℂ, (∀ k, k ≠ p → k ≠ q → f k = 0) →
              ∑ k : Fin n, f k = f p + f q := fun f hf => by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩),
              Finset.sum_eq_zero fun k hk => by
                simp only [Finset.mem_erase] at hk; exact hf k hk.2.1 hk.1, add_zero]
          by_cases hip : i = p
          · rw [hsum_pq _ fun k hkp hkq => by simp [hip, hkp, hkq]]
            by_cases hjp : j = p <;> by_cases hjq : j = q
            · exfalso; exact hpq (hjp.symm.trans hjq)
            · simp [hip, hjp, hpq, hpq.symm, hr2_star, hr2_sq]; norm_num
            · simp [hip, hjq, hpq, hpq.symm, hr2_star]
            · simp [hip, hjp, hjq, hpq, hpq.symm, ne_comm.mp hjp, ne_comm.mp hjq]
          · by_cases hiq : i = q
            · rw [hsum_pq _ fun k hkp hkq => by simp [hiq, hkp, hkq]]
              by_cases hjp : j = p <;> by_cases hjq : j = q
              · exfalso; exact hpq (hjp.symm.trans hjq)
              · simp [hiq, hjp, hpq, hpq.symm, hr2_star]
              · simp [hiq, hjq, hpq.symm, hr2_star, hr2_sq]; norm_num
              · simp [hiq, hjp, hjq, hpq, hpq.symm, ne_comm.mp hjp, ne_comm.mp hjq]
            · have hsingle : ∀ k, k ≠ i →
                  star (if k = p ∧ i = p then r2 else if k = p ∧ i = q then r2
                    else if k = q ∧ i = p then r2 else if k = q ∧ i = q then -r2
                    else if k = i then (1 : ℂ) else 0) = 0 := fun k hki => by
                simp [hip, hiq, hki]
              rw [Finset.sum_eq_single i (fun k _ hki => by rw [hsingle k hki, zero_mul])
                (fun h => absurd (Finset.mem_univ i) h)]
              by_cases hij : i = j
              · subst hij; simp [hip, hiq]
              · simp [hip, hiq, hij]⟩
      let Y := matAct UH (mapStarHom n UH) X
      have hYS : Y ∈ S := hS UH X hXS
      have hYpq : Y p q = (2⁻¹ : ℂ) * (X p p - X q q) := by
        change matAct UH (mapStarHom n UH) X p q = _
        rw [hact_adj]
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
        have h1 : ∀ a : Fin n, (∑ b : Fin n, (UH : CMat n n) p b * X b a) =
            (UH : CMat n n) p a * X a a := fun a =>
          Finset.sum_eq_single a (fun b _ hba => by rw [hdiag b a hba, mul_zero])
            (fun h => absurd (Finset.mem_univ a) h)
        simp only [h1]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩),
          Finset.sum_eq_zero fun k hk => by
            simp only [Finset.mem_erase] at hk
            simp [UH, Matrix.of_apply, hk.2.1, hk.1, ne_comm.mp hk.2.1, ne_comm.mp hk.1],
          add_zero]
        have hUpp : (UH : CMat n n) p p = r2 := by simp [UH]
        have hUpq : (UH : CMat n n) p q = r2 := by simp [UH]
        have hUqp : (UH : CMat n n) q p = r2 := by simp [UH]
        have hUqq : (UH : CMat n n) q q = -r2 := by
          simp only [UH, Matrix.of_apply, hpq.symm, and_self, and_false, false_and, ↓reduceIte]
        simp only [hUpp, hUpq, hUqp, hUqq, star_neg, hr2_star]
        linear_combination (X p p - X q q) * hr2_sq
      refine ⟨p, q, hpq, hE_from_off Y hYS p q hpq ?_⟩
      rw [hYpq]
      exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr hdiff)
  rcases hex_off with ⟨p0, q0, hp0q0, hEpq⟩
  -- Permute `(p0, q0)` to any `(p, q)` with `p ≠ q`
  have hall_off : ∀ p q : Fin n, p ≠ q → Matrix.single p q (1 : ℂ) ∈ S := by
    intro p q hpq
    -- Build a permutation `σ` with `σ p0 = p` and `σ q0 = q`
    let σ1 := Equiv.swap p0 p
    let σ : Equiv.Perm (Fin n) := σ1.trans (Equiv.swap (σ1 q0) q)
    have hσp : σ p0 = p := by
      change Equiv.swap (σ1 q0) q (σ1 p0) = p
      have h1 : σ1 p0 = p := Equiv.swap_apply_left p0 p
      have h2 : p ≠ σ1 q0 := fun h => hp0q0 (σ1.injective (h1.trans h))
      rw [h1, Equiv.swap_apply_of_ne_of_ne h2 hpq]
    have hσq : σ q0 = q := by simp [σ]
    have h1 := hS (permUnitary σ) _ hEpq
    have heq : matAct (permUnitary σ) (mapStarHom n (permUnitary σ))
        (Matrix.single p0 q0 1) = Matrix.single p q 1 := by
      rw [hact_adj]
      ext i j
      simp only [permUnitary, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.single_apply]
      rw [Finset.sum_eq_single q0 (fun b _ hb => by
          have hz : ∀ a : Fin n, (if p0 = a ∧ q0 = b then (1 : ℂ) else 0) = 0 :=
            fun a => if_neg (fun h => hb h.2.symm)
          simp [hz])
        (fun h => absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single p0 (fun a _ ha => by
          simp [ne_comm.mp ha])
          (fun h => absurd (Finset.mem_univ _) h)]
      rw [← hσp, ← hσq]
      by_cases hi : i = σ p0 <;> by_cases hj : j = σ q0
      · simp [hi, hj]
      · simp [hi, hj, ne_comm.mp hj]
      · simp [hi, hj, ne_comm.mp hi]
      · simp [hi, hj, ne_comm.mp hi, ne_comm.mp hj]
    rwa [heq] at h1
  -- Obtain `E_{p, p} - E_{q, q}` by rotating `E_{p, q} + E_{q, p}` via the Hadamard `UH`
  have hall_diag : ∀ p q : Fin n, p ≠ q →
      Matrix.single p p (1 : ℂ) - Matrix.single q q (1 : ℂ) ∈ S := by
    intro p q hpq
    let r2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    have hr2_sq : r2 * r2 = (2⁻¹ : ℂ) := by
      have : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      simp only [r2, ← mul_inv, ← Complex.ofReal_mul, this, Complex.ofReal_ofNat]
    have hr2_star : star r2 = r2 := by simp [r2]
    let UH : Matrix.unitaryGroup (Fin n) ℂ :=
      ⟨Matrix.of fun i j =>
        if i = p ∧ j = p then r2 else if i = p ∧ j = q then r2
        else if i = q ∧ j = p then r2 else if i = q ∧ j = q then -r2
        else if i = j then 1 else 0, by
        refine Matrix.mem_unitaryGroup_iff'.mpr ?_
        ext i j
        simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.of_apply, Matrix.one_apply]
        have hsum_pq : ∀ f : Fin n → ℂ, (∀ k, k ≠ p → k ≠ q → f k = 0) →
            ∑ k : Fin n, f k = f p + f q := fun f hf => by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩),
            Finset.sum_eq_zero fun k hk => by
              simp only [Finset.mem_erase] at hk; exact hf k hk.2.1 hk.1, add_zero]
        by_cases hip : i = p
        · rw [hsum_pq _ fun k hkp hkq => by simp [hip, hkp, hkq]]
          by_cases hjp : j = p <;> by_cases hjq : j = q
          · exfalso; exact hpq (hjp.symm.trans hjq)
          · simp [hip, hjp, hpq, hpq.symm, hr2_star, hr2_sq]; norm_num
          · simp [hip, hjq, hpq, hpq.symm, hr2_star]
          · simp [hip, hjp, hjq, hpq, hpq.symm, ne_comm.mp hjp, ne_comm.mp hjq]
        · by_cases hiq : i = q
          · rw [hsum_pq _ fun k hkp hkq => by simp [hiq, hkp, hkq]]
            by_cases hjp : j = p <;> by_cases hjq : j = q
            · exfalso; exact hpq (hjp.symm.trans hjq)
            · simp [hiq, hjp, hpq, hpq.symm, hr2_star]
            · simp [hiq, hjq, hpq.symm, hr2_star, hr2_sq]; norm_num
            · simp [hiq, hjp, hjq, hpq, hpq.symm, ne_comm.mp hjp, ne_comm.mp hjq]
          · rw [Finset.sum_eq_single i (fun k _ hki => by simp [hip, hiq, hki])
              (fun h => absurd (Finset.mem_univ i) h)]
            by_cases hij : i = j
            · rw [← hij]; simp [hip, hiq]
            · simp [hip, hiq, hij]⟩
    let Z := Matrix.single p q (1 : ℂ) + Matrix.single q p (1 : ℂ)
    have hZS : Z ∈ S := S.add_mem (hall_off p q hpq) (hall_off q p hpq.symm)
    have h1 := hS UH Z hZS
    have heq : matAct UH (mapStarHom n UH) Z =
        Matrix.single p p (1 : ℂ) - Matrix.single q q (1 : ℂ) := by
      rw [hact_adj]
      ext i j
      have hsum_pq : ∀ f : Fin n → ℂ, (∀ k, k ≠ p → k ≠ q → f k = 0) →
          ∑ k : Fin n, f k = f p + f q := fun f hf => by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩),
          Finset.sum_eq_zero fun k hk => by
            simp only [Finset.mem_erase] at hk; exact hf k hk.2.1 hk.1, add_zero]
      simp only [Z, Matrix.mul_apply, Matrix.add_apply, Matrix.single_apply,
        Matrix.conjTranspose_apply, Matrix.sub_apply]
      rw [hsum_pq _ fun k hkp hkq => by
        rw [hsum_pq _ fun l hlp hlq => by simp [ne_comm.mp hlp, ne_comm.mp hlq]]
        simp [ne_comm.mp hkp, ne_comm.mp hkq]]
      rw [hsum_pq _ fun l hlp hlq => by simp [ne_comm.mp hlp, ne_comm.mp hlq],
        hsum_pq _ fun l hlp hlq => by simp [ne_comm.mp hlp, ne_comm.mp hlq]]
      by_cases hip : i = p <;> by_cases hiq : i = q <;>
        by_cases hjp : j = p <;> by_cases hjq : j = q
      all_goals try (exfalso; exact hpq (hip.symm.trans hiq))
      all_goals try (exfalso; exact hpq (hjp.symm.trans hjq))
      · rw [hip, hjp]; simp [UH, Matrix.of_apply, hpq, hpq.symm, hr2_star]
        linear_combination 2 * hr2_sq
      · rw [hip, hjq]; simp [UH, Matrix.of_apply, hpq, hpq.symm, hr2_star]
      · rw [hip]; simp [UH, Matrix.of_apply, hjp, hjq, ne_comm.mp hjp, ne_comm.mp hjq, hpq,
          hpq.symm]
      · rw [hiq, hjp]; simp [UH, Matrix.of_apply, hpq, hpq.symm, hr2_star]
      · rw [hiq, hjq]; simp [UH, Matrix.of_apply, hpq, hpq.symm, hr2_star]
        linear_combination -2 * hr2_sq
      · rw [hiq]; simp [UH, Matrix.of_apply, hjp, hjq, ne_comm.mp hjp, ne_comm.mp hjq, hpq,
          hpq.symm]
      · rw [hjp]; simp [UH, Matrix.of_apply, hip, hiq, ne_comm.mp hip, ne_comm.mp hiq, hpq,
          hpq.symm, hr2_star]
      · rw [hjq]; simp [UH, Matrix.of_apply, hip, hiq, ne_comm.mp hip, ne_comm.mp hiq, hpq,
          hpq.symm, hr2_star]
      · simp [UH, Matrix.of_apply, hip, hiq, hjp, hjq, ne_comm.mp hip, ne_comm.mp hiq,
          ne_comm.mp hjp, ne_comm.mp hjq]
    rwa [heq] at h1
  refine le_antisymm hSle ?_
  intro Y hY
  have htr : ∑ i : Fin n, Y i i = 0 := hY
  let i0 : Fin n := ⟨0, by omega⟩
  have hYeq : Y =
      (∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else Y i j • Matrix.single i j (1 : ℂ)) +
      (∑ i : Fin n, if i = i0 then 0
        else Y i i • (Matrix.single i i (1 : ℂ) - Matrix.single i0 i0 (1 : ℂ))) := by
    ext p q
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.single_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, apply_ite (fun M : CMat n n => M p q)]
    by_cases hpq : p = q
    · subst hpq
      have hoff0 : (∑ i : Fin n, ∑ j : Fin n,
          if i = j then (0 : ℂ) else Y i j * if i = p ∧ j = p then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
          split_ifs with h1 h2
          · rfl
          · exfalso; exact h1 (h2.1.trans h2.2.symm)
          · simp
      rw [hoff0, zero_add]
      by_cases hp0 : p = i0
      · rw [hp0]
        have h1 : (∑ i : Fin n, if i = i0 then (0 : ℂ) else
            Y i i * ((if i = i0 ∧ i = i0 then 1 else 0) - (if i0 = i0 ∧ i0 = i0 then 1 else 0))) =
            -(∑ i ∈ Finset.univ.erase i0, Y i i) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
          simp only [↓reduceIte, zero_add, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hip : i ≠ i0 := (Finset.mem_erase.mp hi).1
          simp [hip]
        rw [h1]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)] at htr
        linear_combination htr
      · rw [Finset.sum_eq_single p (fun i _ hip => by
          by_cases h : i = i0
          · simp [h]
          · simp [h, hip, ne_comm.mp hp0]) (fun h => absurd (Finset.mem_univ p) h)]
        simp [hp0, ne_comm.mp hp0]
    · have hdiag0 : (∑ i : Fin n, if i = i0 then (0 : ℂ) else
          Y i i * ((if i = p ∧ i = q then 1 else 0) -
            (if i0 = p ∧ i0 = q then 1 else 0))) = 0 :=
        Finset.sum_eq_zero fun i _ => by
          by_cases h1 : i = i0
          · simp [h1]
          · have h2 : ¬ (i = p ∧ i = q) := fun h => hpq (h.1.symm.trans h.2)
            have h3 : ¬ (i0 = p ∧ i0 = q) := fun h => hpq (h.1.symm.trans h.2)
            simp [h1, h2, h3]
      rw [hdiag0, add_zero, Finset.sum_eq_single p
        (fun i _ hip => Finset.sum_eq_zero fun j _ => by
          by_cases hij : i = j <;> simp [hij, hip])
        (fun h => absurd (Finset.mem_univ p) h),
        Finset.sum_eq_single q (fun j _ hjq => by
          by_cases hpj : p = j <;> simp [hpj, hjq])
        (fun h => absurd (Finset.mem_univ q) h)]
      simp [hpq]
  rw [hYeq]
  refine S.add_mem (Submodule.sum_mem S fun i _ => Submodule.sum_mem S fun j _ => ?_)
    (Submodule.sum_mem S fun i _ => ?_)
  · split_ifs with h
    · exact S.zero_mem
    · exact S.smul_mem _ (hall_off i j h)
  · split_ifs with h
    · exact S.zero_mem
    · exact S.smul_mem _ (hall_diag i i0 h)

private lemma isMatIrred_mapStar {n : ℕ} (hn : 0 < n) : IsMatIrred (mapStarHom n) := by
  have h := isMatIrred_conj (isMatIrred_id hn)
  exact ⟨hn, fun S hS => h.2 S fun U v hv => hS U v hv⟩

private lemma continuous_mapStarHom (n : ℕ) : Continuous (mapStarHom n) := by
  refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
  have hc1 : Continuous (fun M : CMat n n => M i j) :=
    (continuous_apply j).comp (continuous_apply i)
  exact continuous_star.comp (hc1.comp continuous_subtype_val)

private lemma realize_from_unitary_onb {n c : ℕ}
    (ρb : Matrix.unitaryGroup (Fin n) ℂ →* Matrix.unitaryGroup (Fin n) ℂ)
    (hb : IsMatIrred ρb) (hcb : Continuous ρb) (hn : 0 < n) (hc0 : 0 < c)
    (B : Fin c → CMat n n) (hBo : ∀ k l, matIP (B k) (B l) = if k = l then 1 else 0)
    (hBinv : ∀ U : Matrix.unitaryGroup (Fin n) ℂ, ∀ k : Fin c,
      matAct U (ρb U) (B k) ∈ Submodule.span ℂ (Set.range B))
    (hc : ∀ S : Submodule ℂ (CMat n n), S ≤ Submodule.span ℂ (Set.range B) →
      (∀ U : Matrix.unitaryGroup (Fin n) ℂ, ∀ X ∈ S, matAct U (ρb U) X ∈ S) →
      S = ⊥ ∨ S = Submodule.span ℂ (Set.range B)) :
    ∃ H : Subgroup (Matrix.unitaryGroup (Fin n) ℂ ×
        Matrix.unitaryGroup (Fin n) ℂ × Matrix.unitaryGroup (Fin c) ℂ),
      IsClosed (SetLike.coe H) ∧
      let left := (MonoidHom.fst _ _).comp H.subtype
      let right := (MonoidHom.snd _ _).comp H.subtype
      let ra := (stdRep n).comp left
      let rb := (stdRep n).comp ((MonoidHom.fst _ _).comp right)
      let rc := (stdRep c).comp ((MonoidHom.snd _ _).comp right)
      Representation.IsIrreducible ra ∧ Representation.IsIrreducible rb ∧
        Representation.IsIrreducible rc ∧
        ∃ v, v ≠ 0 ∧ ∀ h : H,
          Representation.tprod (Representation.tprod ra rb) rc h v = v := by
  exact realize_from_onb (MonoidHom.id (Matrix.unitaryGroup (Fin n) ℂ)) ρb B hBo hBinv
    (isMatIrred_id hn) hb ⟨hc0, hc⟩
    (Or.inr ⟨inferInstance, isCompact_unitaryGroup n, continuous_id, hcb⟩)

/-- Codimension-one realization: `(n, n, n^2 - 1)` is realizable for all `n >= 2` via `U(n)`. -/
private lemma realize_codim_one_aux (n : ℕ) (hn : 2 ≤ n) :
    ∃ H : Subgroup (Matrix.unitaryGroup (Fin n) ℂ ×
        Matrix.unitaryGroup (Fin n) ℂ × Matrix.unitaryGroup (Fin (n ^ 2 - 1)) ℂ),
      IsClosed (SetLike.coe H) ∧
      let left := (MonoidHom.fst _ _).comp H.subtype
      let right := (MonoidHom.snd _ _).comp H.subtype
      let ra := (stdRep n).comp left
      let rb := (stdRep n).comp ((MonoidHom.fst _ _).comp right)
      let rc := (stdRep (n ^ 2 - 1)).comp ((MonoidHom.snd _ _).comp right)
      Representation.IsIrreducible ra ∧ Representation.IsIrreducible rb ∧
        Representation.IsIrreducible rc ∧
        ∃ v, v ≠ 0 ∧ ∀ h : H,
          Representation.tprod (Representation.tprod ra rb) rc h v = v := by
  let sl : Submodule ℂ (CMat n n) :=
    LinearMap.ker (Matrix.traceLinearMap (Fin n) ℂ ℂ)
  have hsl_dim : Module.finrank ℂ sl = n ^ 2 - 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.traceLinearMap (Fin n) ℂ ℂ)
    have hsurj : LinearMap.range (Matrix.traceLinearMap (Fin n) ℂ ℂ) = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro c
      let i0 : Fin n := ⟨0, by omega⟩
      refine ⟨c • Matrix.single i0 i0 1, ?_⟩
      simp [Matrix.traceLinearMap, Matrix.trace]
    rw [hsurj, finrank_top, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self,
      mul_one, ← sq] at h1
    change 1 + Module.finrank ℂ sl = n ^ 2 at h1
    omega
  obtain ⟨B, hBsl, hBo⟩ := exists_mat_onb (n ^ 2 - 1) sl hsl_dim
  have hBspan : Submodule.span ℂ (Set.range B) = sl :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr fun _ ⟨k, hk⟩ => hk ▸ hBsl k)
      (by rw [finrank_span_eq_card (mat_onb_li hBo), Fintype.card_fin, hsl_dim])
  have hsl_inv : ∀ U : Matrix.unitaryGroup (Fin n) ℂ, ∀ X ∈ sl,
      matAct U (mapStarHom n U) X ∈ sl := fun U X hX => by
    change ((U : CMat n n) * X * (U : CMat n n)ᴴ).trace = 0
    rw [Matrix.trace_mul_cycle, unitary_conj_mul U, one_mul]
    exact hX
  have hc_pos : 0 < n ^ 2 - 1 := by
    have h4 : 4 ≤ n ^ 2 := by nlinarith
    omega
  exact realize_from_unitary_onb (mapStarHom n) (isMatIrred_mapStar (by omega))
    (continuous_mapStarHom n) (by omega) hc_pos B hBo
    (fun U k => hBspan.symm ▸ hsl_inv U (B k) (hBsl k))
    (fun S hSle hS =>
      (sl_irred_aux hn S (by rwa [hBspan] at hSle) hS).imp_right fun h => h.trans hBspan.symm)

/-- Helper: build a finite-group realization directly from finitely many generator pairs in
`U(a) × U(b)` preserving an orthonormal system `B : Fin c → CMat a b`. -/
private lemma realize_from_gens {m a b c : ℕ}
    (ga : Fin m → Matrix.unitaryGroup (Fin a) ℂ)
    (gb : Fin m → Matrix.unitaryGroup (Fin b) ℂ)
    (hfin : (SetLike.coe (Subgroup.closure (Set.range fun t : Fin m => (ga t, gb t)))).Finite)
    (B : Fin c → CMat a b)
    (hBo : ∀ k l, matIP (B k) (B l) = if k = l then 1 else 0)
    (hBgen : ∀ t : Fin m, ∀ k : Fin c,
      matAct (ga t) (gb t) (B k) ∈ Submodule.span ℂ (Set.range B))
    (ha : 0 < a ∧ ∀ S : Submodule ℂ (CVec a),
      (∀ t : Fin m, ∀ v ∈ S, (ga t : CMat a a) *ᵥ v ∈ S) → S = ⊥ ∨ S = ⊤)
    (hb : 0 < b ∧ ∀ S : Submodule ℂ (CVec b),
      (∀ t : Fin m, ∀ v ∈ S, (gb t : CMat b b) *ᵥ v ∈ S) → S = ⊥ ∨ S = ⊤)
    (hc : 0 < c ∧ ∀ S : Submodule ℂ (CMat a b), S ≤ Submodule.span ℂ (Set.range B) →
      (∀ t : Fin m, ∀ X ∈ S, matAct (ga t) (gb t) X ∈ S) →
      S = ⊥ ∨ S = Submodule.span ℂ (Set.range B)) :
    ∃ H : Subgroup (Matrix.unitaryGroup (Fin a) ℂ ×
        Matrix.unitaryGroup (Fin b) ℂ × Matrix.unitaryGroup (Fin c) ℂ),
      IsClosed (SetLike.coe H) ∧
      let left := (MonoidHom.fst _ _).comp H.subtype
      let right := (MonoidHom.snd _ _).comp H.subtype
      let ra := (stdRep a).comp left
      let rb := (stdRep b).comp ((MonoidHom.fst _ _).comp right)
      let rc := (stdRep c).comp ((MonoidHom.snd _ _).comp right)
      Representation.IsIrreducible ra ∧ Representation.IsIrreducible rb ∧
        Representation.IsIrreducible rc ∧
        ∃ v, v ≠ 0 ∧ ∀ h : H,
          Representation.tprod (Representation.tprod ra rb) rc h v = v := by
  let G := Subgroup.closure (Set.range fun t : Fin m => (ga t, gb t))
  let W := Submodule.span ℂ (Set.range B)
  have hWdim : Module.finrank ℂ W = c := by
    rw [finrank_span_eq_card (mat_onb_li hBo), Fintype.card_fin]
  have hW_sub : ∀ p : Matrix.unitaryGroup (Fin a) ℂ × Matrix.unitaryGroup (Fin b) ℂ,
      (∀ k, matAct p.1 p.2 (B k) ∈ W) → ∀ X ∈ W, matAct p.1 p.2 X ∈ W := by
    intro p hp X hX
    refine Submodule.span_induction ?_ (by simp [matAct])
      (fun P Q _ _ hP hQ => by
        simp only [matAct, Matrix.mul_add, Matrix.add_mul]; exact W.add_mem hP hQ)
      (fun r P _ hP => by
        simp only [matAct, Matrix.mul_smul, Matrix.smul_mul]; exact W.smul_mem r hP)
      hX
    rintro _ ⟨k, rfl⟩; exact hp k
  have hWinv : ∀ g : G, ∀ k : Fin c, matAct g.1.1 g.1.2 (B k) ∈ W := by
    rintro ⟨p, hp⟩
    refine Subgroup.closure_induction (by rintro _ ⟨t, rfl⟩ k; exact hBgen t k)
      (fun k => by
        have h1 : matAct (1 : Matrix.unitaryGroup (Fin a) ℂ)
            (1 : Matrix.unitaryGroup (Fin b) ℂ) (B k) = B k := by
          change (1 : CMat a a) * B k * (1 : CMat b b)ᵀ = B k; simp
        exact h1.symm ▸ Submodule.subset_span ⟨k, rfl⟩)
      (fun p1 p2 _ _ h1 h2 k => by
        have : matAct (p1 * p2).1 (p1 * p2).2 (B k) =
            matAct p1.1 p1.2 (matAct p2.1 p2.2 (B k)) := by
          simp [matAct, Matrix.transpose_mul, Matrix.mul_assoc]
        rw [this]; exact hW_sub p1 h1 _ (h2 k))
      (fun p _ hp => by
        -- `matAct p.1 p.2` restricts to an injective hence surjective endomorphism of `W`
        let f : Module.End ℂ W :=
          { toFun := fun X => ⟨matAct p.1 p.2 X.1, hW_sub p hp X.1 X.2⟩
            map_add' := fun X Y =>
              Subtype.ext (by simp [matAct, Matrix.mul_add, Matrix.add_mul])
            map_smul' := fun r X =>
              Subtype.ext (by simp [matAct, Matrix.mul_smul, Matrix.smul_mul]) }
        have hfinj : Function.Injective f := fun X Y h => Subtype.ext <| sub_eq_zero.mp <|
          matIP_self_eq_zero.mp <| by
            have h1 := matIP_matAct p.1 p.2 (X.1 - Y.1) (X.1 - Y.1)
            have h2 : matAct p.1 p.2 (X.1 - Y.1) = 0 := by
              have := congrArg Subtype.val h
              simpa [f, matAct, Matrix.mul_sub, Matrix.sub_mul, sub_eq_zero] using this
            rw [h2, matIP_zero_left] at h1; exact h1.symm
        have hfsurj : Function.Surjective f := LinearMap.injective_iff_surjective.mp hfinj
        intro k
        obtain ⟨X, hX⟩ := hfsurj ⟨B k, Submodule.subset_span ⟨k, rfl⟩⟩
        have hcan : matAct p⁻¹.1 p⁻¹.2 (matAct p.1 p.2 X.1) = X.1 := by
          have h1 : ((p.1⁻¹ : Matrix.unitaryGroup (Fin a) ℂ) : CMat a a) *
              (p.1 : CMat a a) = 1 := congrArg Subtype.val (inv_mul_cancel p.1)
          have h2 : (p.2 : CMat b b)ᵀ *
              ((p.2⁻¹ : Matrix.unitaryGroup (Fin b) ℂ) : CMat b b)ᵀ = 1 := by
            rw [← Matrix.transpose_mul,
              show ((p.2⁻¹ : Matrix.unitaryGroup (Fin b) ℂ) : CMat b b) * (p.2 : CMat b b) = 1
                from congrArg Subtype.val (inv_mul_cancel p.2),
              Matrix.transpose_one]
          change ((p.1⁻¹ : Matrix.unitaryGroup (Fin a) ℂ) : CMat a a) *
              ((p.1 : CMat a a) * X.1 * (p.2 : CMat b b)ᵀ) *
              ((p.2⁻¹ : Matrix.unitaryGroup (Fin b) ℂ) : CMat b b)ᵀ = X.1
          calc _ = (((p.1⁻¹ : Matrix.unitaryGroup (Fin a) ℂ) : CMat a a) * (p.1 : CMat a a)) *
                  X.1 * ((p.2 : CMat b b)ᵀ *
                  ((p.2⁻¹ : Matrix.unitaryGroup (Fin b) ℂ) : CMat b b)ᵀ) := by
                simp only [Matrix.mul_assoc]
            _ = X.1 := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
        have hBk : matAct p.1 p.2 X.1 = B k := congrArg Subtype.val hX
        rw [← hBk, hcan]; exact X.2) hp
  have hGfin : Finite G := Set.finite_coe_iff.mpr hfin
  exact realize_from_onb ((MonoidHom.fst _ _).comp G.subtype)
    ((MonoidHom.snd _ _).comp G.subtype) B hBo hWinv
    ⟨ha.1, fun S hS => ha.2 S fun t v hv => hS ⟨_, Subgroup.subset_closure ⟨t, rfl⟩⟩ v hv⟩
    ⟨hb.1, fun S hS => hb.2 S fun t v hv => hS ⟨_, Subgroup.subset_closure ⟨t, rfl⟩⟩ v hv⟩
    ⟨hc.1, fun S hSle hS =>
      hc.2 S hSle fun t X hX => hS ⟨_, Subgroup.subset_closure ⟨t, rfl⟩⟩ X hX⟩
    (Or.inl hGfin)

/-- Sharpness at `n = 2`: `(2, 2, 2)` is realizable via the dihedral group `S_3 <= U(2)`. -/
private lemma realize_2_2_2 :
    ∃ H : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ ×
        Matrix.unitaryGroup (Fin 2) ℂ × Matrix.unitaryGroup (Fin 2) ℂ),
      IsClosed (SetLike.coe H) ∧
      let left := (MonoidHom.fst _ _).comp H.subtype
      let right := (MonoidHom.snd _ _).comp H.subtype
      let ra := (stdRep 2).comp left
      let rb := (stdRep 2).comp ((MonoidHom.fst _ _).comp right)
      let rc := (stdRep 2).comp ((MonoidHom.snd _ _).comp right)
      Representation.IsIrreducible ra ∧ Representation.IsIrreducible rb ∧
        Representation.IsIrreducible rc ∧
        ∃ v, v ≠ 0 ∧ ∀ h : H,
          Representation.tprod (Representation.tprod ra rb) rc h v = v := by
  -- Use `S_3` generated by `g0 = diag(ω, ω^2)` (`ω = exp(2πi/3)`) and `g1 = swap(0, 1)`
  let ω : ℂ := (-1 + Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)) / 2
  have hs3 : (((Real.sqrt 3 : ℝ) : ℂ)) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]; norm_num
  have hω_star : star ω = ω ^ 2 := by
    simp only [ω, Complex.star_def, map_div₀, map_add, map_neg, map_one, map_mul, Complex.conj_I,
      Complex.conj_ofReal, map_ofNat]
    ring_nf; rw [hs3, Complex.I_sq]; ring
  have hω3 : ω ^ 3 = 1 := by
    have : ω ^ 3 - 1 = (ω - 1) * (ω ^ 2 + ω + 1) := by ring
    have h2 : ω ^ 2 + ω + 1 = 0 := by simp only [ω]; ring_nf; rw [hs3, Complex.I_sq]; ring
    linear_combination (ω - 1) * h2
  have hω_norm : star ω * ω = 1 := by rw [hω_star, ← pow_succ, hω3]
  have hω4 : ω ^ 4 = ω := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, pow_add, hω3, one_mul, pow_one]
  have hω2_norm : star (ω ^ 2) * ω ^ 2 = 1 := by
    rw [star_pow, hω_star, ← pow_mul, show 2 * 2 = 4 from rfl, hω4, ← pow_succ', hω3]
  have hω_ne : ω ≠ ω ^ 2 := by
    intro h
    have : (ω - ω ^ 2) * (-Complex.I) = ((Real.sqrt 3 : ℝ) : ℂ) := by
      have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
      simp only [ω]; ring_nf; rw [hs3]; simp only [Complex.I_sq, hI3]; ring
    rw [sub_eq_zero.mpr h, zero_mul] at this
    have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    exact ne_of_gt hpos (Complex.ofReal_eq_zero.mp this.symm)
  let g0 : Matrix.unitaryGroup (Fin 2) ℂ :=
    diagUnitary ![ω, ω ^ 2] (fun i => by fin_cases i; exacts [hω_norm, hω2_norm])
  let g1 : Matrix.unitaryGroup (Fin 2) ℂ := permUnitary (Equiv.swap 0 1)
  -- `⟨g0, g1⟩` has order 6: every element is `g0^k` or `g0^k * g1` (`k ∈ Fin 3`)
  have hω6 : (ω ^ 2) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hω3, one_pow]
  have hg03 : g0 ^ 3 = 1 := Subtype.ext (by
    change (g0 : CMat 2 2) ^ 3 = 1
    rw [pow_three]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [g0, diagUnitary, Matrix.diagonal_mul_diagonal, ← pow_three, hω3, hω6])
  have hg12 : g1 * g1 = 1 := Subtype.ext (by
    change (g1 : CMat 2 2) * (g1 : CMat 2 2) = 1
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [g1, permUnitary, Matrix.mul_apply])
  have hrel : g1 * g0 = g0 ^ 2 * g1 := Subtype.ext (by
    change (g1 : CMat 2 2) * (g0 : CMat 2 2) = (g0 : CMat 2 2) ^ 2 * (g1 : CMat 2 2)
    rw [sq]
    have hω22 : ω ^ 2 * ω ^ 2 = ω := by
      calc ω ^ 2 * ω ^ 2 = ω ^ 4 := by ring
        _ = ω := hω4
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [g0, g1, diagUnitary, permUnitary, Matrix.mul_apply, Matrix.diagonal_apply,
         Matrix.of_apply, Fin.sum_univ_two]
       norm_num [Equiv.swap_apply_left, Equiv.swap_apply_right, hω22]
       try rw [sq]))
  let S6 : Set (Matrix.unitaryGroup (Fin 2) ℂ × Matrix.unitaryGroup (Fin 2) ℂ) :=
    (Set.range fun p : Fin 3 × Bool =>
      let u := g0 ^ p.1.val * if p.2 then g1 else 1
      (u, u))
  have hS6_fin : S6.Finite := Set.finite_range _
  have hfin :
      (SetLike.coe (Subgroup.closure
        (Set.range (![(g0, g0), (g1, g1)] : Fin 2 → _)))).Finite := by
    have hmul0 : ∀ x ∈ S6, x * (g0, g0) ∈ S6 := by
      rintro _ ⟨⟨k, b⟩, rfl⟩
      cases b
      · refine ⟨⟨⟨(k.val + 1) % 3, Nat.mod_lt _ (by norm_num)⟩, false⟩, ?_⟩
        have hk : g0 ^ k.val * g0 = g0 ^ ((k.val + 1) % 3) := by
          fin_cases k
          · simp
          · simp [sq]
          · simpa [pow_succ] using hg03
        simp [hk]
      · refine ⟨⟨⟨(k.val + 2) % 3, Nat.mod_lt _ (by norm_num)⟩, true⟩, ?_⟩
        have hk : g0 ^ k.val * g1 * g0 = g0 ^ ((k.val + 2) % 3) * g1 := by
          rw [mul_assoc, hrel, ← mul_assoc, ← pow_add]
          fin_cases k
          · rfl
          · change g0 ^ 3 * g1 = g0 ^ 0 * g1; rw [hg03, pow_zero]
          · change g0 ^ 4 * g1 = g0 ^ 1 * g1; rw [pow_succ, hg03, one_mul, pow_one]
        simp [hk]
    have hmul1 : ∀ x ∈ S6, x * (g1, g1) ∈ S6 := by
      rintro _ ⟨⟨k, b⟩, rfl⟩
      cases b
      · exact ⟨⟨k, true⟩, by simp⟩
      · exact ⟨⟨k, false⟩, by simp [mul_assoc, hg12]⟩
    have hg0inv : (g0, g0)⁻¹ = (g0, g0) * (g0, g0) := inv_eq_of_mul_eq_one_right (by
      have : g0 * (g0 * g0) = 1 := by
        calc g0 * (g0 * g0) = g0 ^ 3 := by simp [pow_succ, mul_assoc]
          _ = 1 := hg03
      exact Prod.ext this this)
    have hg1inv : (g1, g1)⁻¹ = (g1, g1) := inv_eq_of_mul_eq_one_right (Prod.ext hg12 hg12)
    let K6 : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ × Matrix.unitaryGroup (Fin 2) ℂ) :=
      { carrier := {z | (∀ x ∈ S6, x * z ∈ S6) ∧ (∀ x ∈ S6, x * z⁻¹ ∈ S6)}
        one_mem' := ⟨fun x hx => by simpa using hx, fun x hx => by simpa using hx⟩
        mul_mem' := fun {u v} hu hv =>
          ⟨fun x hx => by rw [← mul_assoc]; exact hv.1 _ (hu.1 x hx),
           fun x hx => by rw [mul_inv_rev, ← mul_assoc]; exact hu.2 _ (hv.2 x hx)⟩
        inv_mem' := fun {u} hu => ⟨hu.2, fun x hx => by rw [inv_inv]; exact hu.1 x hx⟩ }
    have hle : Subgroup.closure (Set.range (![(g0, g0), (g1, g1)] : Fin 2 → _)) ≤ K6 := by
      rw [Subgroup.closure_le]
      rintro _ ⟨t, rfl⟩; fin_cases t
      · exact ⟨hmul0, fun x hx => by
          change x * (g0, g0)⁻¹ ∈ S6; rw [hg0inv, ← mul_assoc]; exact hmul0 _ (hmul0 x hx)⟩
      · exact ⟨hmul1, fun x hx => by
          change x * (g1, g1)⁻¹ ∈ S6; rw [hg1inv]; exact hmul1 x hx⟩
    have h1S : (1 : Matrix.unitaryGroup (Fin 2) ℂ × Matrix.unitaryGroup (Fin 2) ℂ) ∈ S6 :=
      ⟨⟨0, false⟩, by simp⟩
    refine hS6_fin.subset fun z hz => ?_
    have := (hle hz).1 1 h1S
    rwa [one_mul] at this
  let B : Fin 2 → CMat 2 2 := ![Matrix.single 0 0 1, Matrix.single 1 1 1]
  have hBo : ∀ k l, matIP (B k) (B l) = if k = l then 1 else 0 := by
    intro k l
    fin_cases k <;> fin_cases l <;>
      simp [B, matIP_eq_sum, Fin.sum_univ_two, Matrix.single_apply]
  have hBgen : ∀ t : Fin 2, ∀ k : Fin 2,
      matAct (![g0, g1] t) (![g0, g1] t) (B k) ∈ Submodule.span ℂ (Set.range B) := by
    intro t k
    have h0 : B 0 ∈ Submodule.span ℂ (Set.range B) := Submodule.subset_span ⟨0, rfl⟩
    have h1 : B 1 ∈ Submodule.span ℂ (Set.range B) := Submodule.subset_span ⟨1, rfl⟩
    have hω4' : ω ^ 2 * ω ^ 2 = ω := by simpa [pow_succ, sq, mul_assoc] using hω4
    fin_cases t <;> fin_cases k <;> dsimp
    · have he : matAct g0 g0 (B 0) = (ω ^ 2) • B 0 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [matAct, g0, diagUnitary, B, sq]
      rw [he]; exact Submodule.smul_mem _ _ h0
    · have he : matAct g0 g0 (B 1) = ω • B 1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [matAct, g0, diagUnitary, B, Matrix.mul_apply, Fin.sum_univ_two, hω4']
      rw [he]; exact Submodule.smul_mem _ _ h1
    · have he : matAct g1 g1 (B 0) = B 1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [matAct, g1, permUnitary, B, Matrix.mul_apply, Fin.sum_univ_two]
      rw [he]; exact h1
    · have he : matAct g1 g1 (B 1) = B 0 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [matAct, g1, permUnitary, B, Matrix.mul_apply, Fin.sum_univ_two]
      rw [he]; exact h0
  have hirr2 : 0 < 2 ∧ ∀ S : Submodule ℂ (CVec 2),
      (∀ t : Fin 2, ∀ v ∈ S, (![g0, g1] t : CMat 2 2) *ᵥ v ∈ S) → S = ⊥ ∨ S = ⊤ := by
    refine ⟨by norm_num, fun S hS => ?_⟩
    by_cases hbot : S = ⊥
    · exact Or.inl hbot
    · right
      obtain ⟨v, hvS, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      have h01 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra h; exact hv0 (funext fun i => by fin_cases i <;> tauto)
      have he0 : Pi.single (0 : Fin 2) (1 : ℂ) ∈ S := by
        have hw : v 0 ≠ 0 → Pi.single (0 : Fin 2) (1 : ℂ) ∈ S := fun hv00 => by
          have h1 : (g0 : CMat 2 2) *ᵥ v - (ω ^ 2) • v = ((ω - ω ^ 2) * v 0) • Pi.single 0 1 := by
            funext i; fin_cases i <;> simp [g0, diagUnitary, Matrix.mulVec_diagonal]; ring
          have hm : ((ω - ω ^ 2) * v 0) • Pi.single (0 : Fin 2) (1 : ℂ) ∈ S := by
            rw [← h1]; exact S.sub_mem (hS 0 v hvS) (S.smul_mem _ hvS)
          have hne : (ω - ω ^ 2) * v 0 ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hω_ne) hv00
          have hsm := S.smul_mem ((ω - ω ^ 2) * v 0)⁻¹ hm
          rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hsm
        rcases h01 with h0 | h1
        · exact hw h0
        · have hv' := hS 1 v hvS
          have hv'0 : ((g1 : CMat 2 2) *ᵥ v) 0 = v 1 := by
            simp [g1, permUnitary, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          have h1' : (g0 : CMat 2 2) *ᵥ ((g1 : CMat 2 2) *ᵥ v) -
              (ω ^ 2) • ((g1 : CMat 2 2) *ᵥ v) = ((ω - ω ^ 2) * v 1) • Pi.single 0 1 := by
            funext i; fin_cases i <;>
              simp [g0, g1, diagUnitary, permUnitary, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
            ring
          have hm : ((ω - ω ^ 2) * v 1) • Pi.single (0 : Fin 2) (1 : ℂ) ∈ S := by
            rw [← h1']; exact S.sub_mem (hS 0 _ hv') (S.smul_mem _ hv')
          have hne : (ω - ω ^ 2) * v 1 ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hω_ne) h1
          have hsm := S.smul_mem ((ω - ω ^ 2) * v 1)⁻¹ hm
          rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hsm
      have he1 : Pi.single (1 : Fin 2) (1 : ℂ) ∈ S := by
        have := hS 1 _ he0
        have heq : (g1 : CMat 2 2) *ᵥ Pi.single (0 : Fin 2) (1 : ℂ) = Pi.single 1 1 := by
          funext i; fin_cases i <;>
            simp [g1, permUnitary, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        simpa [heq] using this
      rw [Submodule.eq_top_iff']
      intro u
      have hu : u = u 0 • Pi.single 0 1 + u 1 • Pi.single 1 1 := by
        funext i; fin_cases i <;> simp
      rw [hu]; exact S.add_mem (S.smul_mem _ he0) (S.smul_mem _ he1)
  have hfin' :
      (SetLike.coe (Subgroup.closure
        (Set.range fun t : Fin 2 => (![g0, g1] t, ![g0, g1] t)))).Finite := by
    have hsr : (Set.range fun t : Fin 2 => (![g0, g1] t, ![g0, g1] t)) =
        Set.range (![(g0, g0), (g1, g1)] : Fin 2 → _) := by
      ext x
      constructor
      · rintro ⟨t, rfl⟩; fin_cases t; exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
      · rintro ⟨t, rfl⟩; fin_cases t; exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
    rwa [hsr]
  refine realize_from_gens ![g0, g1] ![g0, g1] hfin' B hBo hBgen hirr2 hirr2
    ⟨by norm_num, fun S hSle hS => ?_⟩
  by_cases hbot : S = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨X, hXS, hX0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hXmem := hSle hXS
    rw [Submodule.mem_span_range_iff_exists_fun] at hXmem
    rcases hXmem with ⟨c, rfl⟩
    simp only [Fin.sum_univ_two] at hXS hX0
    have hc01 : c 0 ≠ 0 ∨ c 1 ≠ 0 := by
      by_contra h
      have h' := not_or.mp h
      exact hX0 (by simp [not_not.mp h'.1, not_not.mp h'.2])
    have hact0 : ∀ a b : ℂ, matAct g0 g0 (a • B 0 + b • B 1) =
        (ω ^ 2 * a) • B 0 + (ω * b) • B 1 := fun a b => by
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp only [matAct, g0, diagUnitary, B, Matrix.mul_apply, Matrix.transpose_apply,
           Matrix.diagonal_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply,
           smul_eq_mul, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq,
           and_self, and_false, false_and, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
           sq]
         first | ring1 | (linear_combination b * hω4))
    have hact1 : ∀ a b : ℂ, matAct g1 g1 (a • B 0 + b • B 1) = b • B 0 + a • B 1 := fun a b => by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [matAct, g1, permUnitary, B, Matrix.mul_apply, Fin.sum_univ_two, add_comm]
    have hgetB0 : ∀ a b : ℂ, a • B 0 + b • B 1 ∈ S → a ≠ 0 → B 0 ∈ S := fun a b hmem ha => by
      have h1 : matAct g0 g0 (a • B 0 + b • B 1) - ω • (a • B 0 + b • B 1) =
          ((ω ^ 2 - ω) * a) • B 0 := by
        rw [hact0]; ext i j; simp [smul_eq_mul]; ring
      have hm : ((ω ^ 2 - ω) * a) • B 0 ∈ S := by
        rw [← h1]; exact S.sub_mem (hS 0 _ hmem) (S.smul_mem _ hmem)
      have hne : (ω ^ 2 - ω) * a ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hω_ne.symm) ha
      have hsm := S.smul_mem ((ω ^ 2 - ω) * a)⁻¹ hm
      rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hsm
    have hB0S : B 0 ∈ S := by
      rcases hc01 with h0 | h1
      · exact hgetB0 (c 0) (c 1) hXS h0
      · have hm : matAct g1 g1 _ ∈ S := hS 1 _ hXS
        rw [hact1] at hm; exact hgetB0 (c 1) (c 0) hm h1
    have hB1S : B 1 ∈ S := by
      have hmem0 : (1 : ℂ) • B 0 + (0 : ℂ) • B 1 ∈ S := by simpa using hB0S
      have hm : matAct g1 g1 ((1 : ℂ) • B 0 + (0 : ℂ) • B 1) ∈ S := hS 1 _ hmem0
      rw [hact1] at hm; simpa using hm
    refine le_antisymm hSle (Submodule.span_le.mpr ?_)
    rintro _ ⟨k, rfl⟩; fin_cases k <;> assumption

/-- Helper: `(3, 3, c)` is realizable for each `c ∈ {1, 2, 3, 4, 5, 6, 8, 9}`. -/
private abbrev RealizableAux (a b c : ℕ) : Prop :=
  ∃ H : Subgroup (Matrix.unitaryGroup (Fin a) ℂ ×
      Matrix.unitaryGroup (Fin b) ℂ × Matrix.unitaryGroup (Fin c) ℂ),
    IsClosed (SetLike.coe H) ∧
    let left := (MonoidHom.fst _ _).comp H.subtype
    let right := (MonoidHom.snd _ _).comp H.subtype
    let ra := (stdRep a).comp left
    let rb := (stdRep b).comp ((MonoidHom.fst _ _).comp right)
    let rc := (stdRep c).comp ((MonoidHom.snd _ _).comp right)
    Representation.IsIrreducible ra ∧ Representation.IsIrreducible rb ∧
      Representation.IsIrreducible rc ∧
      ∃ v, v ≠ 0 ∧ ∀ h : H,
        Representation.tprod (Representation.tprod ra rb) rc h v = v

/-- Realize `(3, 3, 1)` via `U(3)` and the normalized identity matrix `3^{-1/2} I_3`. -/
private lemma realize_3_3_1 : RealizableAux 3 3 1 := by
  let s : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)⁻¹
  have hss : star s * s = (3⁻¹ : ℂ) := by
    have : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    simp [s, ← mul_inv, ← Complex.ofReal_mul, this]
  let B : Fin 1 → CMat 3 3 := fun _ => s • (1 : CMat 3 3)
  have hBo : ∀ k l : Fin 1, matIP (B k) (B l) = if k = l then 1 else 0 := fun k l => by
    fin_cases k; fin_cases l
    rw [if_pos rfl]
    dsimp only [B]
    rw [matIP_smul_left, matIP_smul_right, ← mul_assoc, hss]
    simp only [matIP, Matrix.conjTranspose_one, mul_one, Matrix.trace_one, Fintype.card_fin]
    norm_num
  refine realize_from_unitary_onb (mapStarHom 3) (isMatIrred_mapStar (by norm_num))
    (continuous_mapStarHom 3) (by norm_num) (by norm_num) B hBo (fun U k => by
      have hadj : (U : CMat 3 3) * (1 : CMat 3 3) * ((mapStarHom 3 U : CMat 3 3))ᵀ = 1 := by
        have hct : ((mapStarHom 3 U : CMat 3 3))ᵀ = (U : CMat 3 3)ᴴ := rfl
        rw [Matrix.mul_one, hct, unitary_mul_conj U]
      have hB : matAct U (mapStarHom 3 U) (B k) = B k := by
        change (U : CMat 3 3) * (s • (1 : CMat 3 3)) * ((mapStarHom 3 U : CMat 3 3))ᵀ =
          s • (1 : CMat 3 3)
        rw [Matrix.mul_smul, Matrix.smul_mul, hadj]
      rw [hB]; exact Submodule.subset_span ⟨k, rfl⟩)
    (fun S hSle _ => by
      have hd : Module.finrank ℂ (Submodule.span ℂ (Set.range B)) = 1 := by
        rw [finrank_span_eq_card (mat_onb_li hBo), Fintype.card_fin]
      have hle : Module.finrank ℂ S ≤ 1 := hd ▸ Submodule.finrank_mono hSle
      rcases (show Module.finrank ℂ S = 0 ∨ Module.finrank ℂ S = 1 by omega) with h0 | h1
      · exact Or.inl (Submodule.finrank_eq_zero.mp h0)
      · exact Or.inr (Submodule.eq_of_le_of_finrank_eq hSle (h1.trans hd.symm)))

/-- Shared tetrahedral irreducibility on `CVec 3` under `d1 = diag(1, -1, -1)` and 3-cycle `cyc`. -/
private def matD1 : Matrix.unitaryGroup (Fin 3) ℂ :=
  diagUnitary ![1, -1, -1] (fun i => by fin_cases i <;> norm_num)

private def permCyc3 : Equiv.Perm (Fin 3) :=
  { toFun := ![1, 2, 0]
    invFun := ![2, 0, 1]
    left_inv := fun i => by fin_cases i <;> rfl
    right_inv := fun i => by fin_cases i <;> rfl }

private def matCyc : Matrix.unitaryGroup (Fin 3) ℂ := permUnitary permCyc3

private lemma irred_of_D1_Cyc {S : Submodule ℂ (CVec 3)}
    (hD1 : ∀ v ∈ S, (matD1 : CMat 3 3) *ᵥ v ∈ S)
    (hC : ∀ v ∈ S, (matCyc : CMat 3 3) *ᵥ v ∈ S) : S = ⊥ ∨ S = ⊤ := by
  by_cases hbot : S = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨v, hvS, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hD2 : ∀ u ∈ S, (diagUnitary ![-1, -1, 1]
        (fun i => by fin_cases i <;> norm_num) : CMat 3 3) *ᵥ u ∈ S := by
      intro u hu
      have h1 := hC _ (hC _ (hD1 _ (hC u hu)))
      have heq : (matCyc : CMat 3 3) *ᵥ ((matCyc : CMat 3 3) *ᵥ
          ((matD1 : CMat 3 3) *ᵥ ((matCyc : CMat 3 3) *ᵥ u))) =
          (diagUnitary ![-1, -1, 1] (fun i => by fin_cases i <;> norm_num) : CMat 3 3) *ᵥ u := by
        funext i; fin_cases i <;>
          simp [matCyc, matD1, permUnitary, permCyc3, diagUnitary, Matrix.mulVec, dotProduct,
            Fin.sum_univ_three]
      exact heq ▸ h1
    have hget0 : ∀ u ∈ S, u 0 ≠ 0 → Pi.single (0 : Fin 3) (1 : ℂ) ∈ S := by
      intro u hu hu0
      let u1 := u + (matD1 : CMat 3 3) *ᵥ u
      have hu1 : u1 = (2 * u 0) • Pi.single 0 1 := by
        funext i; fin_cases i <;> (simp [u1, matD1, diagUnitary, Matrix.mulVec_diagonal]; try ring)
      have hm : (2 * u 0) • Pi.single (0 : Fin 3) (1 : ℂ) ∈ S :=
        hu1 ▸ S.add_mem hu (hD1 u hu)
      have hne : 2 * u 0 ≠ 0 := mul_ne_zero two_ne_zero hu0
      have hsm := S.smul_mem (2 * u 0)⁻¹ hm
      rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hsm
    have he0 : Pi.single (0 : Fin 3) (1 : ℂ) ∈ S := by
      by_cases h0 : v 0 ≠ 0
      · exact hget0 v hvS h0
      · by_cases h2 : v 2 ≠ 0
        · refine hget0 _ (hC v hvS) ?_
          simpa [matCyc, permUnitary, permCyc3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
            using h2
        · have h1 : v 1 ≠ 0 := by
            by_contra h1
            exact hv0 (funext fun i => by
              fin_cases i
              · exact not_not.mp h0
              · exact h1
              · exact not_not.mp h2)
          refine hget0 _ (hC _ (hC v hvS)) ?_
          simpa [matCyc, permUnitary, permCyc3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
            using h1
    have he1 : Pi.single (1 : Fin 3) (1 : ℂ) ∈ S := by
      have hm := hC _ he0
      have : (matCyc : CMat 3 3) *ᵥ Pi.single (0 : Fin 3) (1 : ℂ) = Pi.single 1 1 := by
        funext i; fin_cases i <;>
          simp [matCyc, permUnitary, permCyc3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rwa [this] at hm
    have he2 : Pi.single (2 : Fin 3) (1 : ℂ) ∈ S := by
      have hm := hC _ he1
      have : (matCyc : CMat 3 3) *ᵥ Pi.single (1 : Fin 3) (1 : ℂ) = Pi.single 2 1 := by
        funext i; fin_cases i <;>
          simp [matCyc, permUnitary, permCyc3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rwa [this] at hm
    rw [Submodule.eq_top_iff']
    intro u
    have hu : u = u 0 • Pi.single 0 1 + u 1 • Pi.single 1 1 + u 2 • Pi.single 2 1 := by
      funext i; fin_cases i <;> simp
    rw [hu]
    exact S.add_mem (S.add_mem (S.smul_mem _ he0) (S.smul_mem _ he1)) (S.smul_mem _ he2)

/-- Finiteness of the signed-permutation subgroup of `U(3)`. -/
private lemma finite_signed_perm3 {m : ℕ} (g : Fin m → Matrix.unitaryGroup (Fin 3) ℂ)
    (hsp : ∀ t : Fin m, ∃ (s : Fin 3 → Bool) (σ : Equiv.Perm (Fin 3)),
      (g t : CMat 3 3) = fun i j => if i = σ j then (if s i then -1 else 1) else 0) :
    (SetLike.coe (Subgroup.closure (Set.range fun t : Fin m => (g t, g t)))).Finite := by
  let SP : Subgroup (Matrix.unitaryGroup (Fin 3) ℂ) :=
    { carrier := {U | ∃ (s : Fin 3 → Bool) (σ : Equiv.Perm (Fin 3)),
        (U : CMat 3 3) = fun i j => if i = σ j then (if s i then -1 else 1) else 0}
      one_mem' := ⟨fun _ => false, Equiv.refl _, by ext i j; simp [Matrix.one_apply]⟩
      mul_mem' := by
        rintro U1 U2 ⟨s1, σ1, h1⟩ ⟨s2, σ2, h2⟩
        refine ⟨fun i => xor (s1 i) (s2 (σ1.symm i)), σ2.trans σ1, ?_⟩
        ext i j
        change (∑ k : Fin 3, (U1 : CMat 3 3) i k * (U2 : CMat 3 3) k j) = _
        rw [h1, h2, Finset.sum_eq_single (σ1.symm i)
          (fun k _ hk => by
            have : i ≠ σ1 k := fun h => hk (by simp [h])
            simp [this])
          (fun h => absurd (Finset.mem_univ _) h)]
        simp only [Equiv.apply_symm_apply, ↓reduceIte, Equiv.trans_apply]
        by_cases h : σ1.symm i = σ2 j
        · have hi : i = σ1 (σ2 j) := by rw [← h, Equiv.apply_symm_apply]
          rw [if_pos h]
          change _ = if i = σ1 (σ2 j) then _ else (0 : ℂ)
          rw [if_pos hi]
          rcases Bool.eq_false_or_eq_true (s1 i) with h1 | h1 <;>
            rcases Bool.eq_false_or_eq_true (s2 (σ1.symm i)) with h2 | h2 <;>
            simp [h1, h2]
        · have hi : i ≠ σ1 (σ2 j) := fun h' => h (by simp [h'])
          rw [if_neg h, mul_zero]
          change (0 : ℂ) = if i = σ1 (σ2 j) then _ else 0
          rw [if_neg hi]
      inv_mem' := by
        rintro U ⟨s, σ, h⟩
        refine ⟨fun i => s (σ i), σ.symm, ?_⟩
        ext i j
        change star ((U : CMat 3 3) j i) = _
        rw [h]
        by_cases hij : i = σ.symm j
        · have hji : j = σ i := by rw [hij, Equiv.apply_symm_apply]
          dsimp only
          rw [if_pos hji, if_pos hij]
          cases hsj : s j <;> simp [← hji, hsj]
        · have hji : j ≠ σ i := fun h' => hij (by simp [h'])
          simp [hij, hji] }
  let enum : (Fin 3 → Bool) × Equiv.Perm (Fin 3) → CMat 3 3 := fun p i j =>
    if i = p.2 j then (if p.1 i then -1 else 1) else 0
  have hSP_fin : (SP : Set (Matrix.unitaryGroup (Fin 3) ℂ)).Finite := by
    have himg : Subtype.val '' (SP : Set (Matrix.unitaryGroup (Fin 3) ℂ)) ⊆ Set.range enum := by
      rintro _ ⟨U, ⟨s, σ, h⟩, rfl⟩; exact ⟨(s, σ), h.symm⟩
    exact Set.Finite.of_finite_image ((Set.finite_range enum).subset himg)
      Subtype.val_injective.injOn
  refine (hSP_fin.image fun U => (U, U)).subset ?_
  have hle : Subgroup.closure (Set.range fun t : Fin m => (g t, g t)) ≤
      SP.map (MonoidHom.prod (MonoidHom.id _) (MonoidHom.id _)) := by
    rw [Subgroup.closure_le]
    rintro _ ⟨t, rfl⟩
    exact ⟨g t, hsp t, rfl⟩
  intro x hx
  rcases hle hx with ⟨U, hU, rfl⟩
  exact ⟨U, hU, rfl⟩

/-- Realize `(3, 3, 2)` via `S_4 <= O(3) <= U(3)` and the 2D traceless diagonal subspace. -/
private lemma realize_3_3_2 : RealizableAux 3 3 2 := by
  let g2 : Matrix.unitaryGroup (Fin 3) ℂ := permUnitary (Equiv.swap 0 1)
  let gens : Fin 3 → Matrix.unitaryGroup (Fin 3) ℂ := ![matD1, matCyc, g2]
  have hfin := finite_signed_perm3 gens fun t => by
    fin_cases t
    · refine ⟨![false, true, true], Equiv.refl _, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [gens, matD1, diagUnitary]
    · exact ⟨fun _ => false, permCyc3, by ext i j; simp [gens, matCyc, permUnitary]⟩
    · exact ⟨fun _ => false, Equiv.swap 0 1, by ext i j; simp [gens, g2, permUnitary]⟩
  let r2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  let r6 : ℂ := ((Real.sqrt 6 : ℝ) : ℂ)⁻¹
  have hr2 : star r2 * r2 = (2⁻¹ : ℂ) := by
    have : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    simp [r2, ← mul_inv, ← Complex.ofReal_mul, this]
  have hr6 : star r6 * r6 = (6⁻¹ : ℂ) := by
    have : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
    simp [r6, ← mul_inv, ← Complex.ofReal_mul, this]
  let B : Fin 2 → CMat 3 3 :=
    ![r2 • (Matrix.single 0 0 1 - Matrix.single 1 1 1),
      r6 • (Matrix.single 0 0 1 + Matrix.single 1 1 1 - (2 : ℂ) • Matrix.single 2 2 1)]
  have hBo : ∀ k l : Fin 2, matIP (B k) (B l) = if k = l then 1 else 0 := by
    intro k l
    fin_cases k <;> fin_cases l <;>
      simp only [B, ↓reduceIte, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq,
        Matrix.cons_val_zero, Matrix.cons_val_one, matIP_eq_sum, Fin.sum_univ_three,
        Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.single_apply, and_self, and_false, false_and, smul_eq_mul,
        star_sub, star_add, star_mul, star_one, star_zero, star_ofNat]
    · linear_combination 2 * hr2
    · ring
    · ring
    · linear_combination 6 * hr6
  let s3 : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)
  have hr26 : s3 * r6 = r2 := by
    have h6 : Real.sqrt 6 = Real.sqrt 3 * Real.sqrt 2 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    have h3ne : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
    simp only [s3, r6, r2, h6, Complex.ofReal_mul, mul_inv]
    rw [← mul_assoc, mul_inv_cancel₀ h3ne, one_mul]
  have hs3_sq : s3 * s3 = 3 := by
    simp only [s3, ← Complex.ofReal_mul, Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num),
      Complex.ofReal_ofNat]
  have hs3_p2 : s3 ^ 2 = 3 := by rw [sq, hs3_sq]
  have hC0 : matAct matCyc matCyc (B 0) = (-2⁻¹ : ℂ) • B 0 + (s3 * 2⁻¹) • B 1 := by
    have hr2' : r2 = s3 * r6 := hr26.symm
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matAct, matCyc, permUnitary, permCyc3, B, Matrix.mul_apply, Fin.sum_univ_three, hr2']
    all_goals ring1
  have hC1 : matAct matCyc matCyc (B 1) = (-(s3 * 2⁻¹)) • B 0 + (-2⁻¹ : ℂ) • B 1 := by
    have hr2' : r2 = s3 * r6 := hr26.symm
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [matAct, matCyc, permUnitary, permCyc3, B, Equiv.coe_fn_mk,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.add_apply,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul,
        Fin.sum_univ_three, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.reduceEq, Matrix.cons_val_zero, Matrix.cons_val_one,
        show (![1, 2, 0] : Fin 3 → Fin 3) 2 = 0 from rfl, and_self, and_false,
        false_and, ↓reduceIte, hr2']
    all_goals first | ring1 | (ring_nf; simp only [hs3_p2]; ring1)
  have hg2_0 : matAct g2 g2 (B 0) = -B 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matAct, g2, permUnitary, B, Matrix.mul_apply, Fin.sum_univ_three]
  have hsw2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := rfl
  have hg2_1 : matAct g2 g2 (B 1) = B 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matAct, g2, permUnitary, B, Matrix.mul_apply, Fin.sum_univ_three, hsw2]
  have hD1_0 : matAct matD1 matD1 (B 0) = B 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matAct, matD1, diagUnitary, B, Matrix.diagonal_transpose,
        Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hD1_1 : matAct matD1 matD1 (B 1) = B 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matAct, matD1, diagUnitary, B, Matrix.diagonal_transpose,
        Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hB0W : B 0 ∈ Submodule.span ℂ (Set.range B) := Submodule.subset_span ⟨0, rfl⟩
  have hB1W : B 1 ∈ Submodule.span ℂ (Set.range B) := Submodule.subset_span ⟨1, rfl⟩
  have hBgen : ∀ t : Fin 3, ∀ k : Fin 2,
      matAct (gens t) (gens t) (B k) ∈ Submodule.span ℂ (Set.range B) := fun t k => by
    fin_cases t <;> fin_cases k
    · change matAct matD1 matD1 (B 0) ∈ _; rw [hD1_0]; exact hB0W
    · change matAct matD1 matD1 (B 1) ∈ _; rw [hD1_1]; exact hB1W
    · change matAct matCyc matCyc (B 0) ∈ _; rw [hC0]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hB0W) (Submodule.smul_mem _ _ hB1W)
    · change matAct matCyc matCyc (B 1) ∈ _; rw [hC1]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hB0W) (Submodule.smul_mem _ _ hB1W)
    · change matAct g2 g2 (B 0) ∈ _; rw [hg2_0]; exact Submodule.neg_mem _ hB0W
    · change matAct g2 g2 (B 1) ∈ _; rw [hg2_1]; exact hB1W
  have hirr3 : 0 < 3 ∧ ∀ S : Submodule ℂ (CVec 3),
      (∀ t : Fin 3, ∀ v ∈ S, (gens t : CMat 3 3) *ᵥ v ∈ S) → S = ⊥ ∨ S = ⊤ :=
    ⟨by norm_num, fun S hS => irred_of_D1_Cyc (hS 0) (hS 1)⟩
  refine realize_from_gens gens gens hfin B hBo hBgen hirr3 hirr3 ⟨by norm_num, fun S hSle hS => ?_⟩
  by_cases hbot : S = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨X, hXS, hX0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hSle hXS)
    simp only [Fin.sum_univ_two] at hXS hX0
    have hs3_ne : s3 ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
    have hact_lin : ∀ (U : Matrix.unitaryGroup (Fin 3) ℂ) (a b : ℂ),
        matAct U U (a • B 0 + b • B 1) = a • matAct U U (B 0) + b • matAct U U (B 1) :=
      fun U a b => by simp only [matAct, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
    have hact2 : ∀ a b : ℂ, matAct g2 g2 (a • B 0 + b • B 1) = (-a) • B 0 + b • B 1 := by
      intro a b; rw [hact_lin, hg2_0, hg2_1]; simp [neg_smul]
    have hactC : ∀ a b : ℂ, matAct matCyc matCyc (a • B 0 + b • B 1) =
        (-2⁻¹ * a - s3 * 2⁻¹ * b) • B 0 + (s3 * 2⁻¹ * a - 2⁻¹ * b) • B 1 := by
      intro a b; rw [hact_lin, hC0, hC1]; ext i j; simp [smul_eq_mul]; ring
    have hB0_of : ∀ a b : ℂ, a • B 0 + b • B 1 ∈ S → a ≠ 0 → B 0 ∈ S := fun a b hm ha => by
      have h1 : (a • B 0 + b • B 1) - matAct g2 g2 (a • B 0 + b • B 1) = (2 * a) • B 0 := by
        rw [hact2]
        ext i j; simp [smul_eq_mul]; ring
      have h2 : (2 * a) • B 0 ∈ S := h1 ▸ S.sub_mem hm (hS 2 _ hm)
      have hne : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha
      have hsm := S.smul_mem (2 * a)⁻¹ h2
      rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hsm
    have hB0S : B 0 ∈ S := by
      by_cases hc0 : c 0 ≠ 0
      · exact hB0_of (c 0) (c 1) hXS hc0
      · have hc1 : c 1 ≠ 0 := fun h => hX0 (by simp [not_not.mp hc0, h])
        have hm : matAct matCyc matCyc _ ∈ S := hS 1 _ hXS
        rw [hactC] at hm
        refine hB0_of _ _ hm ?_
        rw [not_not.mp hc0]; simp [hs3_ne, hc1]
    have hB1S : B 1 ∈ S := by
      have hm : matAct matCyc matCyc ((1 : ℂ) • B 0 + (0 : ℂ) • B 1) ∈ S :=
        hS 1 ((1 : ℂ) • B 0 + (0 : ℂ) • B 1) (by simpa using hB0S)
      rw [hactC (1 : ℂ) (0 : ℂ)] at hm
      have h1 : (s3 * 2⁻¹) • B 1 ∈ S := by
        have := S.add_mem hm (S.smul_mem (2⁻¹ : ℂ) hB0S)
        convert this using 1
        ext i j; simp [smul_eq_mul]
      have hne : s3 * 2⁻¹ ≠ 0 := mul_ne_zero hs3_ne (by norm_num)
      have hsm := S.smul_mem (s3 * 2⁻¹)⁻¹ h1
      rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hsm
    refine le_antisymm hSle (Submodule.span_le.mpr ?_)
    rintro _ ⟨k, rfl⟩; fin_cases k <;> assumption

/-- Realize `(3, 3, 3)` via `A_4 <= SO(3) <= U(3)` and `{E_{12}, E_{20}, E_{01}}`. -/
private lemma realize_3_3_3 : RealizableAux 3 3 3 := by
  let gens : Fin 2 → Matrix.unitaryGroup (Fin 3) ℂ := ![matD1, matCyc]
  have hfin := finite_signed_perm3 gens fun t => by
    fin_cases t
    · refine ⟨![false, true, true], Equiv.refl _, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [gens, matD1, diagUnitary]
    · exact ⟨fun _ => false, permCyc3, by ext i j; simp [gens, matCyc, permUnitary]⟩
  let B : Fin 3 → CMat 3 3 := ![Matrix.single 1 2 1, Matrix.single 2 0 1, Matrix.single 0 1 1]
  have hBo : ∀ k l : Fin 3, matIP (B k) (B l) = if k = l then 1 else 0 := fun k l => by
    fin_cases k <;> fin_cases l <;>
      simp [B, matIP_eq_sum, Fin.sum_univ_three, Matrix.single_apply]
  have hD1B : matAct matD1 matD1 (B 0) = B 0 ∧ matAct matD1 matD1 (B 1) = -B 1 ∧
      matAct matD1 matD1 (B 2) = -B 2 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      (ext i j; fin_cases i <;> fin_cases j <;>
        simp [matAct, matD1, diagUnitary, B, Matrix.mul_apply, Fin.sum_univ_three])
  have hCB : matAct matCyc matCyc (B 0) = B 1 ∧ matAct matCyc matCyc (B 1) = B 2 ∧
      matAct matCyc matCyc (B 2) = B 0 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      (ext i j; fin_cases i <;> fin_cases j <;>
        simp [matAct, matCyc, permUnitary, permCyc3, B, Matrix.mul_apply, Fin.sum_univ_three])
  have hBW : ∀ k, B k ∈ Submodule.span ℂ (Set.range B) := fun k => Submodule.subset_span ⟨k, rfl⟩
  have hBgen : ∀ t : Fin 2, ∀ k : Fin 3,
      matAct (gens t) (gens t) (B k) ∈ Submodule.span ℂ (Set.range B) := fun t k => by
    fin_cases t <;> fin_cases k <;>
      simp only [gens, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, hD1B, hCB]
    exacts [hBW 0, Submodule.neg_mem _ (hBW 1), Submodule.neg_mem _ (hBW 2), hBW 1, hBW 2, hBW 0]
  have hirr3 : 0 < 3 ∧ ∀ S : Submodule ℂ (CVec 3),
      (∀ t : Fin 2, ∀ v ∈ S, (gens t : CMat 3 3) *ᵥ v ∈ S) → S = ⊥ ∨ S = ⊤ :=
    ⟨by norm_num, fun S hS => irred_of_D1_Cyc (hS 0) (hS 1)⟩
  refine realize_from_gens gens gens hfin B hBo hBgen hirr3 hirr3 ⟨by norm_num, fun S hSle hS => ?_⟩
  let iso : CVec 3 →ₗ[ℂ] CMat 3 3 :=
    { toFun := fun v => v 0 • B 0 + v 1 • B 1 + v 2 • B 2
      map_add' := fun u v => by
        ext i j; simp [smul_eq_mul]; ring
      map_smul' := fun c v => by
        ext i j; simp [smul_eq_mul]; ring }
  have hiso_D1 : ∀ v, matAct matD1 matD1 (iso v) = iso ((matD1 : CMat 3 3) *ᵥ v) := fun v => by
    have hl : matAct matD1 matD1 (iso v) = v 0 • matAct matD1 matD1 (B 0) +
        v 1 • matAct matD1 matD1 (B 1) + v 2 • matAct matD1 matD1 (B 2) := by
      simp only [iso, LinearMap.coe_mk, AddHom.coe_mk, matAct, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul]
    rw [hl]
    rw [hD1B.1, hD1B.2.1, hD1B.2.2]
    simp only [iso, LinearMap.coe_mk, AddHom.coe_mk, matD1, diagUnitary, Matrix.mulVec_diagonal,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ext i j; simp [smul_eq_mul]
  have hiso_C : ∀ v, matAct matCyc matCyc (iso v) = iso ((matCyc : CMat 3 3) *ᵥ v) := fun v => by
    have hl : matAct matCyc matCyc (iso v) = v 0 • matAct matCyc matCyc (B 0) +
        v 1 • matAct matCyc matCyc (B 1) + v 2 • matAct matCyc matCyc (B 2) := by
      simp only [iso, LinearMap.coe_mk, AddHom.coe_mk, matAct, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul]
    rw [hl]
    rw [hCB.1, hCB.2.1, hCB.2.2]
    have h0 : ((matCyc : CMat 3 3) *ᵥ v) 0 = v 2 := by
      simp [matCyc, permUnitary, permCyc3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have h1 : ((matCyc : CMat 3 3) *ᵥ v) 1 = v 0 := by
      simp [matCyc, permUnitary, permCyc3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have h2 : ((matCyc : CMat 3 3) *ᵥ v) 2 = v 1 := by
      simp [matCyc, permUnitary, permCyc3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp only [iso, LinearMap.coe_mk, AddHom.coe_mk, h0, h1, h2]
    ext i j; simp [smul_eq_mul]; ring
  rcases irred_of_D1_Cyc (S := S.comap iso)
    (fun v hv => by change iso _ ∈ S; rw [← hiso_D1]; exact hS 0 _ hv)
    (fun v hv => by change iso _ ∈ S; rw [← hiso_C]; exact hS 1 _ hv) with hb | ht
  · left
    rw [Submodule.eq_bot_iff]
    intro X hX
    obtain ⟨v, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hSle hX)
    have hv : v ∈ S.comap iso := by simpa [iso, Fin.sum_univ_three, add_assoc] using hX
    rw [hb, Submodule.mem_bot] at hv
    simp [hv]
  · right
    refine le_antisymm hSle (Submodule.span_le.mpr ?_)
    rintro _ ⟨k, rfl⟩
    have hk : Pi.single k (1 : ℂ) ∈ S.comap iso := by rw [ht]; trivial
    fin_cases k <;> simpa [iso] using hk

/-- Realize `(3, 3, 6)` via `U(3)` and the 6D symmetric matrix space `Sym^2(C^3)`. -/
private lemma realize_3_3_6 : RealizableAux 3 3 6 := by
  let sym : Submodule ℂ (CMat 3 3) :=
    { carrier := {X | Xᵀ = X}
      zero_mem' := Matrix.transpose_zero
      add_mem' := fun {X1 X2} h1 h2 => by
        change (X1 + X2)ᵀ = X1 + X2; rw [Matrix.transpose_add, h1, h2]
      smul_mem' := fun c X hX => by
        change (c • X)ᵀ = c • X; rw [Matrix.transpose_smul, hX] }
  let r2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  have hr2 : star r2 * r2 = (2⁻¹ : ℂ) := by
    have : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    simp [r2, ← mul_inv, ← Complex.ofReal_mul, this]
  let B : Fin 6 → CMat 3 3 :=
    ![Matrix.single 0 0 1, Matrix.single 1 1 1, Matrix.single 2 2 1,
      r2 • (Matrix.single 0 1 1 + Matrix.single 1 0 1),
      r2 • (Matrix.single 0 2 1 + Matrix.single 2 0 1),
      r2 • (Matrix.single 1 2 1 + Matrix.single 2 1 1)]
  have hr2sq : r2 * r2 = (2⁻¹ : ℂ) := by
    have : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    simp [r2, ← mul_inv, ← Complex.ofReal_mul, this]
  have hr2st : star r2 = r2 := by simp [r2]
  have hr2_add : r2 * r2 + r2 * r2 = 1 := by rw [hr2sq]; norm_num
  have hBo : ∀ k l : Fin 6, matIP (B k) (B l) = if k = l then 1 else 0 := fun k l => by
    fin_cases k <;> fin_cases l <;>
      (dsimp only [B, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
         Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
       simp only [matIP_eq_sum, Fin.sum_univ_three, Matrix.smul_apply, Matrix.add_apply,
         Matrix.single_apply, smul_eq_mul, Fin.isValue, Fin.reduceEq, and_self, and_false,
         false_and, ↓reduceIte]
       norm_num [hr2st]
       try exact hr2_add)
  have hBspan : Submodule.span ℂ (Set.range B) = sym := by
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨k, rfl⟩
      fin_cases k <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [B])
    · intro X hX
      have hXT : Xᵀ = X := hX
      have hr2_ne : r2 ≠ 0 :=
        inv_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num))))
      refine (Submodule.mem_span_range_iff_exists_fun ℂ).mpr
        ⟨![X 0 0, X 1 1, X 2 2, r2⁻¹ * X 0 1, r2⁻¹ * X 0 2, r2⁻¹ * X 1 2], ?_⟩
      ext i j
      have h10 : X 1 0 = X 0 1 := congrFun (congrFun hXT 0) 1
      have h20 : X 2 0 = X 0 2 := congrFun (congrFun hXT 0) 2
      have h21 : X 2 1 = X 1 2 := congrFun (congrFun hXT 1) 2
      fin_cases i <;> fin_cases j <;>
        simp [B, Fin.sum_univ_six, mul_assoc, inv_mul_cancel₀ hr2_ne, mul_comm r2⁻¹, h10, h20, h21]
  have hsym_inv : ∀ U : Matrix.unitaryGroup (Fin 3) ℂ, ∀ X ∈ sym, matAct U U X ∈ sym :=
    fun U X hX => by
      change ((U : CMat 3 3) * X * (U : CMat 3 3)ᵀ)ᵀ = _
      have hXT : Xᵀ = X := hX
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hXT,
        ← Matrix.mul_assoc]; rfl
  refine realize_from_unitary_onb (MonoidHom.id _) (isMatIrred_id (by norm_num))
    continuous_id (by norm_num) (by norm_num) B hBo
    (fun U k => hBspan.symm ▸ hsym_inv U (B k) (hBspan ▸ Submodule.subset_span ⟨k, rfl⟩)) ?_
  rw [hBspan]
  intro S hSle hS
  by_cases hbot : S = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨X, hXS, hX0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    -- Using `Ui = diag(i at p, 1 elsewhere)`, `matAct Ui Ui` scales `(p, p)` by `-1`, `(p, q)` by
    -- `i`, and `(q, r)` (`q, r ≠ p`) by `1`. Thus every nonzero entry gives its basis vector!
    have hdiag_get : ∀ Y ∈ S, ∀ p : Fin 3, Y p p ≠ 0 → Matrix.single p p (1 : ℂ) ∈ S := by
      intro Y hYS p hypp
      let Up := diagUnitary (fun r : Fin 3 => if r = p then Complex.I else 1)
        (fun r => by split_ifs <;> simp)
      let Y1 := Y - matAct Up Up Y
      have hY1S : Y1 ∈ S := S.sub_mem hYS (hS Up Y hYS)
      let Y2 := Y1 + Complex.I • matAct Up Up Y1
      have hY2S : Y2 ∈ S := S.add_mem hY1S (S.smul_mem _ (hS Up Y1 hY1S))
      have heq : Y2 = ((2 * (1 - Complex.I)) * Y p p) • Matrix.single p p (1 : ℂ) := by
        ext i j
        simp only [Y2, Y1, Up, matAct, diagUnitary, Matrix.add_apply, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.diagonal_transpose, Matrix.diagonal_mul, Matrix.mul_diagonal,
          smul_eq_mul, Matrix.single_apply]
        have hI3 : Complex.I ^ 3 = -Complex.I := by
          calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
            _ = -Complex.I := by rw [Complex.I_sq]; ring
        have hI5 : Complex.I ^ 5 = Complex.I := by
          calc Complex.I ^ 5 = (Complex.I ^ 2) ^ 2 * Complex.I := by ring
            _ = Complex.I := by rw [Complex.I_sq]; ring
        by_cases hi : i = p <;> by_cases hj : j = p
        · rw [hi, hj]; simp only [and_self, ↓reduceIte]
          ring_nf; simp only [hI5, hI3, Complex.I_sq]; ring
        · simp only [hi, hj, ne_comm.mp hj, and_false, ↓reduceIte]
          ring_nf; simp only [hI3, Complex.I_sq]; ring
        · simp only [hi, hj, ne_comm.mp hi, false_and, ↓reduceIte]
          ring_nf; simp only [hI3, Complex.I_sq]; ring
        · rw [if_neg hi, if_neg hj, if_neg (fun h : p = i ∧ p = j => hi h.1.symm)]; ring
      rw [heq] at hY2S
      have h1I : (1 : ℂ) - Complex.I ≠ 0 := fun h => by
        have := congrArg Complex.re h; norm_num at this
      have hne : 2 * (1 - Complex.I) * Y p p ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero h1I) hypp
      have hsm := S.smul_mem (2 * (1 - Complex.I) * Y p p)⁻¹ hY2S
      rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hsm
    have hE00 : Matrix.single (0 : Fin 3) 0 (1 : ℂ) ∈ S := by
      have hex_diag : ∃ Y ∈ S, ∃ p : Fin 3, Y p p ≠ 0 := by
        by_cases hd : ∃ p : Fin 3, X p p ≠ 0
        · rcases hd with ⟨p, hp⟩; exact ⟨X, hXS, p, hp⟩
        · have hXsym : Xᵀ = X := hSle hXS
          have hoff : ∃ p q : Fin 3, p ≠ q ∧ X p q ≠ 0 := by
            by_contra hall
            apply hX0; ext p q
            by_cases hpq : p = q
            · subst hpq; exact not_not.mp fun h => hd ⟨p, h⟩
            · exact not_not.mp fun h => hall ⟨p, q, hpq, h⟩
          rcases hoff with ⟨p, q, hpq, hne⟩
          let U01 : Matrix.unitaryGroup (Fin 3) ℂ :=
            ⟨Matrix.of ![![r2, r2, 0], ![r2, -r2, 0], ![0, 0, 1]], by
              refine Matrix.mem_unitaryGroup_iff'.mpr ?_
              ext i j; fin_cases i <;> fin_cases j <;>
                simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply,
                  Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
                  Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                  Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
                  star_neg, star_zero, star_one, hr2st]
              all_goals (ring_nf; try simp only [show r2 ^ 2 = 2⁻¹ by rw [sq, hr2sq]]; norm_num)⟩
          have hperm_off : ∀ (σ : Equiv.Perm (Fin 3)),
              X (σ 0) (σ 1) ≠ 0 → ∃ Y ∈ S, ∃ a : Fin 3, Y a a ≠ 0 := fun σ hσ => by
            let Z := matAct (permUnitary σ.symm) (permUnitary σ.symm) X
            have hZS : Z ∈ S := hS (permUnitary σ.symm) X hXS
            have hZsym : Zᵀ = Z := hSle hZS
            have hZval : ∀ a b : Fin 3, Z a b = X (σ a) (σ b) := fun a b => by
              simp only [Z, matAct, permUnitary, Matrix.mul_apply, Matrix.transpose_apply,
                Matrix.of_apply]
              rw [Finset.sum_eq_single (σ b) (fun k _ hk => by
                    have hkb : b ≠ σ.symm k := fun h => hk (by simp [h])
                    simp [hkb])
                  (fun h => absurd (Finset.mem_univ _) h),
                Finset.sum_eq_single (σ a) (fun k _ hk => by
                    have hka : a ≠ σ.symm k := fun h => hk (by simp [h])
                    simp [hka])
                  (fun h => absurd (Finset.mem_univ _) h)]
              simp
            by_cases hZd : ∃ a : Fin 3, Z a a ≠ 0
            · rcases hZd with ⟨a, ha⟩; exact ⟨Z, hZS, a, ha⟩
            · have hZ0 : ∀ r : Fin 3, Z r r = 0 := fun r => not_not.mp fun h => hZd ⟨r, h⟩
              refine ⟨matAct U01 U01 Z, hS U01 Z hZS, 0, ?_⟩
              have h10 : Z 1 0 = Z 0 1 := congrFun (congrFun hZsym 0) 1
              have hv : matAct U01 U01 Z 0 0 = Z 0 1 := by
                simp only [matAct, U01, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
                  Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                  Fin.isValue, hZ0 0, hZ0 1, h10]
                linear_combination 2 * Z 0 1 * hr2sq
              rw [hv, hZval]; exact hσ
          have h0 : ∀ r : Fin 3, X r r = 0 := fun r => not_not.mp fun h => hd ⟨r, h⟩
          by_cases h01 : X 0 1 ≠ 0
          · exact hperm_off (Equiv.refl _) (by simpa using h01)
          · by_cases h02 : X 0 2 ≠ 0
            · exact hperm_off (Equiv.swap 1 2) (by
                rwa [show (Equiv.swap (1 : Fin 3) 2) 0 = 0 from rfl, Equiv.swap_apply_left])
            · have h12 : X 1 2 ≠ 0 := by
                have h10 : X 1 0 = 0 := (congrFun (congrFun hXsym 0) 1).trans (not_not.mp h01)
                have h20 : X 2 0 = 0 := (congrFun (congrFun hXsym 0) 2).trans (not_not.mp h02)
                intro h12z
                have h21 : X 2 1 = 0 := (congrFun (congrFun hXsym 1) 2).trans h12z
                have h01z := not_not.mp h01; have h02z := not_not.mp h02
                have h00 := h0 0; have h11 := h0 1; have h22 := h0 2
                exact hne (by fin_cases p <;> fin_cases q <;> assumption)
              exact hperm_off (Equiv.swap 0 2) (by
                rw [Equiv.swap_apply_left, show (Equiv.swap (0 : Fin 3) 2) 1 = 1 from rfl]
                exact (congrFun (congrFun hXsym 1) 2).trans_ne h12)
      rcases hex_diag with ⟨Y, hYS, p, hpp⟩
      have hEp := hdiag_get Y hYS p hpp
      have h1 : matAct (permUnitary (Equiv.swap p 0)) (permUnitary (Equiv.swap p 0)) _ ∈ S :=
        hS (permUnitary (Equiv.swap p 0)) _ hEp
      have heq : matAct (permUnitary (Equiv.swap p 0)) (permUnitary (Equiv.swap p 0))
          (Matrix.single p p 1) = Matrix.single 0 0 1 := by
        ext i j
        simp only [matAct, permUnitary, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.single_apply, Matrix.of_apply]
        rw [Finset.sum_eq_single p
            (fun b _ hb => by
              have : ∀ a : Fin 3, (if p = a ∧ p = b then (1 : ℂ) else 0) = 0 :=
                fun a => if_neg (fun h => hb h.2.symm)
              simp [this])
            (fun h => absurd (Finset.mem_univ _) h),
          Finset.sum_eq_single p
            (fun a _ ha => by simp [ne_comm.mp ha])
            (fun h => absurd (Finset.mem_univ _) h)]
        by_cases hi : i = 0 <;> by_cases hj : j = 0
        · simp [hi, hj]
        · simp [hi, hj, ne_comm.mp hj]
        · simp [hi, hj, ne_comm.mp hi]
        · simp [hi, hj, ne_comm.mp hi, ne_comm.mp hj]
      rwa [heq] at h1
    have hE11 : Matrix.single (1 : Fin 3) 1 (1 : ℂ) ∈ S := by
      have h1 : matAct (permUnitary (Equiv.swap 0 1)) (permUnitary (Equiv.swap 0 1)) _ ∈ S :=
        hS (permUnitary (Equiv.swap 0 1)) _ hE00
      have : matAct (permUnitary (Equiv.swap (0 : Fin 3) 1))
          (permUnitary (Equiv.swap (0 : Fin 3) 1))
          (Matrix.single 0 0 (1 : ℂ)) = Matrix.single 1 1 (1 : ℂ) := by
        ext i j; fin_cases i <;> fin_cases j <;>
          (simp only [matAct, permUnitary, Matrix.mul_apply, Matrix.transpose_apply,
            Matrix.single_apply, Matrix.of_apply, Fin.sum_univ_three,
            Equiv.swap_apply_def]; try simp only [Matrix.add_apply]
           simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
             and_self, and_false, false_and, ↓reduceIte]; norm_num)
      rwa [this] at h1
    have hE22 : Matrix.single (2 : Fin 3) 2 (1 : ℂ) ∈ S := by
      have h1 : matAct (permUnitary (Equiv.swap 0 2)) (permUnitary (Equiv.swap 0 2)) _ ∈ S :=
        hS (permUnitary (Equiv.swap 0 2)) _ hE00
      have : matAct (permUnitary (Equiv.swap (0 : Fin 3) 2))
          (permUnitary (Equiv.swap (0 : Fin 3) 2))
          (Matrix.single 0 0 (1 : ℂ)) = Matrix.single 2 2 (1 : ℂ) := by
        ext i j; fin_cases i <;> fin_cases j <;>
          (simp only [matAct, permUnitary, Matrix.mul_apply, Matrix.transpose_apply,
            Matrix.single_apply, Matrix.of_apply, Fin.sum_univ_three,
            Equiv.swap_apply_def]; try simp only [Matrix.add_apply]
           simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
             and_self, and_false, false_and, ↓reduceIte]; norm_num)
      rwa [this] at h1
    have hE01 : Matrix.single (0 : Fin 3) 1 (1 : ℂ) + Matrix.single 1 0 1 ∈ S := by
      let UH : Matrix.unitaryGroup (Fin 3) ℂ :=
        ⟨Matrix.of ![![r2, r2, 0], ![r2, -r2, 0], ![0, 0, 1]], by
          refine Matrix.mem_unitaryGroup_iff'.mpr ?_
          ext i j; fin_cases i <;> fin_cases j <;>
            simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Matrix.of_apply, Matrix.one_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
              Fin.isValue, Fin.reduceEq, ↓reduceIte, star_neg, star_zero, star_one, hr2st]
          all_goals (ring_nf; try simp only [show r2 ^ 2 = 2⁻¹ by rw [sq, hr2sq]]; norm_num)⟩
      have h1 : matAct UH UH _ ∈ S := hS UH _ (S.sub_mem hE00 hE11)
      have heq : matAct UH UH (Matrix.single 0 0 1 - Matrix.single 1 1 1) =
          Matrix.single 0 1 1 + Matrix.single 1 0 1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp only [matAct, UH, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply,
            Matrix.add_apply, Matrix.single_apply, Matrix.of_apply, Fin.sum_univ_three,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
            Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]
        all_goals (ring_nf; try simp only [show r2 ^ 2 = 2⁻¹ by rw [sq, hr2sq]]; norm_num)
      rwa [heq] at h1
    have hE02 : Matrix.single (0 : Fin 3) 2 (1 : ℂ) + Matrix.single 2 0 1 ∈ S := by
      have h1 : matAct (permUnitary (Equiv.swap 1 2)) (permUnitary (Equiv.swap 1 2)) _ ∈ S :=
        hS (permUnitary (Equiv.swap 1 2)) _ hE01
      have : matAct (permUnitary (Equiv.swap (1 : Fin 3) 2))
          (permUnitary (Equiv.swap (1 : Fin 3) 2))
          (Matrix.single 0 1 (1 : ℂ) + Matrix.single 1 0 (1 : ℂ)) =
          Matrix.single 0 2 (1 : ℂ) + Matrix.single 2 0 (1 : ℂ) := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [matAct, permUnitary, Matrix.mul_apply, Matrix.single_apply,
            Fin.sum_univ_three, Equiv.swap_apply_def]
      rwa [this] at h1
    have hE12 : Matrix.single (1 : Fin 3) 2 (1 : ℂ) + Matrix.single 2 1 1 ∈ S := by
      have h1 : matAct (permUnitary (Equiv.swap 0 1)) (permUnitary (Equiv.swap 0 1)) _ ∈ S :=
        hS (permUnitary (Equiv.swap 0 1)) _ hE02
      have : matAct (permUnitary (Equiv.swap (0 : Fin 3) 1))
          (permUnitary (Equiv.swap (0 : Fin 3) 1))
          (Matrix.single 0 2 (1 : ℂ) + Matrix.single 2 0 (1 : ℂ)) =
          Matrix.single 1 2 (1 : ℂ) + Matrix.single 2 1 (1 : ℂ) := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [matAct, permUnitary, Matrix.mul_apply, Matrix.single_apply,
            Fin.sum_univ_three, Equiv.swap_apply_def]
      rwa [this] at h1
    rw [← hBspan]
    refine le_antisymm (hBspan.symm ▸ hSle) (Submodule.span_le.mpr ?_)
    rintro _ ⟨k, rfl⟩
    fin_cases k
    exacts [hE00, hE11, hE22, S.smul_mem r2 hE01, S.smul_mem r2 hE02, S.smul_mem r2 hE12]

/-- Icosahedral `A_5 <= SO(3) × SO(3)` realizing both `(3, 3, 4)` and `(3, 3, 5)` via the
decomposition `3 (x) 3' = 4 (+) 5`. -/
private lemma vec3_two {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl
private lemma vec4_2 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 2 = c := rfl
private lemma vec4_3 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl
private lemma vec5_2 {α : Type*} (a b c d e : α) : (![a, b, c, d, e] : Fin 5 → α) 2 = c := rfl
private lemma vec5_3 {α : Type*} (a b c d e : α) : (![a, b, c, d, e] : Fin 5 → α) 3 = d := rfl
private lemma vec5_4 {α : Type*} (a b c d e : α) : (![a, b, c, d, e] : Fin 5 → α) 4 = e := rfl
private lemma cpow4 (z : ℂ) : z ^ 4 = z ^ 2 * z ^ 2 := by ring1

private lemma csqrt_mul (x : ℝ) (hx : 0 ≤ x) :
    ((Real.sqrt x : ℝ) : ℂ) * ((Real.sqrt x : ℝ) : ℂ) = (x : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt hx]

private lemma csqrt_mul_assoc (x : ℝ) (hx : 0 ≤ x) (z : ℂ) :
    ((Real.sqrt x : ℝ) : ℂ) * (((Real.sqrt x : ℝ) : ℂ) * z) = (x : ℂ) * z := by
  rw [← mul_assoc, csqrt_mul x hx]

private lemma csqrt_inv (x : ℝ) (hx : 0 < x) :
    ((Real.sqrt x : ℝ) : ℂ)⁻¹ = (x : ℂ)⁻¹ * ((Real.sqrt x : ℝ) : ℂ) := by
  have hne : ((Real.sqrt x : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hx))
  have hxne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
  apply mul_left_cancel₀ hne
  rw [mul_inv_cancel₀ hne, ← mul_assoc, mul_comm ((Real.sqrt x : ℝ) : ℂ), mul_assoc,
    csqrt_mul x (le_of_lt hx), inv_mul_cancel₀ hxne]

private lemma csqrt60_eq :
    ((Real.sqrt 60 : ℝ) : ℂ) = 2 * ((Real.sqrt 3 : ℝ) : ℂ) * ((Real.sqrt 5 : ℝ) : ℂ) := by
  have h : Real.sqrt 60 = 2 * Real.sqrt 3 * Real.sqrt 5 := by
    have h1 : (60 : ℝ) = 4 * 3 * 5 := by norm_num
    rw [h1, Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num)]
    rw [show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact_mod_cast h

private lemma s2_mm : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
  simpa using csqrt_mul 2 (by norm_num)
private lemma s3_mm : ((Real.sqrt 3 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) = 3 := by
  simpa using csqrt_mul 3 (by norm_num)
private lemma s5_mm : ((Real.sqrt 5 : ℝ) : ℂ) * ((Real.sqrt 5 : ℝ) : ℂ) = 5 := by
  simpa using csqrt_mul 5 (by norm_num)
private lemma s2_p2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by rw [sq, s2_mm]
private lemma s2_p3 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 3 = 2 * ((Real.sqrt 2 : ℝ) : ℂ) := by
  rw [pow_three, s2_mm, mul_comm]
private lemma s3_p2 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by rw [sq, s3_mm]
private lemma s3_p3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 3 = 3 * ((Real.sqrt 3 : ℝ) : ℂ) := by
  rw [pow_three, s3_mm, mul_comm]
private lemma s5_p2 : ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 = 5 := by rw [sq, s5_mm]
private lemma s5_p3 : ((Real.sqrt 5 : ℝ) : ℂ) ^ 3 = 5 * ((Real.sqrt 5 : ℝ) : ℂ) := by
  rw [pow_three, s5_mm, mul_comm]
private lemma s5_p4 : ((Real.sqrt 5 : ℝ) : ℂ) ^ 4 = 25 := by
  rw [cpow4, s5_p2]; norm_num
private lemma r2_eq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) := by
  simpa using csqrt_inv 2 (by norm_num)
private lemma r3_eq : ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ = (3⁻¹ : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) := by
  simpa using csqrt_inv 3 (by norm_num)
private lemma r5_eq : ((Real.sqrt 5 : ℝ) : ℂ)⁻¹ = (5⁻¹ : ℂ) * ((Real.sqrt 5 : ℝ) : ℂ) := by
  simpa using csqrt_inv 5 (by norm_num)
private lemma r60_eq :
    ((Real.sqrt 60 : ℝ) : ℂ)⁻¹ =
      (30⁻¹ : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) * ((Real.sqrt 5 : ℝ) : ℂ) := by
  have h : ((Real.sqrt 60 : ℝ) : ℂ)⁻¹ = (60⁻¹ : ℂ) * ((Real.sqrt 60 : ℝ) : ℂ) := by
    simpa using csqrt_inv 60 (by norm_num)
  rw [h, csqrt60_eq]; ring

private noncomputable def icosaRaw1 : CMat 3 3 :=
  let s5 : ℂ := ((Real.sqrt 5 : ℝ) : ℂ)
  let φ : ℂ := (1 + s5) * 2⁻¹
  let ψ : ℂ := (s5 - 1) * 2⁻¹
  (2⁻¹ : ℂ) • Matrix.of ![![-1, φ, ψ], ![φ, ψ, 1], ![ψ, 1, -φ]]

private noncomputable def icosaRaw2 : CMat 3 3 :=
  let s5 : ℂ := ((Real.sqrt 5 : ℝ) : ℂ)
  let φ : ℂ := (1 + s5) * 2⁻¹
  let ψ : ℂ := (s5 - 1) * 2⁻¹
  (2⁻¹ : ℂ) • Matrix.of ![![-1, -ψ, -φ], ![-ψ, -φ, 1], ![-φ, 1, ψ]]

private lemma icosaRaw1_sq : icosaRaw1 * icosaRaw1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [icosaRaw1, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply,
       smul_eq_mul, Fin.sum_univ_three, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
       Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
       vec3_two]
     first | ring1 | (
         ring_nf
         repeat (rw [s5_p2])
         ring1))

private lemma icosaRaw2_sq : icosaRaw2 * icosaRaw2 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [icosaRaw2, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply,
       smul_eq_mul, Fin.sum_univ_three, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
       Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
       vec3_two]
     first | ring1 | (
         ring_nf
         repeat (rw [s5_p2])
         ring1))

private noncomputable def icosaJ1 : Matrix.unitaryGroup (Fin 3) ℂ :=
  ⟨icosaRaw1, by
    refine Matrix.mem_unitaryGroup_iff'.mpr ?_
    have hst : icosaRaw1ᴴ = icosaRaw1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [icosaRaw1, Matrix.conjTranspose_apply]
    rw [Matrix.star_eq_conjTranspose, hst]; exact icosaRaw1_sq⟩

private noncomputable def icosaJ2 : Matrix.unitaryGroup (Fin 3) ℂ :=
  ⟨icosaRaw2, by
    refine Matrix.mem_unitaryGroup_iff'.mpr ?_
    have hst : icosaRaw2ᴴ = icosaRaw2 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [icosaRaw2, Matrix.conjTranspose_apply]
    rw [Matrix.star_eq_conjTranspose, hst]; exact icosaRaw2_sq⟩

private lemma mat3_mul_apply (A B : CMat 3 3) (i j : Fin 3) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_three]

private lemma matAct_icosa_apply (X : CMat 3 3) (i j : Fin 3) :
    matAct icosaJ1 icosaJ2 X i j =
      icosaRaw1 i 0 * (X 0 0 * icosaRaw2 j 0 + X 0 1 * icosaRaw2 j 1 + X 0 2 * icosaRaw2 j 2) +
      icosaRaw1 i 1 * (X 1 0 * icosaRaw2 j 0 + X 1 1 * icosaRaw2 j 1 + X 1 2 * icosaRaw2 j 2) +
      icosaRaw1 i 2 * (X 2 0 * icosaRaw2 j 0 + X 2 1 * icosaRaw2 j 1 + X 2 2 * icosaRaw2 j 2) := by
  change (icosaRaw1 * X * icosaRaw2ᵀ) i j = _
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  ring

private lemma matAct_matCyc_apply (X : CMat 3 3) (i j : Fin 3) :
    matAct matCyc matCyc X i j = X (permCyc3.symm i) (permCyc3.symm j) := by
  fin_cases i <;> fin_cases j <;>
    simp [matAct, matCyc, permUnitary, permCyc3, Matrix.mul_apply, Fin.sum_univ_three]

/-- Finiteness of `⟨(D1, D1), (C, C), (J1, J2)⟩ ≅ A_5` (order 60), proved cleanly via the 60
coset words `A_4 ∪ A_4 J A_3 ∪ A_4 J D1 J A_3` (i.e., `12 + 12 * 4 = 60` elements). -/
private lemma icosa_raw_cosets :
    let d2 : CMat 3 3 := Matrix.diagonal ![-1, 1, -1]
    let d3 : CMat 3 3 := Matrix.diagonal ![-1, -1, 1]
    let d1 : CMat 3 3 := (matD1 : CMat 3 3)
    let c1 : CMat 3 3 := (matCyc : CMat 3 3)
    (icosaRaw1 * d1 * icosaRaw1 = d1 * (icosaRaw1 * d1) ∧
     icosaRaw2 * d1 * icosaRaw2 = d1 * (icosaRaw2 * d1)) ∧
    (icosaRaw1 * c1 = d3 * (c1 * (c1 * (icosaRaw1 * d3))) ∧
     icosaRaw2 * c1 = d3 * (c1 * (c1 * (icosaRaw2 * d3)))) ∧
    (icosaRaw1 * d2 * icosaRaw1 = d2 * (c1 * (icosaRaw1 * d3)) ∧
     icosaRaw2 * d2 * icosaRaw2 = d2 * (c1 * (icosaRaw2 * d3))) ∧
    (icosaRaw1 * d3 * icosaRaw1 = d1 * (c1 * (c1 * (icosaRaw1 * d2))) ∧
     icosaRaw2 * d3 * icosaRaw2 = d1 * (c1 * (c1 * (icosaRaw2 * d2)))) := by
  have hC : ∀ (X : CMat 3 3) (i j : Fin 3),
      ((matCyc : CMat 3 3) * X) i j = X (permCyc3.symm i) j := fun X i j => by
    fin_cases i <;> simp [matCyc, permUnitary, permCyc3, Matrix.mul_apply, Fin.sum_univ_three]
  have hmC : ∀ (X : CMat 3 3) (i j : Fin 3),
      (X * (matCyc : CMat 3 3)) i j = X i (permCyc3 j) := fun X i j => by
    fin_cases j <;> simp [matCyc, permUnitary, permCyc3, Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · ext i j; simp only [matD1, diagUnitary, mat3_mul_apply, Matrix.diagonal_mul,
      Matrix.mul_diagonal]
    fin_cases i <;> fin_cases j <;>
      (simp only [icosaRaw1, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Fin.isValue,
         Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
         vec3_two]
       first | ring1 | (
         ring_nf
         repeat (rw [s5_p2])
         ring1))
  · ext i j; simp only [matD1, diagUnitary, mat3_mul_apply, Matrix.diagonal_mul,
      Matrix.mul_diagonal]
    fin_cases i <;> fin_cases j <;>
      (simp only [icosaRaw2, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Fin.isValue,
         Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
         vec3_two]
       first | ring1 | (
         ring_nf
         repeat (rw [s5_p2])
         ring1))
  · ext i j; simp only [hmC, Matrix.diagonal_mul, hC, Matrix.mul_diagonal]
    fin_cases i <;> fin_cases j <;>
      (simp only [icosaRaw1, permCyc3, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Matrix.smul_apply,
         Matrix.of_apply, smul_eq_mul, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
         Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two]; ring)
  · ext i j; simp only [hmC, Matrix.diagonal_mul, hC, Matrix.mul_diagonal]
    fin_cases i <;> fin_cases j <;>
      (simp only [icosaRaw2, permCyc3, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Matrix.smul_apply,
         Matrix.of_apply, smul_eq_mul, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
         Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two]; ring)
  · ext i j; simp only [mat3_mul_apply, Matrix.diagonal_mul, hC, Matrix.mul_diagonal]
    fin_cases i <;> fin_cases j <;>
      (simp only [icosaRaw1, permCyc3, Equiv.coe_fn_symm_mk, Matrix.smul_apply, Matrix.of_apply,
         smul_eq_mul, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
         Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two]
       first | ring1 | (
         ring_nf
         repeat (rw [s5_p2])
         ring1))
  · ext i j; simp only [mat3_mul_apply, Matrix.diagonal_mul, hC, Matrix.mul_diagonal]
    fin_cases i <;> fin_cases j <;>
      (simp only [icosaRaw2, permCyc3, Equiv.coe_fn_symm_mk, Matrix.smul_apply, Matrix.of_apply,
         smul_eq_mul, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
         Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two]
       first | ring1 | (
         ring_nf
         repeat (rw [s5_p2])
         ring1))
  · ext i j; simp only [matD1, diagUnitary, mat3_mul_apply, Matrix.diagonal_mul, hC,
      Matrix.mul_diagonal]
    fin_cases i <;> fin_cases j <;>
      (simp only [icosaRaw1, permCyc3, Equiv.coe_fn_symm_mk, Matrix.smul_apply, Matrix.of_apply,
         smul_eq_mul, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
         Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two]
       first | ring1 | (
         ring_nf
         repeat (rw [s5_p2])
         ring1))
  · ext i j; simp only [matD1, diagUnitary, mat3_mul_apply, Matrix.diagonal_mul, hC,
      Matrix.mul_diagonal]
    fin_cases i <;> fin_cases j <;>
      (simp only [icosaRaw2, permCyc3, Equiv.coe_fn_symm_mk, Matrix.smul_apply, Matrix.of_apply,
         smul_eq_mul, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
         Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two]
       first | ring1 | (
         ring_nf
         repeat (rw [s5_p2])
         ring1))

private lemma icosa_closure_finite :
    (SetLike.coe (Subgroup.closure (Set.range
      (![(matD1, matD1), (matCyc, matCyc), (icosaJ1, icosaJ2)] : Fin 3 → _)))).Finite := by
  -- Define the 4 Klein elements `K k` and 12 tetrahedral elements `T (k, r) = K k * C^r`
  let D2 : Matrix.unitaryGroup (Fin 3) ℂ :=
    diagUnitary ![-1, 1, -1] (fun i => by fin_cases i <;> norm_num)
  let D3 : Matrix.unitaryGroup (Fin 3) ℂ :=
    diagUnitary ![-1, -1, 1] (fun i => by fin_cases i <;> norm_num)
  let K : Fin 4 → Matrix.unitaryGroup (Fin 3) ℂ := ![1, matD1, D2, D3]
  let gD : Matrix.unitaryGroup (Fin 3) ℂ × Matrix.unitaryGroup (Fin 3) ℂ := (matD1, matD1)
  let gC : Matrix.unitaryGroup (Fin 3) ℂ × Matrix.unitaryGroup (Fin 3) ℂ := (matCyc, matCyc)
  let gJ : Matrix.unitaryGroup (Fin 3) ℂ × Matrix.unitaryGroup (Fin 3) ℂ := (icosaJ1, icosaJ2)
  let A4 : Fin 4 × Fin 3 → Matrix.unitaryGroup (Fin 3) ℂ × Matrix.unitaryGroup (Fin 3) ℂ :=
    fun p => (K p.1 * matCyc ^ p.2.val, K p.1 * matCyc ^ p.2.val)
  -- The 5 right coset representatives of `A_4` in `A_5`: `1`, `J`, `J * D1`, `J * D2`, `J * D3`
  -- (equivalently `1`, `J`, `J * C`, `J * C^2`, `J * D1 * J`)
  let R5 : Fin 5 → Matrix.unitaryGroup (Fin 3) ℂ × Matrix.unitaryGroup (Fin 3) ℂ :=
    ![1, gJ, gJ * gD, gJ * (D2, D2), gJ * (D3, D3)]
  let S60 : Set (Matrix.unitaryGroup (Fin 3) ℂ × Matrix.unitaryGroup (Fin 3) ℂ) :=
    Set.range fun q : (Fin 4 × Fin 3) × Fin 5 => A4 q.1 * R5 q.2
  -- Key icosahedral relations (verified simultaneously on both `J1` and `J2` using `hs5` only!)
  have check_pair : ∀ {x y : Matrix.unitaryGroup (Fin 3) ℂ × Matrix.unitaryGroup (Fin 3) ℂ},
      (x.1 : CMat 3 3) = (y.1 : CMat 3 3) → (x.2 : CMat 3 3) = (y.2 : CMat 3 3) → x = y :=
    fun h1 h2 => Prod.ext (Subtype.ext h1) (Subtype.ext h2)
  have hJ1_sq : icosaJ1 * icosaJ1 = 1 := Subtype.ext icosaRaw1_sq
  have hJ2_sq : icosaJ2 * icosaJ2 = 1 := Subtype.ext icosaRaw2_sq
  have hJ2 : gJ * gJ = 1 := Prod.ext hJ1_sq hJ2_sq
  -- First, `A4` is closed under left multiplication: `A4 p1 * A4 p2 ∈ range A4`
  have hA4_mul : ∀ p1 p2, ∃ p3, A4 p1 * A4 p2 = A4 p3 := by
    have hKmul : ∀ a b : Fin 4, ∃ c : Fin 4, K a * K b = K c := fun a b => by
      have h : ∀ u v : Fin 4, (u = 0 → K u * K v = K v) ∧
          (v = 0 → K u * K v = K u) ∧ (u = v → K u * K v = K 0) := fun u v =>
        ⟨fun hu => by subst hu; simp [K], fun hv => by subst hv; simp [K],
         fun huv => by subst huv; apply Subtype.ext; ext i j; fin_cases u <;> fin_cases i <;>
           fin_cases j <;> simp [K, matD1, D2, D3, diagUnitary]⟩
      fin_cases a <;> fin_cases b
      · exact ⟨0, by simp [K]⟩
      · exact ⟨1, by simp [K]⟩
      · exact ⟨2, by simp [K]⟩
      · exact ⟨3, by simp [K]⟩
      · exact ⟨1, by simp [K]⟩
      · exact ⟨0, (h 1 1).2.2 rfl⟩
      · exact ⟨3, Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;>
          simp [K, matD1, D2, D3, diagUnitary])⟩
      · exact ⟨2, Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;>
          simp [K, matD1, D2, D3, diagUnitary])⟩
      · exact ⟨2, by simp [K]⟩
      · exact ⟨3, Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;>
          simp [K, matD1, D2, D3, diagUnitary])⟩
      · exact ⟨0, (h 2 2).2.2 rfl⟩
      · exact ⟨1, Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;>
          simp [K, matD1, D2, D3, diagUnitary])⟩
      · exact ⟨3, by simp [K]⟩
      · exact ⟨2, Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;>
          simp [K, matD1, D2, D3, diagUnitary])⟩
      · exact ⟨1, Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;>
          simp [K, matD1, D2, D3, diagUnitary])⟩
      · exact ⟨0, (h 3 3).2.2 rfl⟩
    have hCK : ∀ (r : Fin 3) (b : Fin 4), ∃ b' : Fin 4,
        matCyc ^ r.val * K b = K b' * matCyc ^ r.val := by
      have h1 : ∀ b : Fin 4, ∃ b' : Fin 4, matCyc * K b = K b' * matCyc := fun b => by
        fin_cases b
        · exact ⟨0, by simp [K]⟩
        · exact ⟨2, Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;>
            simp [K, matCyc, matD1, D2, permUnitary, permCyc3, diagUnitary, Matrix.mul_apply,
              Fin.sum_univ_three])⟩
        · exact ⟨3, Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;>
            simp [K, matCyc, D2, D3, permUnitary, permCyc3, diagUnitary, Matrix.mul_apply,
              Fin.sum_univ_three])⟩
        · exact ⟨1, Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;>
            simp [K, matCyc, D3, matD1, permUnitary, permCyc3, diagUnitary, Matrix.mul_apply,
              Fin.sum_univ_three])⟩
      intro r b
      fin_cases r
      · exact ⟨b, by simp⟩
      · simpa using h1 b
      · obtain ⟨b1, hb1⟩ := h1 b
        obtain ⟨b2, hb2⟩ := h1 b1
        exact ⟨b2, by rw [sq, mul_assoc, hb1, ← mul_assoc, hb2, mul_assoc]⟩
    have hC3 : matCyc ^ 3 = 1 := Subtype.ext (by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [matCyc, permUnitary, permCyc3, pow_succ, Matrix.mul_apply, Fin.sum_univ_three])
    rintro ⟨a1, r1⟩ ⟨a2, r2⟩
    obtain ⟨a2', ha2'⟩ := hCK r1 a2
    obtain ⟨a3, ha3⟩ := hKmul a1 a2'
    let r3 : Fin 3 := ⟨(r1.val + r2.val) % 3, Nat.mod_lt _ (by norm_num)⟩
    have hr3 : matCyc ^ r1.val * matCyc ^ r2.val = matCyc ^ r3.val := by
      rw [← pow_add]
      have hC4 : matCyc ^ 4 = matCyc := by
        rw [pow_succ, hC3, one_mul]
      fin_cases r1 <;> fin_cases r2
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact hC3
      · rfl
      · exact hC3
      · simpa [r3] using hC4
    refine ⟨(a3, r3), Prod.ext ?_ ?_⟩ <;>
      calc K a1 * matCyc ^ r1.val * (K a2 * matCyc ^ r2.val)
          = K a1 * (matCyc ^ r1.val * K a2) * matCyc ^ r2.val := by simp only [mul_assoc]
        _ = (K a1 * K a2') * (matCyc ^ r1.val * matCyc ^ r2.val) := by
            rw [ha2']; simp only [mul_assoc]
        _ = K a3 * matCyc ^ r3.val := by rw [ha3, hr3]
  have hS60_left : ∀ p, ∀ x ∈ S60, A4 p * x ∈ S60 := by
    rintro p _ ⟨⟨p0, r0⟩, rfl⟩
    obtain ⟨p', hp'⟩ := hA4_mul p p0
    exact ⟨(p', r0), by rw [← mul_assoc, hp']⟩
  -- Coset multiplication identities for `gJ = (15)(34)` against `A_4 = ⟨gD, gC⟩` across the
  -- five right-coset representatives `R5 = [1, gJ, gJ * gD, gJ * (D2, D2), gJ * (D3, D3)]`.
  obtain ⟨⟨hrc1a, hrc1b⟩, ⟨hrc2a, hrc2b⟩, ⟨hrc3a, hrc3b⟩, ⟨hrc4a, hrc4b⟩⟩ := icosa_raw_cosets
  have hJDJ : gJ * gD * gJ = A4 (1, 0) * R5 2 :=
    check_pair (by simpa [gJ, gD, A4, R5, K, icosaJ1, mul_assoc] using hrc1a)
      (by simpa [gJ, gD, A4, R5, K, icosaJ2, mul_assoc] using hrc1b)
  have hA4_32 : A4 (3, 2) = (D3 * (matCyc * matCyc), D3 * (matCyc * matCyc)) := by
    change (K 3 * matCyc ^ 2, K 3 * matCyc ^ 2) = _; rw [sq]; rfl
  have hA4_21 : A4 (2, 1) = (D2 * matCyc, D2 * matCyc) := by
    change (K 2 * matCyc ^ 1, K 2 * matCyc ^ 1) = _; rw [pow_one]; rfl
  have hA4_12 : A4 (1, 2) = (matD1 * (matCyc * matCyc), matD1 * (matCyc * matCyc)) := by
    change (K 1 * matCyc ^ 2, K 1 * matCyc ^ 2) = _; rw [sq]; rfl
  have hR5_4 : R5 4 = gJ * (D3, D3) := rfl
  have hR5_3 : R5 3 = gJ * (D2, D2) := rfl
  have hJC : gJ * gC = A4 (3, 2) * R5 4 := by
    rw [hA4_32, hR5_4]
    exact check_pair (by simpa [gJ, gC, D3, diagUnitary, icosaJ1, mul_assoc] using hrc2a)
      (by simpa [gJ, gC, D3, diagUnitary, icosaJ2, mul_assoc] using hrc2b)
  have hJD2J : gJ * (D2, D2) * gJ = A4 (2, 1) * R5 4 := by
    rw [hA4_21, hR5_4]
    exact check_pair (by simpa [gJ, D2, D3, diagUnitary, icosaJ1, mul_assoc] using hrc3a)
      (by simpa [gJ, D2, D3, diagUnitary, icosaJ2, mul_assoc] using hrc3b)
  have hJD3J : gJ * (D3, D3) * gJ = A4 (1, 2) * R5 3 := by
    rw [hA4_12, hR5_3]
    exact check_pair (by simpa [gJ, D2, D3, diagUnitary, icosaJ1, mul_assoc] using hrc4a)
      (by simpa [gJ, D2, D3, diagUnitary, icosaJ2, mul_assoc] using hrc4b)
  have hD11 : matD1 * matD1 = 1 := Subtype.ext (by
    change (matD1 : CMat 3 3) * (matD1 : CMat 3 3) = 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [matD1, diagUnitary])
  have hD21 : D2 * matD1 = D3 := Subtype.ext (by
    change (D2 : CMat 3 3) * (matD1 : CMat 3 3) = (D3 : CMat 3 3)
    ext i j; fin_cases i <;> fin_cases j <;> simp [D2, D3, matD1, diagUnitary])
  have hD31 : D3 * matD1 = D2 := Subtype.ext (by
    change (D3 : CMat 3 3) * (matD1 : CMat 3 3) = (D2 : CMat 3 3)
    ext i j; fin_cases i <;> fin_cases j <;> simp [D2, D3, matD1, diagUnitary])
  have hR5_D : ∀ r : Fin 5, R5 r * gD ∈ S60 := fun r => by
    fin_cases r
    · exact ⟨((1, 0), 0), by simp [A4, R5, K, gD]⟩
    · exact ⟨((0, 0), 2), by simp [A4, R5, K]⟩
    · exact ⟨((0, 0), 1), by simp [A4, R5, K, gD, mul_assoc, Prod.ext_iff, hD11]⟩
    · exact ⟨((0, 0), 4), by simp [A4, R5, K, gD, mul_assoc, Prod.ext_iff, hD21]⟩
    · exact ⟨((0, 0), 3), by simp [A4, R5, K, gD, mul_assoc, Prod.ext_iff, hD31]⟩
  have hR5_J : ∀ r : Fin 5, R5 r * gJ ∈ S60 := fun r => by
    fin_cases r
    · exact ⟨((0, 0), 1), by simp [A4, R5, K]⟩
    · exact ⟨((0, 0), 0), by simp [A4, R5, K, hJ2]⟩
    · exact ⟨((1, 0), 2), hJDJ.symm⟩
    · exact ⟨((2, 1), 4), hJD2J.symm⟩
    · exact ⟨((1, 2), 3), hJD3J.symm⟩
  have hR5_C : ∀ r : Fin 5, R5 r * gC ∈ S60 := fun r => by
    have h1C : matD1 * matCyc = matCyc * D3 := Subtype.ext (by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [matD1, D3, matCyc, permUnitary, permCyc3, diagUnitary, Matrix.mul_apply,
          Fin.sum_univ_three])
    have h2C : D2 * matCyc = matCyc * matD1 := Subtype.ext (by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [D2, matD1, matCyc, permUnitary, permCyc3, diagUnitary, Matrix.mul_apply,
          Fin.sum_univ_three])
    have h3C : D3 * matCyc = matCyc * D2 := Subtype.ext (by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [D3, D2, matCyc, permUnitary, permCyc3, diagUnitary, Matrix.mul_apply,
          Fin.sum_univ_three])
    have hD33 : D3 * D3 = 1 := Subtype.ext (by
      change (D3 : CMat 3 3) * (D3 : CMat 3 3) = 1
      ext i j; fin_cases i <;> fin_cases j <;> simp [D3, diagUnitary])
    have hD32 : D3 * D2 = matD1 := Subtype.ext (by
      change (D3 : CMat 3 3) * (D2 : CMat 3 3) = (matD1 : CMat 3 3)
      ext i j; fin_cases i <;> fin_cases j <;> simp [D2, D3, matD1, diagUnitary])
    fin_cases r
    · exact ⟨((0, 1), 0), by simp [A4, R5, K, gC]⟩
    · exact ⟨((3, 2), 4), hJC.symm⟩
    · have : R5 2 * gC = A4 (3, 2) * R5 1 := by
        calc gJ * gD * gC = gJ * (gC * (D3, D3)) := by simp [gD, gC, mul_assoc, h1C]
          _ = (gJ * gC) * (D3, D3) := by rw [mul_assoc]
          _ = A4 (3, 2) * (gJ * (D3 * D3, D3 * D3)) := by rw [hJC]; simp [R5, mul_assoc]
          _ = A4 (3, 2) * R5 1 := by simp [hD33, R5]
      exact ⟨((3, 2), 1), this.symm⟩
    · have : R5 3 * gC = A4 (3, 2) * R5 3 := by
        calc gJ * (D2, D2) * gC = (gJ * gC) * gD := by simp [gD, gC, mul_assoc, h2C]
          _ = A4 (3, 2) * (gJ * (D3 * matD1, D3 * matD1)) := by rw [hJC]; simp [R5, gD, mul_assoc]
          _ = A4 (3, 2) * R5 3 := by simp [hD31, R5]
      exact ⟨((3, 2), 3), this.symm⟩
    · have : R5 4 * gC = A4 (3, 2) * R5 2 := by
        calc gJ * (D3, D3) * gC = (gJ * gC) * (D2, D2) := by simp [gC, mul_assoc, h3C]
          _ = A4 (3, 2) * (gJ * (D3 * D2, D3 * D2)) := by rw [hJC]; simp [R5, mul_assoc]
          _ = A4 (3, 2) * R5 2 := by simp [hD32, R5, gD]
      exact ⟨((3, 2), 2), this.symm⟩
  have hmulD : ∀ x ∈ S60, x * gD ∈ S60 := by
    rintro _ ⟨⟨p, r⟩, rfl⟩; rw [mul_assoc]; exact hS60_left p _ (hR5_D r)
  have hmulC : ∀ x ∈ S60, x * gC ∈ S60 := by
    rintro _ ⟨⟨p, r⟩, rfl⟩; rw [mul_assoc]; exact hS60_left p _ (hR5_C r)
  have hmulJ : ∀ x ∈ S60, x * gJ ∈ S60 := by
    rintro _ ⟨⟨p, r⟩, rfl⟩; rw [mul_assoc]; exact hS60_left p _ (hR5_J r)
  have hDinv : gD⁻¹ = gD := inv_eq_of_mul_eq_one_right (Prod.ext hD11 hD11)
  have hCinv : gC⁻¹ = gC * gC := inv_eq_of_mul_eq_one_right (by
    have hC3' : matCyc * (matCyc * matCyc) = 1 := Subtype.ext (by
      change (matCyc : CMat 3 3) * ((matCyc : CMat 3 3) * (matCyc : CMat 3 3)) = 1
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [matCyc, permUnitary, permCyc3, mat3_mul_apply])
    exact Prod.ext hC3' hC3')
  have hJinv : gJ⁻¹ = gJ := inv_eq_of_mul_eq_one_right hJ2
  let Mstab : Subgroup (Matrix.unitaryGroup (Fin 3) ℂ × Matrix.unitaryGroup (Fin 3) ℂ) :=
    { carrier := {z | (∀ x ∈ S60, x * z ∈ S60) ∧ (∀ x ∈ S60, x * z⁻¹ ∈ S60)}
      one_mem' := ⟨fun x hx => by simpa using hx, fun x hx => by simpa using hx⟩
      mul_mem' := fun {u v} hu hv =>
        ⟨fun x hx => by rw [← mul_assoc]; exact hv.1 _ (hu.1 x hx),
         fun x hx => by rw [mul_inv_rev, ← mul_assoc]; exact hu.2 _ (hv.2 x hx)⟩
      inv_mem' := fun {u} hu => ⟨hu.2, fun x hx => by rw [inv_inv]; exact hu.1 x hx⟩ }
  have hle : Subgroup.closure (Set.range (![gD, gC, gJ] : Fin 3 → _)) ≤ Mstab := by
    rw [Subgroup.closure_le]
    rintro _ ⟨t, rfl⟩; fin_cases t
    · exact ⟨hmulD, fun x hx => by change x * gD⁻¹ ∈ S60; rw [hDinv]; exact hmulD x hx⟩
    · exact ⟨hmulC, fun x hx => by
        change x * gC⁻¹ ∈ S60; rw [hCinv, ← mul_assoc]; exact hmulC _ (hmulC x hx)⟩
    · exact ⟨hmulJ, fun x hx => by change x * gJ⁻¹ ∈ S60; rw [hJinv]; exact hmulJ x hx⟩
  have h1S : (1 : Matrix.unitaryGroup (Fin 3) ℂ × Matrix.unitaryGroup (Fin 3) ℂ) ∈ S60 :=
    ⟨((0, 0), 0), by simp [A4, R5, K]⟩
  have hS60_fin : S60.Finite := Set.finite_range _
  refine hS60_fin.subset fun z hz => ?_
  have := (hle hz).1 1 h1S
  rwa [one_mul] at this

/-- Realize `(3, 3, 4)` via the 4D irreducible summand of `3 (x) 3'` for `A_5`. -/
private noncomputable def icosaB4 : Fin 4 → CMat 3 3 :=
  let s5 : ℂ := ((Real.sqrt 5 : ℝ) : ℂ)
  let r3 : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)⁻¹
  let r60 : ℂ := ((Real.sqrt 60 : ℝ) : ℂ)⁻¹
  let α : ℂ := (5 - s5) * r60
  let β : ℂ := (5 + s5) * r60
  ![r3 • (1 : CMat 3 3),
    β • Matrix.single 1 0 (1 : ℂ) + α • Matrix.single 0 1 (1 : ℂ),
    β • Matrix.single 2 1 (1 : ℂ) + α • Matrix.single 1 2 (1 : ℂ),
    β • Matrix.single 0 2 (1 : ℂ) + α • Matrix.single 2 0 (1 : ℂ)]

private lemma icosaB4_J :
    let c15 : ℂ := (15 * 2⁻¹) * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 60 : ℝ) : ℂ)⁻¹
    matAct icosaJ1 icosaJ2 (icosaB4 0) =
      (-4⁻¹ : ℂ) • icosaB4 0 + (-c15) • icosaB4 1 + (-c15) • icosaB4 2 + c15 • icosaB4 3 ∧
    matAct icosaJ1 icosaJ2 (icosaB4 1) =
      (-c15) • icosaB4 0 + (-4⁻¹ : ℂ) • icosaB4 1 + (-4⁻¹ : ℂ) • icosaB4 2 +
        (-3 * 4⁻¹ : ℂ) • icosaB4 3 ∧
    matAct icosaJ1 icosaJ2 (icosaB4 2) =
      (-c15) • icosaB4 0 + (-4⁻¹ : ℂ) • icosaB4 1 + (3 * 4⁻¹ : ℂ) • icosaB4 2 +
        (4⁻¹ : ℂ) • icosaB4 3 ∧
    matAct icosaJ1 icosaJ2 (icosaB4 3) =
      c15 • icosaB4 0 + (-3 * 4⁻¹ : ℂ) • icosaB4 1 + (4⁻¹ : ℂ) • icosaB4 2 +
        (-4⁻¹ : ℂ) • icosaB4 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (refine Matrix.ext fun i j => (matAct_icosa_apply _ i j).trans ?_
     simp only [icosaB4, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, vec4_2, vec4_3,
       Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.single_apply, smul_eq_mul]
     fin_cases i <;> fin_cases j <;>
       (simp only [icosaRaw1, icosaRaw2, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
          Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, and_self,
          and_false, false_and, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two,
          mul_zero, zero_mul, add_zero, zero_add]
        repeat (rw [r60_eq])
        repeat (rw [r3_eq])
        first | ring1 | (
          ring_nf
          simp only [s3_p3, s5_p2, s5_p3, s5_p4]
          ring1)))

private lemma icosaB4_ortho (k l : Fin 4) :
    matIP (icosaB4 k) (icosaB4 l) = if k = l then 1 else 0 := by
  fin_cases k <;> fin_cases l <;>
    (simp only [icosaB4, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
       Matrix.cons_val_zero, Matrix.cons_val_one, vec4_2, vec4_3, matIP_eq_sum,
       Fin.sum_univ_three, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
       Matrix.single_apply, smul_eq_mul, and_self, and_false, false_and, ↓reduceIte,
       star_add, star_sub, star_mul, star_inv₀, Complex.star_def, map_ofNat, map_one, map_zero]
     try simp only [Complex.conj_ofReal]
     repeat (rw [r60_eq])
     repeat (rw [r3_eq])
     first | ring1 | (
       ring_nf
       repeat (rw [s3_p2])
       repeat (rw [s5_p2])
       repeat (rw [s5_p4])
       ring1))

private lemma realize_3_3_4 : RealizableAux 3 3 4 := by
  let ga : Fin 3 → Matrix.unitaryGroup (Fin 3) ℂ := ![matD1, matCyc, icosaJ1]
  let gb : Fin 3 → Matrix.unitaryGroup (Fin 3) ℂ := ![matD1, matCyc, icosaJ2]
  have hset : (Set.range fun t : Fin 3 => (ga t, gb t)) =
      Set.range ![(matD1, matD1), (matCyc, matCyc), (icosaJ1, icosaJ2)] := by
    ext x; constructor
    · rintro ⟨t, rfl⟩; fin_cases t; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
    · rintro ⟨t, rfl⟩; fin_cases t; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  have hfin :
      (SetLike.coe (Subgroup.closure (Set.range fun t : Fin 3 => (ga t, gb t)))).Finite := by
    rw [hset]; exact icosa_closure_finite
  let B : Fin 4 → CMat 3 3 := icosaB4
  have hBo : ∀ k l : Fin 4, matIP (B k) (B l) = if k = l then 1 else 0 := icosaB4_ortho
  let c15 : ℂ := (15 * 2⁻¹) * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 60 : ℝ) : ℂ)⁻¹
  have hD1B : matAct matD1 matD1 (B 0) = B 0 ∧ matAct matD1 matD1 (B 1) = -B 1 ∧
      matAct matD1 matD1 (B 2) = B 2 ∧ matAct matD1 matD1 (B 3) = -B 3 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (ext i j; fin_cases i <;> fin_cases j <;>
        simp [matAct, matD1, diagUnitary, B, icosaB4, Matrix.mul_apply, Fin.sum_univ_three])
  have hCB : matAct matCyc matCyc (B 0) = B 0 ∧ matAct matCyc matCyc (B 1) = B 2 ∧
      matAct matCyc matCyc (B 2) = B 3 ∧ matAct matCyc matCyc (B 3) = B 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (ext i j; rw [matAct_matCyc_apply]
       fin_cases i <;> fin_cases j <;> simp [B, icosaB4, permCyc3])
  have hJB0 : matAct icosaJ1 icosaJ2 (B 0) =
      (-4⁻¹ : ℂ) • B 0 + (-c15) • B 1 + (-c15) • B 2 + c15 • B 3 := icosaB4_J.1
  have hJB1 : matAct icosaJ1 icosaJ2 (B 1) =
      (-c15) • B 0 + (-4⁻¹ : ℂ) • B 1 + (-4⁻¹ : ℂ) • B 2 + (-3 * 4⁻¹ : ℂ) • B 3 := icosaB4_J.2.1
  have hJB2 : matAct icosaJ1 icosaJ2 (B 2) =
      (-c15) • B 0 + (-4⁻¹ : ℂ) • B 1 + (3 * 4⁻¹ : ℂ) • B 2 + (4⁻¹ : ℂ) • B 3 := icosaB4_J.2.2.1
  have hJB3 : matAct icosaJ1 icosaJ2 (B 3) =
      c15 • B 0 + (-3 * 4⁻¹ : ℂ) • B 1 + (4⁻¹ : ℂ) • B 2 + (-4⁻¹ : ℂ) • B 3 := icosaB4_J.2.2.2
  let W := Submodule.span ℂ (Set.range B)
  have hBW : ∀ k, B k ∈ W := fun k => Submodule.subset_span ⟨k, rfl⟩
  have hlin4 : ∀ a0 a1 a2 a3 : ℂ, a0 • B 0 + a1 • B 1 + a2 • B 2 + a3 • B 3 ∈ W :=
    fun a0 a1 a2 a3 => W.add_mem (W.add_mem (W.add_mem (W.smul_mem a0 (hBW 0))
      (W.smul_mem a1 (hBW 1))) (W.smul_mem a2 (hBW 2))) (W.smul_mem a3 (hBW 3))
  have hBgen : ∀ t : Fin 3, ∀ k : Fin 4, matAct (ga t) (gb t) (B k) ∈ W := fun t k => by
    fin_cases t <;> fin_cases k <;>
      simp only [ga, gb, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two, hD1B, hCB, hJB0, hJB1, hJB2, hJB3]
    exacts [hBW 0, W.neg_mem (hBW 1), hBW 2, W.neg_mem (hBW 3), hBW 0, hBW 2, hBW 3, hBW 1,
      hlin4 _ _ _ _, hlin4 _ _ _ _, hlin4 _ _ _ _, hlin4 _ _ _ _]
  refine realize_from_gens ga gb hfin B hBo hBgen
    ⟨by norm_num, fun S hS => irred_of_D1_Cyc (hS 0) (hS 1)⟩
    ⟨by norm_num, fun S hS => irred_of_D1_Cyc (hS 0) (hS 1)⟩
    ⟨by norm_num, fun S hSle hS => ?_⟩
  by_cases hbot : S = ⊥
  · exact Or.inl hbot
  · right
    have hc15_ne : c15 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num)
      (inv_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num))))))
      (inv_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))))
    -- Under `D1` and `C`, `W = C B0 ⊕ span{B1, B2, B3}` where `D1` has signs `(+, -, +, -)`.
    -- Project onto the `-1` eigenspace of `D1` (`span{B1, B3}`) and conjugate by `C` to isolate
    -- a single `B1`, hence `B1, B2, B3`, and then `J(B1)` yields `B0`!
    have hS0 : ∀ Z ∈ S, matAct matD1 matD1 Z ∈ S := hS 0
    have hS1 : ∀ Z ∈ S, matAct matCyc matCyc Z ∈ S := hS 1
    have hS2 : ∀ Z ∈ S, matAct icosaJ1 icosaJ2 Z ∈ S := hS 2
    have hactD : ∀ x : Fin 4 → ℂ, matAct matD1 matD1 (∑ k, x k • B k) =
        x 0 • B 0 - x 1 • B 1 + x 2 • B 2 - x 3 • B 3 := fun x => by
      simp only [Fin.sum_univ_four, matAct, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
      change x 0 • matAct matD1 matD1 (B 0) + x 1 • matAct matD1 matD1 (B 1) +
        x 2 • matAct matD1 matD1 (B 2) + x 3 • matAct matD1 matD1 (B 3) = _
      rw [hD1B.1, hD1B.2.1, hD1B.2.2.1, hD1B.2.2.2]
      ext i j; simp [smul_eq_mul]; ring
    have hactC : ∀ x : Fin 4 → ℂ, matAct matCyc matCyc (∑ k, x k • B k) =
        x 0 • B 0 + x 3 • B 1 + x 1 • B 2 + x 2 • B 3 := fun x => by
      simp only [Fin.sum_univ_four, matAct, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
      change x 0 • matAct matCyc matCyc (B 0) + x 1 • matAct matCyc matCyc (B 1) +
        x 2 • matAct matCyc matCyc (B 2) + x 3 • matAct matCyc matCyc (B 3) = _
      rw [hCB.1, hCB.2.1, hCB.2.2.1, hCB.2.2.2]
      ext i j; simp [smul_eq_mul]; ring
    have hB1_of : ∀ x : Fin 4 → ℂ, ∑ k, x k • B k ∈ S → x 1 ≠ 0 → B 1 ∈ S := by
      intro x hx hx1
      let Y1 := (∑ k, x k • B k) - matAct matD1 matD1 (∑ k, x k • B k)
      have hY1S : Y1 ∈ S := S.sub_mem hx (hS0 _ hx)
      have hY1 : Y1 = ∑ k, (![0, 2 * x 1, 0, 2 * x 3] k) • B k := by
        dsimp only [Y1]; rw [hactD, Fin.sum_univ_four, Fin.sum_univ_four]
        dsimp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, vec4_2, vec4_3]
        ext i j; simp [smul_eq_mul]; try ring
      rw [hY1] at hY1S
      let Y2 := matAct matCyc matCyc (∑ k, (![0, 2 * x 1, 0, 2 * x 3] k) • B k)
      have hY2S : Y2 ∈ S := hS1 _ hY1S
      have hY2 : Y2 = ∑ k, (![0, 2 * x 3, 2 * x 1, 0] k) • B k := by
        dsimp only [Y2]; rw [hactC, Fin.sum_univ_four]
        dsimp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, vec4_2, vec4_3]
      rw [hY2] at hY2S
      let Y3 := (∑ k, (![0, 2 * x 3, 2 * x 1, 0] k) • B k) +
        matAct matD1 matD1 (∑ k, (![0, 2 * x 3, 2 * x 1, 0] k) • B k)
      have hY3S : Y3 ∈ S := S.add_mem hY2S (hS0 _ hY2S)
      have hY3 : Y3 = (4 * x 1) • B 2 := by
        dsimp only [Y3]; rw [hactD, Fin.sum_univ_four]
        dsimp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, vec4_2, vec4_3]
        ext i j; simp [smul_eq_mul]; try ring
      rw [hY3] at hY3S
      have hne : 4 * x 1 ≠ 0 := mul_ne_zero (by norm_num) hx1
      have hB2S : B 2 ∈ S := by
        have hsm := S.smul_mem (4 * x 1)⁻¹ hY3S
        rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hsm
      have hB3S : B 3 ∈ S := by simpa [hCB.2.2.1] using hS1 (B 2) hB2S
      simpa [hCB.2.2.2] using hS1 (B 3) hB3S
    obtain ⟨X, hXS, hX0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hSle hXS)
    have hB1S : B 1 ∈ S := by
      by_cases h1 : x 1 ≠ 0
      · exact hB1_of x hXS h1
      · by_cases h3 : x 3 ≠ 0
        · have hm := hS1 _ hXS; rw [hactC] at hm
          exact hB1_of ![x 0, x 3, x 1, x 2] (by simpa [Fin.sum_univ_four, add_assoc] using hm) h3
        · by_cases h2 : x 2 ≠ 0
          · have hm := hS1 _ hXS; rw [hactC] at hm
            have hm2 := hS1 (∑ k, (![x 0, x 3, x 1, x 2] k) • B k)
              (by simpa [Fin.sum_univ_four, add_assoc] using hm)
            rw [hactC] at hm2
            exact hB1_of ![x 0, x 2, x 3, x 1]
              (by simpa [Fin.sum_univ_four, add_assoc] using hm2) h2
          · have h0 : x 0 ≠ 0 := fun h0 => hX0 (by
              simp [Fin.sum_univ_four, h0, not_not.mp h1, not_not.mp h2, not_not.mp h3])
            have hB0S : B 0 ∈ S := by
              have : ∑ k, x k • B k = x 0 • B 0 := by
                simp [Fin.sum_univ_four, not_not.mp h1, not_not.mp h2, not_not.mp h3]
              rw [this] at hXS
              have hsm := S.smul_mem (x 0)⁻¹ hXS
              rwa [smul_smul, inv_mul_cancel₀ h0, one_smul] at hsm
            have hJS := hS2 (B 0) hB0S
            rw [hJB0] at hJS
            exact hB1_of ![-4⁻¹, -c15, -c15, c15]
              (by simpa [Fin.sum_univ_four, add_assoc] using hJS) (neg_ne_zero.mpr hc15_ne)
    have hB2S : B 2 ∈ S := by simpa [hCB.2.1] using hS1 (B 1) hB1S
    have hB3S : B 3 ∈ S := by simpa [hCB.2.2.1] using hS1 (B 2) hB2S
    have hB0S : B 0 ∈ S := by
      have hJS := hS2 (B 1) hB1S
      rw [hJB1] at hJS
      have hm : (-c15) • B 0 ∈ S := by
        have := S.add_mem (S.add_mem (S.add_mem hJS (S.smul_mem (4⁻¹ : ℂ) hB1S))
          (S.smul_mem (4⁻¹ : ℂ) hB2S)) (S.smul_mem (3 * 4⁻¹ : ℂ) hB3S)
        convert this using 1
        ext i j; simp [smul_eq_mul]; ring
      have hne : -c15 ≠ 0 := neg_ne_zero.mpr hc15_ne
      have hsm := S.smul_mem (-c15)⁻¹ hm
      rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hsm
    refine le_antisymm hSle (Submodule.span_le.mpr ?_)
    rintro _ ⟨k, rfl⟩; fin_cases k <;> assumption

/-- Realize `(3, 3, 5)` via the complementary 5D irreducible summand of `3 (x) 3'` for `A_5`. -/
private noncomputable def icosaB5 : Fin 5 → CMat 3 3 :=
  let r2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  let r3 : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)⁻¹
  let r5 : ℂ := ((Real.sqrt 5 : ℝ) : ℂ)⁻¹
  let r6 : ℂ := r2 * r3
  let r60 : ℂ := (2⁻¹ : ℂ) * r3 * r5
  let s5 : ℂ := ((Real.sqrt 5 : ℝ) : ℂ)
  let α : ℂ := (5 - s5) * r60
  let β : ℂ := (5 + s5) * r60
  ![r2 • (Matrix.single 0 0 (1 : ℂ) - Matrix.single 1 1 (1 : ℂ)),
    r6 • (Matrix.single 0 0 (1 : ℂ) + Matrix.single 1 1 (1 : ℂ) -
      (2 : ℂ) • Matrix.single 2 2 (1 : ℂ)),
    α • Matrix.single 1 0 (1 : ℂ) - β • Matrix.single 0 1 (1 : ℂ),
    α • Matrix.single 2 1 (1 : ℂ) - β • Matrix.single 1 2 (1 : ℂ),
    α • Matrix.single 0 2 (1 : ℂ) - β • Matrix.single 2 0 (1 : ℂ)]

private lemma icosaB5_J_01 :
    let r2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    let r3 : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)⁻¹
    let s3 : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)
    let c34 : ℂ := s3 * 4⁻¹
    let c38 : ℂ := (3 * 2⁻¹) * (r2 * r3)
    let c18 : ℂ := (2⁻¹ : ℂ) * r2
    matAct icosaJ1 icosaJ2 (icosaB5 0) =
      (4⁻¹ : ℂ) • icosaB5 0 + c34 • icosaB5 1 + (-c38) • icosaB5 2 + c38 • icosaB5 3 ∧
    matAct icosaJ1 icosaJ2 (icosaB5 1) =
      c34 • icosaB5 0 + (-4⁻¹ : ℂ) • icosaB5 1 + c18 • icosaB5 2 + c18 • icosaB5 3 +
        r2 • icosaB5 4 := by
  refine ⟨?_, ?_⟩ <;>
    (refine Matrix.ext fun i j => (matAct_icosa_apply _ i j).trans ?_
     simp only [icosaB5, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, vec5_2, vec5_3,
       vec5_4, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply,
       smul_eq_mul]
     fin_cases i <;> fin_cases j <;>
       (simp only [icosaRaw1, icosaRaw2, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
          Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, and_self,
          and_false, false_and, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two,
          mul_zero, add_zero, zero_add]
        repeat (rw [r2_eq])
        repeat (rw [r3_eq])
        repeat (rw [r5_eq])
        first | ring1 | (
          ring_nf
          repeat (rw [s3_p2])
          repeat (rw [s5_p2])
          ring1)))

private lemma icosaB5_J_4 :
    let r2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    matAct icosaJ1 icosaJ2 (icosaB5 4) =
      r2 • icosaB5 1 + (-2⁻¹ : ℂ) • icosaB5 3 + (2⁻¹ : ℂ) • icosaB5 4 := by
  refine Matrix.ext fun i j => (matAct_icosa_apply _ i j).trans ?_
  simp only [icosaB5, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, vec5_3, vec5_4,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    (simp only [icosaRaw1, icosaRaw2, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
       Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, and_self,
       and_false, false_and, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two,
       mul_zero, add_zero, zero_add]
     repeat (rw [r2_eq])
     repeat (rw [r3_eq])
     repeat (rw [r5_eq])
     first | ring1 | (
       ring_nf
       repeat (rw [s2_p2])
       repeat (rw [s5_p2]); repeat (rw [s5_p3])
       repeat (rw [s5_p4])
       ring1))

private lemma icosaB5_J_23 :
    let r2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    let r3 : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)⁻¹
    let c38 : ℂ := (3 * 2⁻¹) * (r2 * r3)
    let c18 : ℂ := (2⁻¹ : ℂ) * r2
    matAct icosaJ1 icosaJ2 (icosaB5 2) =
      (-c38) • icosaB5 0 + c18 • icosaB5 1 + (2⁻¹ : ℂ) • icosaB5 2 + (2⁻¹ : ℂ) • icosaB5 3 ∧
    matAct icosaJ1 icosaJ2 (icosaB5 3) =
      c38 • icosaB5 0 + c18 • icosaB5 1 + (2⁻¹ : ℂ) • icosaB5 2 + (-2⁻¹ : ℂ) • icosaB5 4 := by
  refine ⟨?_, ?_⟩ <;>
    (refine Matrix.ext fun i j => (matAct_icosa_apply _ i j).trans ?_
     simp only [icosaB5, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, vec5_2, vec5_3,
       vec5_4, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply,
       smul_eq_mul]
     fin_cases i <;> fin_cases j <;>
       (simp only [icosaRaw1, icosaRaw2, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
          Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, and_self,
          and_false, false_and, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two,
          mul_zero, add_zero, zero_add]
        repeat (rw [r2_eq])
        repeat (rw [r3_eq])
        repeat (rw [r5_eq])
        first | ring1 | (
          ring_nf
          repeat (rw [s2_p2])
          repeat (rw [s5_p2]); repeat (rw [s5_p3])
          repeat (rw [s5_p4])
          ring1)))

private lemma icosaB5_ortho (k l : Fin 5) :
    matIP (icosaB5 k) (icosaB5 l) = if k = l then 1 else 0 := by
  fin_cases k <;> fin_cases l <;>
    (simp only [icosaB5, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
       Matrix.cons_val_zero, Matrix.cons_val_one, vec5_2, vec5_3, vec5_4, matIP_eq_sum,
       Fin.sum_univ_three, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
       Matrix.single_apply, smul_eq_mul, and_self, and_false, false_and, ↓reduceIte,
       star_add, star_sub, star_mul, star_inv₀, Complex.star_def, map_ofNat, map_one, map_zero]
     try simp only [Complex.conj_ofReal]
     repeat (rw [r2_eq])
     repeat (rw [r3_eq])
     repeat (rw [r5_eq])
     first | ring1 | (
       ring_nf
       repeat (rw [s2_p2])
       repeat (rw [s3_p2])
       repeat (rw [s5_p2])
       repeat (rw [s5_p4])
       ring1))

private lemma realize_3_3_5 : RealizableAux 3 3 5 := by
  let ga : Fin 3 → Matrix.unitaryGroup (Fin 3) ℂ := ![matD1, matCyc, icosaJ1]
  let gb : Fin 3 → Matrix.unitaryGroup (Fin 3) ℂ := ![matD1, matCyc, icosaJ2]
  have hset : (Set.range fun t : Fin 3 => (ga t, gb t)) =
      Set.range ![(matD1, matD1), (matCyc, matCyc), (icosaJ1, icosaJ2)] := by
    ext x; constructor
    · rintro ⟨t, rfl⟩; fin_cases t; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
    · rintro ⟨t, rfl⟩; fin_cases t; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  have hfin :
      (SetLike.coe (Subgroup.closure (Set.range fun t : Fin 3 => (ga t, gb t)))).Finite := by
    rw [hset]; exact icosa_closure_finite
  let s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
  let s3 : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)
  let r2 : ℂ := s2⁻¹
  let r3 : ℂ := s3⁻¹
  let r6 : ℂ := r2 * r3
  have hs3r3 : s3 * r3 = 1 := mul_inv_cancel₀
    (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num))))
  have hs2r2 : s2 * r2 = 1 := mul_inv_cancel₀
    (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num))))
  let B : Fin 5 → CMat 3 3 := icosaB5
  have hBo : ∀ k l : Fin 5, matIP (B k) (B l) = if k = l then 1 else 0 := icosaB5_ortho
  have hD1B : matAct matD1 matD1 (B 0) = B 0 ∧ matAct matD1 matD1 (B 1) = B 1 ∧
      matAct matD1 matD1 (B 2) = -B 2 ∧ matAct matD1 matD1 (B 3) = B 3 ∧
      matAct matD1 matD1 (B 4) = -B 4 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      (ext i j; fin_cases i <;> fin_cases j <;>
        simp [matAct, matD1, diagUnitary, B, icosaB5, Matrix.mul_apply, Fin.sum_univ_three])
  have hCB0 : matAct matCyc matCyc (B 0) = (-2⁻¹ : ℂ) • B 0 + (s3 * 2⁻¹) • B 1 := by
    ext i j; rw [matAct_matCyc_apply]
    fin_cases i <;> fin_cases j <;>
      (simp only [B, icosaB5, s3, permCyc3, Equiv.coe_fn_symm_mk, Fin.isValue, Fin.zero_eta,
         Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, Matrix.cons_val_zero, Matrix.cons_val_one,
         vec3_two, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply,
         smul_eq_mul, and_self, and_false, false_and, ↓reduceIte]
       repeat (rw [r3_eq])
       first | ring1 | (
         ring_nf
         repeat (rw [s3_p2])
         ring1))
  have hCB1 : matAct matCyc matCyc (B 1) = (-(s3 * 2⁻¹)) • B 0 + (-2⁻¹ : ℂ) • B 1 := by
    ext i j; rw [matAct_matCyc_apply]
    fin_cases i <;> fin_cases j <;>
      (simp only [B, icosaB5, s3, permCyc3, Equiv.coe_fn_symm_mk, Fin.isValue, Fin.zero_eta,
         Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, Matrix.cons_val_zero, Matrix.cons_val_one,
         vec3_two, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply,
         smul_eq_mul, and_self, and_false, false_and, ↓reduceIte]
       repeat (rw [r3_eq])
       ring1)
  have hCB234 : matAct matCyc matCyc (B 2) = B 3 ∧ matAct matCyc matCyc (B 3) = B 4 ∧
      matAct matCyc matCyc (B 4) = B 2 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      (ext i j; rw [matAct_matCyc_apply]
       fin_cases i <;> fin_cases j <;> simp [B, icosaB5, permCyc3])
  let c34 : ℂ := s3 * 4⁻¹
  let c38 : ℂ := (3 * 2⁻¹) * r6
  let c18 : ℂ := (2⁻¹ : ℂ) * r2
  have hJB0 : matAct icosaJ1 icosaJ2 (B 0) =
      (4⁻¹ : ℂ) • B 0 + c34 • B 1 + (-c38) • B 2 + c38 • B 3 := icosaB5_J_01.1
  have hJB1 : matAct icosaJ1 icosaJ2 (B 1) =
      c34 • B 0 + (-4⁻¹ : ℂ) • B 1 + c18 • B 2 + c18 • B 3 + r2 • B 4 := icosaB5_J_01.2
  have hJB2 : matAct icosaJ1 icosaJ2 (B 2) =
      (-c38) • B 0 + c18 • B 1 + (2⁻¹ : ℂ) • B 2 + (2⁻¹ : ℂ) • B 3 := icosaB5_J_23.1
  have hJB3 : matAct icosaJ1 icosaJ2 (B 3) =
      c38 • B 0 + c18 • B 1 + (2⁻¹ : ℂ) • B 2 + (-2⁻¹ : ℂ) • B 4 := icosaB5_J_23.2
  have hJB4 : matAct icosaJ1 icosaJ2 (B 4) =
      r2 • B 1 + (-2⁻¹ : ℂ) • B 3 + (2⁻¹ : ℂ) • B 4 := icosaB5_J_4
  let W := Submodule.span ℂ (Set.range B)
  have hBW : ∀ k, B k ∈ W := fun k => Submodule.subset_span ⟨k, rfl⟩
  have hBgen : ∀ t : Fin 3, ∀ k : Fin 5, matAct (ga t) (gb t) (B k) ∈ W := fun t k => by
    fin_cases t <;> fin_cases k <;>
      simp only [ga, gb, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two, hD1B, hCB0, hCB1, hCB234,
        hJB0, hJB1, hJB2, hJB3, hJB4]
    all_goals repeat first
      | exact hBW _
      | apply W.add_mem
      | apply W.neg_mem
      | apply W.smul_mem
  refine realize_from_gens ga gb hfin B hBo hBgen
    ⟨by norm_num, fun S hS => irred_of_D1_Cyc (hS 0) (hS 1)⟩
    ⟨by norm_num, fun S hS => irred_of_D1_Cyc (hS 0) (hS 1)⟩
    ⟨by norm_num, fun S hSle hS => ?_⟩
  by_cases hbot : S = ⊥
  · exact Or.inl hbot
  · right
    have hr2_ne : r2 ≠ 0 := fun h => by rw [h, mul_zero] at hs2r2; exact zero_ne_one hs2r2
    have hr3_ne : r3 ≠ 0 := fun h => by rw [h, mul_zero] at hs3r3; exact zero_ne_one hs3r3
    have hc38_ne : c38 ≠ 0 := mul_ne_zero (by norm_num) (mul_ne_zero hr2_ne hr3_ne)
    have hS0 : ∀ Z ∈ S, matAct matD1 matD1 Z ∈ S := hS 0
    have hS1 : ∀ Z ∈ S, matAct matCyc matCyc Z ∈ S := hS 1
    have hS2 : ∀ Z ∈ S, matAct icosaJ1 icosaJ2 Z ∈ S := hS 2
    change S ≤ Submodule.span ℂ (Set.range B) at hSle
    clear hBo hBW hBgen W hs2r2 hs3r3 hr3_ne
    clear_value B r6 c38 c18 c34 r3 r2 s3 s2
    have hactD : ∀ x : Fin 5 → ℂ, matAct matD1 matD1 (∑ k, x k • B k) =
        x 0 • B 0 + x 1 • B 1 - x 2 • B 2 + x 3 • B 3 - x 4 • B 4 := fun x => by
      simp only [Fin.sum_univ_five, matAct, mul_add, add_mul, Matrix.mul_smul,
        Matrix.smul_mul]
      change x 0 • matAct matD1 matD1 (B 0) + x 1 • matAct matD1 matD1 (B 1) +
        x 2 • matAct matD1 matD1 (B 2) + x 3 • matAct matD1 matD1 (B 3) +
        x 4 • matAct matD1 matD1 (B 4) = _
      rw [hD1B.1, hD1B.2.1, hD1B.2.2.1, hD1B.2.2.2.1, hD1B.2.2.2.2]
      ext i j; simp [smul_eq_mul]; ring
    have hactC : ∀ x : Fin 5 → ℂ, matAct matCyc matCyc (∑ k, x k • B k) =
        (-2⁻¹ * x 0 - s3 * 2⁻¹ * x 1) • B 0 + (s3 * 2⁻¹ * x 0 - 2⁻¹ * x 1) • B 1 +
        x 4 • B 2 + x 2 • B 3 + x 3 • B 4 := fun x => by
      simp only [Fin.sum_univ_five, matAct, mul_add, add_mul, Matrix.mul_smul,
        Matrix.smul_mul]
      change x 0 • matAct matCyc matCyc (B 0) + x 1 • matAct matCyc matCyc (B 1) +
        x 2 • matAct matCyc matCyc (B 2) + x 3 • matAct matCyc matCyc (B 3) +
        x 4 • matAct matCyc matCyc (B 4) = _
      rw [hCB0, hCB1, hCB234.1, hCB234.2.1, hCB234.2.2]
      ext i j; simp [smul_eq_mul]; ring
    -- Any element with `x 2 ≠ 0` gives `B 2, B 3, B 4 ∈ S`:
    -- `I - D1` leaves `2 x_2 B 2 + 2 x_4 B 4`; apply `C` to get `2 x_4 B 2 + 2 x_2 B 3`;
    -- apply `I - D1` to get `4 x_4 B 2`, subtract from `2(C(...))` to get `4 x_2 B 3`!
    have hB2_of : ∀ x : Fin 5 → ℂ, ∑ k, x k • B k ∈ S → x 2 ≠ 0 → B 2 ∈ S := by
      intro x hx hx2
      have h1 : (∑ k, x k • B k) - matAct matD1 matD1 (∑ k, x k • B k) =
          ∑ k, (![0, 0, 2 * x 2, 0, 2 * x 4] k) • B k := by
        rw [hactD]; simp only [Fin.sum_univ_five]
        ext i j; simp [smul_eq_mul]; ring
      have hm1 : ∑ k, (![0, 0, 2 * x 2, 0, 2 * x 4] k) • B k ∈ S :=
        h1 ▸ S.sub_mem hx (hS0 _ hx)
      have h2 : matAct matCyc matCyc (∑ k, (![0, 0, 2 * x 2, 0, 2 * x 4] k) • B k) =
          ∑ k, (![0, 0, 2 * x 4, 2 * x 2, 0] k) • B k := by
        rw [hactC, Fin.sum_univ_five]
        dsimp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, vec5_2, vec5_3, vec5_4]
        ext i j; simp [smul_eq_mul]
      have hm2 : ∑ k, (![0, 0, 2 * x 4, 2 * x 2, 0] k) • B k ∈ S := h2 ▸ hS1 _ hm1
      have h3 : (∑ k, (![0, 0, 2 * x 4, 2 * x 2, 0] k) • B k) +
          matAct matD1 matD1 (∑ k, (![0, 0, 2 * x 4, 2 * x 2, 0] k) • B k) = (4 * x 2) • B 3 := by
        rw [hactD]; simp only [Fin.sum_univ_five]
        ext i j; simp [smul_eq_mul]; ring
      have hm3 : (4 * x 2) • B 3 ∈ S := h3 ▸ S.add_mem hm2 (hS0 _ hm2)
      have hne : 4 * x 2 ≠ 0 := mul_ne_zero (by norm_num) hx2
      have hB3 : B 3 ∈ S := by
        have hsm := S.smul_mem (4 * x 2)⁻¹ hm3
        rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hsm
      have hB4 : B 4 ∈ S := by simpa [hCB234.2.1] using hS1 (B 3) hB3
      simpa [hCB234.2.2] using hS1 (B 4) hB4
    obtain ⟨X, hXS, hX0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hSle hXS)
    have hB2S : B 2 ∈ S := by
      by_cases h2 : x 2 ≠ 0
      · exact hB2_of x hXS h2
      · by_cases h4 : x 4 ≠ 0
        · have hm := hS1 _ hXS; rw [hactC] at hm
          exact hB2_of ![_, _, x 4, x 2, x 3]
            (by simpa [Fin.sum_univ_five, add_assoc] using hm) h4
        · by_cases h3 : x 3 ≠ 0
          · have hm := hS1 _ hXS; rw [hactC] at hm
            have hm2 := hS1 (∑ k, (![_, _, x 4, x 2, x 3] k) • B k)
              (by simpa [Fin.sum_univ_five, add_assoc] using hm)
            rw [hactC] at hm2
            exact hB2_of ![_, _, x 3, x 4, x 2]
              (by simpa [Fin.sum_univ_five, add_assoc] using hm2) h3
          · -- `X = x 0 • B 0 + x 1 • B 1 ≠ 0`; apply `J`: the `(B 2, B 3, B 4)` coords are
            -- `(-c38 x_0 + c18 x_1, c38 x_0 + c18 x_1, r2 x_1)`, which cannot all vanish!
            have hXeq : ∑ k, x k • B k = x 0 • B 0 + x 1 • B 1 := by
              rw [Fin.sum_univ_five, not_not.mp h2, not_not.mp h3, not_not.mp h4]
              simp only [zero_smul, add_zero]
            have h01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
              by_cases hx0 : x 0 = 0
              · by_cases hx1 : x 1 = 0
                · exfalso; apply hX0; rw [hXeq, hx0, hx1, zero_smul, zero_smul, add_zero]
                · exact Or.inr hx1
              · exact Or.inl hx0
            rw [hXeq] at hXS
            have hJS : matAct icosaJ1 icosaJ2 (x 0 • B 0 + x 1 • B 1) ∈ S := hS2 _ hXS
            let y : Fin 5 → ℂ :=
              ![4⁻¹ * x 0 + c34 * x 1, c34 * x 0 - 4⁻¹ * x 1,
                -c38 * x 0 + c18 * x 1, c38 * x 0 + c18 * x 1, r2 * x 1]
            have hJy : matAct icosaJ1 icosaJ2 (x 0 • B 0 + x 1 • B 1) = ∑ k, y k • B k := by
              have hlin : matAct icosaJ1 icosaJ2 (x 0 • B 0 + x 1 • B 1) =
                  x 0 • matAct icosaJ1 icosaJ2 (B 0) + x 1 • matAct icosaJ1 icosaJ2 (B 1) := by
                simp only [matAct, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
              rw [hlin]
              rw [hJB0, hJB1, Fin.sum_univ_five]
              dsimp only [y, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
                vec5_2, vec5_3, vec5_4]
              ext i j
              simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
              ring
            rw [hJy] at hJS
            by_cases hy2 : y 2 ≠ 0
            · exact hB2_of y hJS hy2
            · have hy2_eq : y 2 = -c38 * x 0 + c18 * x 1 := rfl
              by_cases hy4 : r2 * x 1 ≠ 0
              · have hm := hS1 _ hJS; rw [hactC] at hm
                let y' : Fin 5 → ℂ :=
                  ![-2⁻¹ * y 0 - s3 * 2⁻¹ * y 1, s3 * 2⁻¹ * y 0 - 2⁻¹ * y 1,
                    r2 * x 1, y 2, y 3]
                have hm' : ∑ k, y' k • B k ∈ S := by
                  have heq : ∑ k, y' k • B k =
                      (-2⁻¹ * y 0 - s3 * 2⁻¹ * y 1) • B 0 +
                        (s3 * 2⁻¹ * y 0 - 2⁻¹ * y 1) • B 1 +
                        y 4 • B 2 + y 2 • B 3 + y 3 • B 4 := by
                    rw [Fin.sum_univ_five]; rfl
                  rwa [heq]
                exact hB2_of y' hm' hy4
              · have hx1_0 : x 1 = 0 := (mul_eq_zero.mp (not_not.mp hy4)).resolve_left hr2_ne
                have hx0_ne : x 0 ≠ 0 := h01.resolve_right (not_not.mpr hx1_0)
                exfalso; apply hy2
                rw [hy2_eq, hx1_0, mul_zero, add_zero]
                exact mul_ne_zero (neg_ne_zero.mpr hc38_ne) hx0_ne
    have hB3S : B 3 ∈ S := by have h := hS1 (B 2) hB2S; rwa [hCB234.1] at h
    have hB4S : B 4 ∈ S := by have h := hS1 (B 3) hB3S; rwa [hCB234.2.1] at h
    have hB1S : B 1 ∈ S := by
      have hJS := hS2 (B 4) hB4S; rw [hJB4] at hJS
      have hm : r2 • B 1 ∈ S := by
        have := S.sub_mem (S.add_mem hJS (S.smul_mem (2⁻¹ : ℂ) hB3S))
          (S.smul_mem (2⁻¹ : ℂ) hB4S)
        convert this using 1
        ext i j; simp [smul_eq_mul]; ring
      have hsm := S.smul_mem r2⁻¹ hm
      rwa [smul_smul, inv_mul_cancel₀ hr2_ne, one_smul] at hsm
    have hB0S : B 0 ∈ S := by
      have hJS := hS2 (B 2) hB2S; rw [hJB2] at hJS
      have hm : (-c38) • B 0 ∈ S := by
        have := S.sub_mem (S.sub_mem (S.sub_mem hJS (S.smul_mem c18 hB1S))
          (S.smul_mem (2⁻¹ : ℂ) hB2S)) (S.smul_mem (2⁻¹ : ℂ) hB3S)
        convert this using 1
        ext i j; simp [smul_eq_mul]; ring
      have hne : -c38 ≠ 0 := neg_ne_zero.mpr hc38_ne
      have hsm := S.smul_mem (-c38)⁻¹ hm
      rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hsm
    refine le_antisymm hSle (Submodule.span_le.mpr ?_)
    rintro _ ⟨k, rfl⟩; fin_cases k <;> assumption

/-! ### Section 8: Public definitions and theorems -/

@[expose] public section

/-- The `n x n` complex unitary group `U(n)`. -/
abbrev Unitary (n : ℕ) := ↥(Matrix.unitaryGroup (Fin n) ℂ)

/-- The standard unitary representation of `U(n)` on `C^n`. -/
noncomputable def standardRepresentation (n : ℕ) :
    Representation ℂ (Unitary n) (Fin n → ℂ) :=
  (Units.coeHom (Module.End ℂ (Fin n → ℂ))).comp
    (Matrix.UnitaryGroup.embeddingGL (n := Fin n) (α := ℂ))

/-- The tripartite locally maximally entangled (LME) dimension inequality of
Bryan, Leutheusser, Reichstein, and Van Raamsdonk (Quantum **3**, 115 (2019), Theorem 1.1 and
Corollary 3.6). -/
def dimensionCriterion (a b c : ℕ) : Prop :=
  a ^ 2 + b ^ 2 + c ^ 2 + (Nat.gcd (Nat.gcd a b) c) ^ 2 ≤
    a * b * c + (Nat.gcd a b) ^ 2 + (Nat.gcd a c) ^ 2 + (Nat.gcd b c) ^ 2

/-- The verbatim unsquared-gcd dimension inequality written in the 2018 update to
MathOverflow 254537. -/
def unsquaredDimensionCriterion (a b c : ℕ) : Prop :=
  a ^ 2 + b ^ 2 + c ^ 2 + Nat.gcd (Nat.gcd a b) c ≤
    a * b * c + Nat.gcd a b + Nat.gcd a c + Nat.gcd b c

/-- A triple `(a, b, c)` is realizable by three irreducible unitary representations of a compact
group (represented as a closed subgroup of `U(a) x U(b) x U(c)`) whose tensor product contains a
nonzero invariant vector. -/
def Realizable (a b c : ℕ) : Prop :=
  ∃ H : Subgroup (Unitary a × Unitary b × Unitary c),
    IsClosed (H : Set (Unitary a × Unitary b × Unitary c)) ∧
    let left : H →* Unitary a := (MonoidHom.fst _ _).comp H.subtype
    let right : H →* (Unitary b × Unitary c) := (MonoidHom.snd _ _).comp H.subtype
    let ρa := (standardRepresentation a).comp left
    let ρb := (standardRepresentation b).comp ((MonoidHom.fst _ _).comp right)
    let ρc := (standardRepresentation c).comp ((MonoidHom.snd _ _).comp right)
    Representation.IsIrreducible ρa ∧ Representation.IsIrreducible ρb ∧
      Representation.IsIrreducible ρc ∧
      ∃ v, v ≠ 0 ∧ ∀ h : H,
        Representation.tprod (Representation.tprod ρa ρb) ρc h v = v

/-- Universal codimension-two obstruction: for every `n >= 3` and every subgroup
`H <= U(n) x U(n) x U(n^2 - 2)` (even without assuming `H` is closed), the three factor
representations cannot all be irreducible and admit a nonzero `H`-invariant tripartite tensor. -/
theorem not_realizable_codim_two (n : ℕ) (hn : 3 ≤ n) :
    ¬ ∃ H : Subgroup (Unitary n × Unitary n × Unitary (n ^ 2 - 2)),
      let left : H →* Unitary n := (MonoidHom.fst _ _).comp H.subtype
      let right : H →* (Unitary n × Unitary (n ^ 2 - 2)) := (MonoidHom.snd _ _).comp H.subtype
      let ρa := (standardRepresentation n).comp left
      let ρb := (standardRepresentation n).comp ((MonoidHom.fst _ _).comp right)
      let ρc := (standardRepresentation (n ^ 2 - 2)).comp ((MonoidHom.snd _ _).comp right)
      Representation.IsIrreducible ρa ∧ Representation.IsIrreducible ρb ∧
        Representation.IsIrreducible ρc ∧
        ∃ v, v ≠ 0 ∧ ∀ h : H,
          Representation.tprod (Representation.tprod ρa ρb) ρc h v = v := by
  rintro ⟨H, ha, hb, hc, v, hv0, hinv⟩
  exact no_invariant_tensor_matrix hn
    ((MonoidHom.fst _ _).comp H.subtype)
    ((MonoidHom.fst _ _).comp ((MonoidHom.snd _ _).comp H.subtype))
    ((MonoidHom.snd _ _).comp ((MonoidHom.snd _ _).comp H.subtype))
    ha hb hc v hv0 hinv

/-- Sharpness of `n >= 3` in `not_realizable_codim_two`: the triple `(2, 2, 2)` is realizable
(via the symmetric group `S_3`). -/
theorem realizable_two_two_two : Realizable 2 2 2 :=
  realize_2_2_2

/-- Adjacent codimension zero: `(n, n, n^2)` is realizable for every `n >= 1`
(via `U(n) x U(n)`). -/
theorem realizable_codim_zero (n : ℕ) (hn : 1 ≤ n) : Realizable n n (n ^ 2) :=
  realize_codim_zero_aux n hn

/-- Adjacent codimension one: `(n, n, n^2 - 1)` is realizable for every `n >= 2`
(via `U(n)` and its irreducible adjoint action on traceless matrices). -/
theorem realizable_codim_one (n : ℕ) (hn : 2 ≤ n) : Realizable n n (n ^ 2 - 1) :=
  realize_codim_one_aux n hn

/-- Complete classification of `(3, 3, c)` for `1 <= c <= 9`: `(3, 3, c)` is realizable if and
only if `c != 7` (correcting the remark after Corollary 3.6 on p. 22 of Bryan, Leutheusser,
Reichstein, and Van Raamsdonk, Quantum **3**, 115 (2019), `arXiv:1801.03508v3`). -/
theorem realizable_three_three_iff (c : ℕ) (hc1 : 1 ≤ c) (hc9 : c ≤ 9) :
    Realizable 3 3 c ↔ c ≠ 7 := by
  constructor
  · rintro ⟨H, _, hrest⟩ rfl
    exact not_realizable_codim_two 3 (by norm_num) ⟨H, hrest⟩
  · intro hne
    rcases (show c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 by omega)
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact realize_3_3_1
    · exact realize_3_3_2
    · exact realize_3_3_3
    · exact realize_3_3_4
    · exact realize_3_3_5
    · exact realize_3_3_6
    · exact absurd rfl hne
    · exact realize_codim_one_aux 3 (by norm_num)
    · exact realize_codim_zero_aux 3 (by norm_num)

/-- Disproof of the sufficiency question of MathOverflow 254537 (and Corollary 3.6 of
Bryan, Leutheusser, Reichstein, and Van Raamsdonk, Quantum **3**, 115 (2019)): the tripartite
LME `dimensionCriterion` does not imply existence of a closed subgroup of `U(a) x U(b) x U(c)`
whose three factor representations are irreducible and admit a nonzero invariant tensor. -/
theorem mathoverflow_254537 :
    ¬ ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      dimensionCriterion a b c →
      ∃ H : Subgroup (Unitary a × Unitary b × Unitary c),
        IsClosed (H : Set (Unitary a × Unitary b × Unitary c)) ∧
        let left : H →* Unitary a := (MonoidHom.fst _ _).comp H.subtype
        let right : H →* (Unitary b × Unitary c) := (MonoidHom.snd _ _).comp H.subtype
        let ρa := (standardRepresentation a).comp left
        let ρb := (standardRepresentation b).comp ((MonoidHom.fst _ _).comp right)
        let ρc := (standardRepresentation c).comp ((MonoidHom.snd _ _).comp right)
        Representation.IsIrreducible ρa ∧ Representation.IsIrreducible ρb ∧
          Representation.IsIrreducible ρc ∧
          ∃ v, v ≠ 0 ∧ ∀ h : H,
            Representation.tprod (Representation.tprod ρa ρb) ρc h v = v := by
  intro hall
  rcases hall 3 3 7 (by norm_num) (by norm_num) (by norm_num)
    (le_of_lt (strict_dimensionCriterion_codim_two 3 (by norm_num))) with ⟨H, _, hrest⟩
  exact not_realizable_codim_two 3 (by norm_num) ⟨H, hrest⟩

/-- Disproof of the verbatim unsquared-gcd sufficiency question in the 2018 update to
MathOverflow 254537 (even under strict inequality, witnessed by every `(n, n, n^2 - 2)` for
`n >= 4`, including `(4, 4, 14)` and the all-prime triple `(5, 5, 23)`). -/
theorem mathoverflow_254537_unsquared :
    ¬ ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      unsquaredDimensionCriterion a b c → Realizable a b c := by
  intro hall
  rcases hall 5 5 23 (by norm_num) (by norm_num) (by norm_num)
    (le_of_lt (strict_unsquared_criterion_codim_two 5 (by norm_num))) with ⟨H, _, hr⟩
  exact not_realizable_codim_two 5 (by norm_num) ⟨H, hr⟩

end

end Mathoverflow254537
