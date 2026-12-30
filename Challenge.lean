module

public import Mathlib

@[expose] public section

/-!
# Pfaffian positivity for convex kernels: advertised statements

This is the statement surface to audit. It imports only Mathlib. Theorem numbers refer to
W. Johnson, *Pfaffian Positivity for Convex Kernels and Optimal Matching Bounds*
(arXiv:2610.24371), as numbered in the draft the formalization was compared against.

The paper studies the skew-symmetric matrix `A_f(x)` with entries `f(x_j - x_i)` for `i < j`,
where `x_1 < ⋯ < x_n` and `f` is positive, nonincreasing and convex on `(0, ∞)`.

## Conventions

* Matrices are families `Matrix ℕ ℕ R`; only finitely many entries are ever read. `[n]` is
  `Finset.Icc 1 n`. Points are `x : ℕ → ℝ`, strictly increasing on `Set.Icc 1 n`; hypotheses on
  `f : ℝ → ℝ` are restricted to `Set.Ioi 0`.
* `pfaffian S A` is the Pfaffian of the principal submatrix of `A` on `S`, in increasing order.
  It reads only the entries `A a b` with `a < b`, so it is the Pfaffian of the skew-symmetric
  matrix `skewExtension A`.

## Scope

Theorems 3.5 and 1.1, Lemmas 2.1 and 3.1 and Theorem 3.2 are formalized. Lemma 3.4 is formalized
except for one conjunct. Lemma 4.1, Proposition 4.2, Theorem 1.2 and Corollary 5.3 are only
partially formalized, and are stated here in the weaker form that is proved. Corollaries 5.1 and
5.2, Lemmas 6.1 and 6.2 and **the Albouy–Moeckel conjecture itself are not formalized**.
-/

open Finset MvPolynomial

/-! ## Definitions -/

section Pfaffian

variable {ι : Type*} [LinearOrder ι] {R : Type*} [CommRing R]

/-- The possible edges of a matching of `S`: pairs `(a, b)` with `a, b ∈ S` and `a < b`. -/
def edges (S : Finset ι) : Finset (ι × ι) :=
  {e ∈ S ×ˢ S | e.1 < e.2}

/-- The perfect matchings of `S`: sets `M` of pairs `(a, b)` with `a, b ∈ S` and `a < b`, such
that every `s ∈ S` lies in exactly one pair of `M`. -/
def perfectMatchings (S : Finset ι) : Finset (Finset (ι × ι)) :=
  {M ∈ (edges S).powerset | ∀ s ∈ S, #{e ∈ M | e.1 = s ∨ e.2 = s} = 1}

/-- The crossing number of `M`: the number of pairs of pairs `(a, b), (c, d)` of `M` with
`a < c < b < d`. -/
def crossings (M : Finset (ι × ι)) : ℕ :=
  #{p ∈ M ×ˢ M | p.1.1 < p.2.1 ∧ p.2.1 < p.1.2 ∧ p.1.2 < p.2.2}

/-- The Pfaffian of the principal submatrix of `A` on `S` (in increasing order):
`Pf_S A = ∑_M (-1)^cr(M) ∏_{(a,b) ∈ M} A a b`, over the perfect matchings `M` of `S`.
For `|S|` odd it is `0`, and `pfaffian ∅ A = 1`. -/
def pfaffian (S : Finset ι) (A : Matrix ι ι R) : R :=
  ∑ M ∈ perfectMatchings S, (-1) ^ crossings M * ∏ e ∈ M, A e.1 e.2

/-- The skew extension of a family `K`: the matrix with entry `K i j` for `i < j`,
`-K j i` for `i > j`, and `0` on the diagonal. -/
def skewExtension (K : Matrix ι ι R) : Matrix ι ι R :=
  Matrix.of fun i j => if i < j then K i j else if j < i then -K j i else 0

end Pfaffian

/-- `I_n`: the intervals `[p, q]` with `1 ≤ p < q ≤ n`, written as pairs `(p, q)`. -/
def intervals (n : ℕ) : Finset (ℕ × ℕ) :=
  {J ∈ Icc 1 n ×ˢ Icc 1 n | J.1 < J.2}

/-- The family `K` with the padding convention `K(0, j) = 0` and `K(i, n + 1) = 0`;
all other entries are those of `K`. -/
def pad (n : ℕ) (K : Matrix ℕ ℕ ℝ) (i j : ℕ) : ℝ :=
  if i = 0 ∨ j = n + 1 then 0 else K i j

/-- The paper's interval coefficient `a_[p,q](K)`: the mixed difference
`K(p,q) - K(p-1,q) - K(p,q+1) + K(p-1,q+1)` of the padded family. -/
def alpha (n : ℕ) (K : Matrix ℕ ℕ ℝ) (J : ℕ × ℕ) : ℝ :=
  pad n K J.1 J.2 - pad n K (J.1 - 1) J.2 - pad n K J.1 (J.2 + 1) + pad n K (J.1 - 1) (J.2 + 1)

/-- The families with nonnegative interval coefficients: `a_J(K) ≥ 0` for every `J ∈ I_n`. -/
def additiveClass (n : ℕ) : Set (Matrix ℕ ℕ ℝ) :=
  {K | ∀ J ∈ intervals n, 0 ≤ alpha n K J}

/-- The paper's `A_n(a)`: its `(i, j)` entry is the sum of the variables `a_J` over the intervals
`J ∈ I_n` containing `i` and `j`. -/
noncomputable def intervalMatrix (n : ℕ) : Matrix ℕ ℕ (MvPolynomial (intervals n) ℤ) :=
  Matrix.of fun i j => ∑ J : intervals n with i ∈ Icc J.1.1 J.1.2 ∧ j ∈ Icc J.1.1 J.1.2, X J

/-- The paper's `Pf_n(a)`: the Pfaffian on `[n]` of `intervalMatrix n`, a polynomial over `ℤ` in
the variables `a_J`, `J ∈ I_n`. -/
noncomputable def intervalPfaffian (n : ℕ) : MvPolynomial (intervals n) ℤ :=
  pfaffian (Icc 1 n) (intervalMatrix n)

/-- The kernel family `(i, j) ↦ f(x_j - x_i)`; above the diagonal it is the paper's `A_f(x)`. -/
def kernel (f : ℝ → ℝ) (x : ℕ → ℝ) : Matrix ℕ ℕ ℝ :=
  Matrix.of fun i j => f (x j - x i)

/-- The paper's alternating prefix sum `Z_q(L)` of Pfaffian cofactors, for `L` on `[N]`. -/
def prefixSum (N : ℕ) (L : Matrix ℕ ℕ ℝ) (q : ℕ) : ℝ :=
  ∑ t ∈ Ico 1 q, (-1) ^ (t + 1) * pfaffian (Icc 1 N \ {t}) L

/-- The rainbow matching `{(k, n + 1 - k) : 1 ≤ k ≤ n / 2}` of `[n]`. -/
def rainbow (n : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 (n / 2)).image fun k => (k, n + 1 - k)

namespace ConvexPfaffian

/-! ## Pfaffian Diameter Bound (Theorem 3.5) -/

/-- **Theorem 3.5, Pfaffian Diameter Bound.** Also covers `n = 0`, where both sides are `1`. -/
theorem diameter_bound (f : ℝ → ℝ) (hpos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < f t)
    (hanti : AntitoneOn f (Set.Ioi 0)) (hconv : ConvexOn ℝ (Set.Ioi 0) f) (n : ℕ) (hn : Even n)
    (x : ℕ → ℝ) (hx : StrictMonoOn x (Set.Icc 1 n)) :
    pfaffian (Icc 1 n) (kernel f x) ≥ f (x n - x 1) ^ (n / 2) ∧ f (x n - x 1) ^ (n / 2) > 0 := by
  sorry

/-- **Theorem 3.5**, stated for the skew-symmetric matrix `A_f(x)` itself. -/
theorem diameter_bound_skew (f : ℝ → ℝ) (hpos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < f t)
    (hanti : AntitoneOn f (Set.Ioi 0)) (hconv : ConvexOn ℝ (Set.Ioi 0) f) (n : ℕ) (hn : Even n)
    (x : ℕ → ℝ) (hx : StrictMonoOn x (Set.Icc 1 n)) :
    pfaffian (Icc 1 n) (skewExtension (kernel f x)) ≥ f (x n - x 1) ^ (n / 2) ∧
      f (x n - x 1) ^ (n / 2) > 0 := by
  sorry

/-! ## Rainbow Bound (Theorem 1.1) -/

/-- **Theorem 1.1, Rainbow Bound.** -/
theorem rainbow_bound (f : ℝ → ℝ) (hpos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < f t)
    (hanti : AntitoneOn f (Set.Ioi 0)) (hconv : ConvexOn ℝ (Set.Ioi 0) f) (n : ℕ) (hn : Even n)
    (x : ℕ → ℝ) (hx : StrictMonoOn x (Set.Icc 1 n)) :
    pfaffian (Icc 1 n) (kernel f x) ≥ ∏ k ∈ Icc 1 (n / 2), f (x (n + 1 - k) - x k) ∧
      ∏ k ∈ Icc 1 (n / 2), f (x (n + 1 - k) - x k) > 0 := by
  sorry

/-- **Theorem 1.1**, in the generality of families with nonnegative interval coefficients. -/
theorem rainbow_bound_of_nonneg_coefficients (n : ℕ) (hn : Even n) (K : Matrix ℕ ℕ ℝ)
    (hK : K ∈ additiveClass n) :
    pfaffian (Icc 1 n) K ≥ ∏ k ∈ Icc 1 (n / 2), K k (n + 1 - k) ∧
      ∏ k ∈ Icc 1 (n / 2), K k (n + 1 - k) ≥ K 1 n ^ (n / 2) := by
  sorry

/-! ## Interval Decomposition (Lemma 2.1) -/

/-- **Lemma 2.1, Interval Decomposition**: the displayed identity. -/
theorem interval_decomposition (n : ℕ) (K : Matrix ℕ ℕ ℝ) {i j : ℕ} (hi : 1 ≤ i)
    (hij : i < j) (hj : j ≤ n) :
    K i j = ∑ J ∈ intervals n with i ∈ Icc J.1 J.2 ∧ j ∈ Icc J.1 J.2, alpha n K J := by
  sorry

/-- **Lemma 2.1**: the corner coefficient `a_[1,n](K) = K(1, n)`. -/
theorem interval_decomposition_corner (n : ℕ) (K : Matrix ℕ ℕ ℝ) :
    alpha n K (1, n) = K 1 n := by
  sorry

/-- The consequence `Pf(A) = Pf_n(a(A))` (stated in §3, before Lemma 3.1). -/
theorem interval_decomposition_pfaffian (n : ℕ) (K : Matrix ℕ ℕ ℝ) :
    pfaffian (Icc 1 n) K =
      MvPolynomial.aeval (fun J : intervals n => alpha n K J) (intervalPfaffian n) := by
  sorry

/-! ## Twin Rows (Lemma 3.1) -/

/-- **Lemma 3.1, Twin Rows**, on `[n]`. More general than the paper: any commutative ring, and
neither skew-symmetry nor even `n` is assumed. -/
theorem twin_rows {R : Type*} [CommRing R] (n : ℕ) (A : Matrix ℕ ℕ R) {y : ℕ}
    (hy : 1 ≤ y) (hyn : y + 1 ≤ n)
    (htwin_right : ∀ z ∈ Icc 1 n, y + 1 < z → A y z = A (y + 1) z)
    (htwin_left : ∀ z ∈ Icc 1 n, z < y → A z y = A z (y + 1)) :
    pfaffian (Icc 1 n) A = A y (y + 1) * pfaffian (Icc 1 n \ {y, y + 1}) A := by
  sorry

/-- **Lemma 3.1**, for two consecutive elements of any finite subset of a linear order. -/
theorem twin_rows_consecutive {ι : Type*} [LinearOrder ι] {R : Type*} [CommRing R]
    {S : Finset ι} (A : Matrix ι ι R) {y y' : ι} (hy : y ∈ S) (hy' : y' ∈ S) (hyy' : y < y')
    (hcons : ∀ z ∈ S, ¬(y < z ∧ z < y'))
    (htwin_right : ∀ z ∈ S, y' < z → A y z = A y' z)
    (htwin_left : ∀ z ∈ S, z < y → A z y = A z y') :
    pfaffian S A = A y y' * pfaffian (S \ {y, y'}) A := by
  sorry

/-! ## Coefficient Positivity (Theorem 3.2) -/

/-- **Theorem 3.2**: every coefficient of `Pf_n(a)` is a nonnegative integer. -/
theorem coeff_nonneg (n : ℕ) (m : intervals n →₀ ℕ) :
    0 ≤ (intervalPfaffian n).coeff m := by
  sorry

/-- **Theorem 3.2**: `Pf_n(a)` is homogeneous of degree `n / 2`. -/
theorem homogeneous (n : ℕ) : (intervalPfaffian n).IsHomogeneous (n / 2) := by
  sorry

/-- **Theorem 3.2**: the coefficient of `a_[1,n]^(n/2)` is `1`. The hypothesis `h` holds exactly
when `n ≥ 2`. -/
theorem coeff_corner (n : ℕ) (hn : Even n) (h : (1, n) ∈ intervals n) :
    (intervalPfaffian n).coeff (Finsupp.single ⟨(1, n), h⟩ (n / 2)) = 1 := by
  sorry

/-- **Theorem 3.2**: the skew matrix with all upper entries `1` has Pfaffian `1`. -/
theorem pfaffian_all_ones {R : Type*} [CommRing R] (n : ℕ) (hn : Even n) :
    pfaffian (Icc 1 n) (skewExtension (Matrix.of fun _ _ => (1 : R))) = 1 := by
  sorry

/-! ## Nonnegativity of Interval Coefficients (Lemma 3.4) -/

/-- **Lemma 3.4, Nonnegativity of Interval Coefficients.** *Differs from the paper*: assumes only
`f ≥ 0`, and omits the paper's conjunct `f(x_n - x_1) > 0` (false under `f ≥ 0`; immediate under
the paper's `f > 0`). -/
theorem interval_coefficients_nonneg (f : ℝ → ℝ) (hf : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ f t)
    (hanti : AntitoneOn f (Set.Ioi 0)) (hconv : ConvexOn ℝ (Set.Ioi 0) f) (n : ℕ) (x : ℕ → ℝ)
    (hx : StrictMonoOn x (Set.Icc 1 n)) :
    kernel f x ∈ additiveClass n ∧ alpha n (kernel f x) (1, n) = f (x n - x 1) := by
  sorry

/-! ## Partially formalized results -/

/-- **Lemma 4.1, Alternating Prefix Sums. Partial**: only the real inequality `Z_q(A) ≥ 0`, not
the coefficientwise statement about `Z_q(A_n(a))`. -/
theorem alternating_prefix_sum_nonneg {N : ℕ} (hN : Odd N) {L : Matrix ℕ ℕ ℝ}
    (hL : L ∈ additiveClass N) {q : ℕ} (hq : q ≤ N + 1) : 0 ≤ prefixSum N L q := by
  sorry

/-- **Proposition 4.2, Endpoint Inequality. Partial**: only the real inequality for `S = [n]`,
not the coefficientwise statement or general `S`. -/
theorem endpoint_inequality (n : ℕ) (hn : Even n) (h2 : 2 ≤ n) (K : Matrix ℕ ℕ ℝ)
    (hK : K ∈ additiveClass n) :
    pfaffian (Icc 1 n) K ≥ K 1 n * pfaffian (Icc 2 (n - 1)) K := by
  sorry

/-- **Corollary 5.3, Albouy–Moeckel corollary. Partial**: only positivity of the ordinary
even-order Pfaffian for `f(r) = r^(-2)`; the bordered Pfaffians and the normalizations are not
formalized, and **the Albouy–Moeckel conjecture is not formalized**. -/
theorem albouy_moeckel_even_pos (n : ℕ) (hn : Even n) (x : ℕ → ℝ)
    (hx : StrictMonoOn x (Set.Icc 1 n)) :
    pfaffian (Icc 1 n) (kernel (fun r => r ^ (-2 : ℝ)) x) > 0 := by
  sorry

/-- The rainbow is a perfect matching of `[n]` for even `n`. -/
theorem rainbow_mem_perfectMatchings (n : ℕ) (hn : Even n) :
    rainbow n ∈ perfectMatchings (Icc 1 n) := by
  sorry

/-- **Theorem 1.2, Optimality of the Rainbow Bound. Partial, weaker than the paper**: the paper
shows that for `M` other than the rainbow the infimum of `Pf A_f(x) / ∏_M f` is `0`; here only
that the ratio is `< 1` for some admissible `f` and `x`. -/
theorem non_rainbow_not_lower_bound (n : ℕ) (hn : Even n) (M : Finset (ℕ × ℕ))
    (hM : M ∈ perfectMatchings (Icc 1 n)) (hMr : M ≠ rainbow n) :
    ∃ f : ℝ → ℝ, (∀ t ∈ Set.Ioi (0 : ℝ), 0 < f t) ∧ AntitoneOn f (Set.Ioi 0) ∧
      ConvexOn ℝ (Set.Ioi 0) f ∧
      ∃ x : ℕ → ℝ, StrictMonoOn x (Set.Icc 1 n) ∧
        pfaffian (Icc 1 n) (kernel f x) < ∏ e ∈ M, f (x e.2 - x e.1) := by
  sorry

end ConvexPfaffian
