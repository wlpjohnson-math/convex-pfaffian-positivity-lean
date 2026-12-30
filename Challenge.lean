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

* Matrices are families `Matrix ℕ ℕ R`; only finitely many entries are ever read. (The two-form
  identities and the Albouy–Moeckel functions use matrices and vectors on `Fin n`.) `[n]` is
  `Finset.Icc 1 n`. Points are `x : ℕ → ℝ`, strictly increasing on `Set.Icc 1 n`; hypotheses on
  `f : ℝ → ℝ` are restricted to `Set.Ioi 0`.
* `pfaffian S A` is the Pfaffian of the principal submatrix of `A` on `S`, in increasing order.
  It reads only the entries `A a b` with `a < b`, so it is the Pfaffian of the skew-symmetric
  matrix `skewExtension A`.

## Scope

Theorems 3.5 and 1.1, Lemmas 2.1 and 3.1, Theorem 3.2, **Corollaries 5.1, 5.2 and 5.3 and the
Albouy–Moeckel conjecture** are formalized. Lemma 3.4 is formalized except for one conjunct.
Lemma 4.1, Proposition 4.2 and Theorem 1.2 are only partially formalized, and are stated here in
the weaker form that is proved (see `docs/PaperCorrespondence.md`).

Not formalized: Lemmas 6.1 and 6.2, the parts of the partial results just listed, and the
consequence `dim S(x) = 2`, which follows from the conjecture by Albouy and Moeckel's Theorem 1.
That theorem is cited, not formalized.

The conjecture is stated in its nonvanishing form (`albouy_moeckel_conjecture`), for the functions
`amK`, `amKxL` and `amKL` defined here from Albouy and Moeckel's equation (10);
`amForm_pow_eq` and its three companions tie these definitions to that equation.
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

/-! ### Bordered matrices -/

/-- The singly bordered matrix `[[0, uᵀ], [-u, A]]`: the border has index `0`, and the points of
`[n]` keep their indices `1, …, n`. It is read on `Icc 0 n`. -/
def singleBorder {R : Type*} [CommRing R] (u : ℕ → R) (A : Matrix ℕ ℕ R) : Matrix ℕ ℕ R :=
  Matrix.of fun i j =>
    if i = 0 then (if j = 0 then 0 else u j)
    else if j = 0 then -u i
    else A i j

/-- The doubly bordered matrix `[[0, 0, uᵀ], [0, 0, vᵀ], [-u, -v, A]]`: the row of `u` has index
`0`, the row of `v` has index `1`, and the point `k ∈ [n]` has index `k + 1`. It is read on
`Icc 0 (n + 1)`. -/
def doubleBorder {R : Type*} [CommRing R] (u v : ℕ → R) (A : Matrix ℕ ℕ R) : Matrix ℕ ℕ R :=
  Matrix.of fun i j =>
    if i = 0 then (if j ≤ 1 then 0 else u (j - 1))
    else if i = 1 then (if j ≤ 1 then 0 else v (j - 1))
    else if j = 0 then -u (i - 1)
    else if j = 1 then -v (i - 1)
    else A (i - 1) (j - 1)

/-! ### Two-forms in the exterior algebra of `Rⁿ` -/

section TwoForm

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The two-form `ω_A = ∑_{i<j} A i j e_i ∧ e_j` of a matrix `A`, in the exterior algebra of
`Rⁿ`, with `e_i = Pi.single i 1` the standard basis. -/
noncomputable def twoForm (A : Matrix (Fin n) (Fin n) R) : ExteriorAlgebra R (Fin n → R) :=
  ∑ i, ∑ j ∈ Ioi i,
    A i j • (ExteriorAlgebra.ι R (Pi.single i 1) * ExteriorAlgebra.ι R (Pi.single j 1))

variable (R n) in
/-- The top form `e_1 ∧ ⋯ ∧ e_n` of the standard basis of `Rⁿ`. -/
noncomputable def topForm : ExteriorAlgebra R (Fin n → R) :=
  ExteriorAlgebra.ιMulti R n fun i => Pi.single i 1

variable (R n) in
/-- The coefficient of `e_1 ∧ ⋯ ∧ e_n`: the linear functional on the exterior algebra of `Rⁿ`
that is the determinant `v_1 ∧ ⋯ ∧ v_n ↦ det (v_1, …, v_n)` in degree `n` and `0` in every other
degree. -/
noncomputable def topCoeff : ExteriorAlgebra R (Fin n → R) →ₗ[R] R :=
  ExteriorAlgebra.liftAlternating
    (Pi.single n Matrix.detRowAlternating : ∀ i, (Fin n → R) [⋀^Fin i]→ₗ[R] R)

/-- The matrix `[[0, vᵀ], [-v, A]]` on `Fin (n + 1)`, with the border at index `0`. -/
def borderMatrix (v : Fin n → R) (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of (Fin.cons (Fin.cons 0 v) fun i => Fin.cons (-v i) (A i))

/-- The matrix `[[0, 0, uᵀ], [0, 0, vᵀ], [-u, -v, A]]` on `Fin (n + 2)`, with the row of `u` at
index `0` and the row of `v` at index `1`: the matrix `[[0, vᵀ], [-v, A]]` bordered by
`(0, u)`. -/
def doubleBorderMatrix (u v : Fin n → R) (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) R :=
  borderMatrix (Fin.cons 0 u) (borderMatrix v A)

end TwoForm

/-! ### The Albouy–Moeckel functions -/

section AlbouyMoeckel

variable {n : ℕ}

/-- The two-form `α = ∑_{i<j} φ((x_i - x_j)²) (x_i - x_j) e_i ∧ e_j` of a configuration `x ∈ ℝⁿ`
with force law `φ` (Albouy–Moeckel, §2). -/
noncomputable def amForm (φ : ℝ → ℝ) (x : Fin n → ℝ) : ExteriorAlgebra ℝ (Fin n → ℝ) :=
  ∑ i, ∑ j ∈ Ioi i, (φ ((x i - x j) ^ 2) * (x i - x j)) •
    (ExteriorAlgebra.ι ℝ (Pi.single i 1) * ExteriorAlgebra.ι ℝ (Pi.single j 1))

/-- The vector `L = (1, …, 1) ∈ ℝⁿ`. -/
def amL (n : ℕ) : Fin n → ℝ := fun _ => 1

/-- `K_n(x)`, for `n = 2k`: the coefficient of `e_1 ∧ ⋯ ∧ e_n` in `α^k` (Albouy–Moeckel,
eq. (10)). -/
noncomputable def amK (φ : ℝ → ℝ) (x : Fin n → ℝ) : ℝ :=
  topCoeff ℝ n (amForm φ x ^ (n / 2))

/-- `K_n^{xL}(x)`, for `n = 2k ≥ 2`: the coefficient of `e_1 ∧ ⋯ ∧ e_n` in `α^(k-1) ∧ x ∧ L`
(Albouy–Moeckel, eq. (10)). -/
noncomputable def amKxL (φ : ℝ → ℝ) (x : Fin n → ℝ) : ℝ :=
  topCoeff ℝ n
    (amForm φ x ^ (n / 2 - 1) * ExteriorAlgebra.ι ℝ x * ExteriorAlgebra.ι ℝ (amL n))

/-- `K_n^L(x)`, for `n = 2k + 1`: the coefficient of `e_1 ∧ ⋯ ∧ e_n` in `α^k ∧ L`
(Albouy–Moeckel, eq. (10)). -/
noncomputable def amKL (φ : ℝ → ℝ) (x : Fin n → ℝ) : ℝ :=
  topCoeff ℝ n (amForm φ x ^ (n / 2) * ExteriorAlgebra.ι ℝ (amL n))

/-- `K_n^x(x)`, for `n = 2k + 1`: the coefficient of `e_1 ∧ ⋯ ∧ e_n` in `α^k ∧ x`
(Albouy–Moeckel, eq. (10)). It is not part of the conjecture. -/
noncomputable def amKx (φ : ℝ → ℝ) (x : Fin n → ℝ) : ℝ :=
  topCoeff ℝ n (amForm φ x ^ (n / 2) * ExteriorAlgebra.ι ℝ x)

/-- The Newtonian force law `φ(s) = s^(-3/2)`, used for `s > 0`. -/
noncomputable def newtonPhi : ℝ → ℝ := fun s => s ^ (-(3 / 2 : ℝ))

/-- Nonsingular configurations for the Newtonian law (Albouy–Moeckel, §2): `φ` is defined on `x`,
that is, `r_ij² > 0` for all `i < j`; and `x` is not proportional to `L`. -/
def AMNonsingular (x : Fin n → ℝ) : Prop :=
  (∀ i j, i < j → 0 < (x i - x j) ^ 2) ∧ ¬∃ c : ℝ, x = c • amL n

/-- The configuration `(x_1, …, x_n) ∈ ℝⁿ` of a sequence `x : ℕ → ℝ` with points on `[n]`:
the coordinate with index `i : Fin n` is `x_{i+1}`. -/
def amConfig (n : ℕ) (x : ℕ → ℝ) : Fin n → ℝ := fun i => x (i + 1)

end AlbouyMoeckel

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

/-- Positivity of the ordinary even-order Pfaffian for `f(r) = r^(-2)`: the Pfaffian input to the
first normalization of Corollary 5.3. The corollary and the Albouy–Moeckel conjecture themselves
are stated below. -/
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

/-! ## Bordered Pfaffians (Corollaries 5.1 and 5.2) -/

/-- **Border expansion**: `Pf [[0, Lᵀ], [-L, K]] = Z_{n+1}(K)`. (For even `n` both sides are
`0`.) -/
theorem pfaffian_singleBorder_eq_prefixSum (n : ℕ) (K : Matrix ℕ ℕ ℝ) :
    pfaffian (Icc 0 n) (singleBorder (fun _ => 1) K) = prefixSum n K (n + 1) := by
  sorry

/-- **Corollary 5.1, additive form**: `Pf [[0, Lᵀ], [-L, K]] ≥ K(1, n)^m` for odd `n = 2m + 1`.
More general than the paper: includes `n = 1`, where both sides are `1`. -/
theorem additive_single_border_bound (n : ℕ) (hn : Odd n) (K : Matrix ℕ ℕ ℝ)
    (hK : K ∈ additiveClass n) :
    pfaffian (Icc 0 n) (singleBorder (fun _ => 1) K) ≥ K 1 n ^ (n / 2) := by
  sorry

/-- **Corollary 5.1, kernel form**, with positivity. -/
theorem convex_single_border_bound (f : ℝ → ℝ) (hpos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < f t)
    (hanti : AntitoneOn f (Set.Ioi 0)) (hconv : ConvexOn ℝ (Set.Ioi 0) f) (n : ℕ) (hn : Odd n)
    (x : ℕ → ℝ) (hx : StrictMonoOn x (Set.Icc 1 n)) :
    pfaffian (Icc 0 n) (singleBorder (fun _ => 1) (kernel f x)) ≥ f (x n - x 1) ^ (n / 2) ∧
      f (x n - x 1) ^ (n / 2) > 0 := by
  sorry

/-- **Corollary 5.2, additive form**, for even `n = 2m ≥ 2`. -/
theorem additive_double_border_bound (n : ℕ) (hn : Even n) (h2 : 2 ≤ n) (K : Matrix ℕ ℕ ℝ)
    (hK : K ∈ additiveClass n) (x : ℕ → ℝ) (hx : StrictMonoOn x (Set.Icc 1 n)) :
    pfaffian (Icc 0 (n + 1)) (doubleBorder x (fun _ => 1) K) ≥
      K 1 n ^ (n / 2 - 1) * ∑ k ∈ Icc 1 (n / 2), (x (2 * k) - x (2 * k - 1)) := by
  sorry

/-- **Corollary 5.2, kernel form**, with the explicit lower bound and its positivity. -/
theorem convex_double_border_bound (f : ℝ → ℝ) (hpos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < f t)
    (hanti : AntitoneOn f (Set.Ioi 0)) (hconv : ConvexOn ℝ (Set.Ioi 0) f) (n : ℕ) (hn : Even n)
    (h2 : 2 ≤ n) (x : ℕ → ℝ) (hx : StrictMonoOn x (Set.Icc 1 n)) :
    pfaffian (Icc 0 (n + 1)) (doubleBorder x (fun _ => 1) (kernel f x)) ≥
        f (x n - x 1) ^ (n / 2 - 1) * ∑ k ∈ Icc 1 (n / 2), (x (2 * k) - x (2 * k - 1)) ∧
      f (x n - x 1) ^ (n / 2 - 1) * ∑ k ∈ Icc 1 (n / 2), (x (2 * k) - x (2 * k - 1)) > 0 := by
  sorry

/-! ## The coefficient functional and powers of two-forms -/

/-- In degree `n`, `topCoeff` is the determinant. -/
theorem topCoeff_ιMulti {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → Fin n → R) :
    topCoeff R n (ExteriorAlgebra.ιMulti R n v) = Matrix.det (Matrix.of v) := by
  sorry

/-- In degrees other than `n`, `topCoeff` is `0`. -/
theorem topCoeff_ιMulti_of_ne {R : Type*} [CommRing R] {n i : ℕ} (hi : i ≠ n)
    (v : Fin i → Fin n → R) :
    topCoeff R n (ExteriorAlgebra.ιMulti R i v) = 0 := by
  sorry

/-- The coefficient of `e_1 ∧ ⋯ ∧ e_n` in itself is `1`. -/
theorem topCoeff_topForm (R : Type*) [CommRing R] (n : ℕ) :
    topCoeff R n (topForm R n) = 1 := by
  sorry

/-- For `n = 2k`: `ω_A^k = k! Pf(A) e_1 ∧ ⋯ ∧ e_n`. -/
theorem twoForm_pow {R : Type*} [CommRing R] {n k : ℕ} (hn : n = 2 * k)
    (A : Matrix (Fin n) (Fin n) R) :
    twoForm A ^ k = ((k.factorial : R) * pfaffian univ A) • topForm R n := by
  sorry

/-- For `n = 2k + 1`: `ω_A^k ∧ v = k! Pf [[0, vᵀ], [-v, A]] e_1 ∧ ⋯ ∧ e_n`. -/
theorem twoForm_pow_mul_ι {R : Type*} [CommRing R] {n k : ℕ} (hn : n = 2 * k + 1)
    (A : Matrix (Fin n) (Fin n) R) (v : Fin n → R) :
    twoForm A ^ k * ExteriorAlgebra.ι R v =
      ((k.factorial : R) * pfaffian univ (borderMatrix v A)) • topForm R n := by
  sorry

/-- For `n = 2k + 2`:
`ω_A^k ∧ u ∧ v = -k! Pf [[0, 0, uᵀ], [0, 0, vᵀ], [-u, -v, A]] e_1 ∧ ⋯ ∧ e_n`. -/
theorem twoForm_pow_mul_ι_mul_ι {R : Type*} [CommRing R] {n k : ℕ} (hn : n = 2 * k + 2)
    (A : Matrix (Fin n) (Fin n) R) (u v : Fin n → R) :
    twoForm A ^ k * ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v =
      (-((k.factorial : R) * pfaffian univ (doubleBorderMatrix u v A))) • topForm R n := by
  sorry

/-! ## Albouy–Moeckel, equation (10) -/

/-- `n = 2k`: `α^k = K_n(x) e_1 ∧ ⋯ ∧ e_n`. -/
theorem amForm_pow_eq {n : ℕ} (φ : ℝ → ℝ) {k : ℕ} (hn : n = 2 * k) (x : Fin n → ℝ) :
    amForm φ x ^ k = amK φ x • topForm ℝ n := by
  sorry

/-- `n = 2k ≥ 2`: `α^(k-1) ∧ x ∧ L = K_n^{xL}(x) e_1 ∧ ⋯ ∧ e_n`. -/
theorem amForm_pow_mul_x_mul_L_eq {n : ℕ} (φ : ℝ → ℝ) {k : ℕ} (hk : 1 ≤ k) (hn : n = 2 * k)
    (x : Fin n → ℝ) :
    amForm φ x ^ (k - 1) * ExteriorAlgebra.ι ℝ x * ExteriorAlgebra.ι ℝ (amL n) =
      amKxL φ x • topForm ℝ n := by
  sorry

/-- `n = 2k + 1`: `α^k ∧ L = K_n^L(x) e_1 ∧ ⋯ ∧ e_n`. -/
theorem amForm_pow_mul_L_eq {n : ℕ} (φ : ℝ → ℝ) {k : ℕ} (hn : n = 2 * k + 1) (x : Fin n → ℝ) :
    amForm φ x ^ k * ExteriorAlgebra.ι ℝ (amL n) = amKL φ x • topForm ℝ n := by
  sorry

/-- `n = 2k + 1`: `α^k ∧ x = K_n^x(x) e_1 ∧ ⋯ ∧ e_n`. -/
theorem amForm_pow_mul_x_eq {n : ℕ} (φ : ℝ → ℝ) {k : ℕ} (hn : n = 2 * k + 1) (x : Fin n → ℝ) :
    amForm φ x ^ k * ExteriorAlgebra.ι ℝ x = amKx φ x • topForm ℝ n := by
  sorry

/-! ## The normalizations

The paper's display before Corollary 5.3. It needs `x_1 < ⋯ < x_n`, which the paper leaves
implicit there. -/

/-- `K_{2m} = (-1)^m m! Pf(A_f(x))`, `f(r) = r⁻²`. -/
theorem amK_eq_pfaffian (n : ℕ) (hn : Even n) (x : ℕ → ℝ) (hx : StrictMonoOn x (Set.Icc 1 n)) :
    amK newtonPhi (amConfig n x) =
      (-1) ^ (n / 2) * (n / 2).factorial *
        pfaffian (Icc 1 n) (kernel (fun r => r ^ (-2 : ℝ)) x) := by
  sorry

/-- `K^L_{2m+1} = (-1)^m m! Pf` of the singly bordered matrix. -/
theorem amKL_eq_pfaffian (n : ℕ) (hn : Odd n) (x : ℕ → ℝ) (hx : StrictMonoOn x (Set.Icc 1 n)) :
    amKL newtonPhi (amConfig n x) =
      (-1) ^ (n / 2) * (n / 2).factorial *
        pfaffian (Icc 0 n) (singleBorder (fun _ => 1) (kernel (fun r => r ^ (-2 : ℝ)) x)) := by
  sorry

/-- `K^{xL}_{2m} = (-1)^m (m-1)! Pf` of the doubly bordered matrix. -/
theorem amKxL_eq_pfaffian (n : ℕ) (hn : Even n) (h2 : 2 ≤ n) (x : ℕ → ℝ)
    (hx : StrictMonoOn x (Set.Icc 1 n)) :
    amKxL newtonPhi (amConfig n x) =
      (-1) ^ (n / 2) * (n / 2 - 1).factorial *
        pfaffian (Icc 0 (n + 1))
          (doubleBorder x (fun _ => 1) (kernel (fun r => r ^ (-2 : ℝ)) x)) := by
  sorry

/-! ## Permuting the bodies and the signs -/

/-- Permuting the bodies multiplies `K_n` by the sign of the permutation. -/
theorem amK_comp_perm {n : ℕ} (φ : ℝ → ℝ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    amK φ (x ∘ σ) = (Equiv.Perm.sign σ : ℝ) * amK φ x := by
  sorry

/-- Permuting the bodies multiplies `K_n^{xL}` by the sign of the permutation. -/
theorem amKxL_comp_perm {n : ℕ} (φ : ℝ → ℝ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    amKxL φ (x ∘ σ) = (Equiv.Perm.sign σ : ℝ) * amKxL φ x := by
  sorry

/-- Permuting the bodies multiplies `K_n^L` by the sign of the permutation. -/
theorem amKL_comp_perm {n : ℕ} (φ : ℝ → ℝ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    amKL φ (x ∘ σ) = (Equiv.Perm.sign σ : ℝ) * amKL φ x := by
  sorry

/-- For `x_1 < ⋯ < x_n` and even `n = 2m`, `K_n(x)` has the sign `(-1)^m`. -/
theorem amK_sign_of_strictMono {n : ℕ} (hn : Even n) {x : Fin n → ℝ} (hx : StrictMono x) :
    0 < (-1) ^ (n / 2) * amK newtonPhi x := by
  sorry

/-- For `x_1 < ⋯ < x_n` and odd `n = 2m + 1`, `K_n^L(x)` has the sign `(-1)^m`. -/
theorem amKL_sign_of_strictMono {n : ℕ} (hn : Odd n) {x : Fin n → ℝ} (hx : StrictMono x) :
    0 < (-1) ^ (n / 2) * amKL newtonPhi x := by
  sorry

/-- For `x_1 < ⋯ < x_n` and even `n = 2m ≥ 2`, `K_n^{xL}(x)` has the sign `(-1)^m`. -/
theorem amKxL_sign_of_strictMono {n : ℕ} (hn : Even n) (h2 : 2 ≤ n) {x : Fin n → ℝ}
    (hx : StrictMono x) :
    0 < (-1) ^ (n / 2) * amKxL newtonPhi x := by
  sorry

/-! ## Corollary 5.3 and the Albouy–Moeckel conjecture -/

/-- **Corollary 5.3**, ordered configurations. -/
theorem albouy_moeckel_of_strictMono {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x) :
    (Even n → amK newtonPhi x ≠ 0) ∧ (Even n → 2 ≤ n → amKxL newtonPhi x ≠ 0) ∧
      (Odd n → amKL newtonPhi x ≠ 0) := by
  sorry

/-- Configurations without collisions, in any order. The sorting step is implicit in the
paper. -/
theorem albouy_moeckel_of_injective {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x) :
    (Even n → amK newtonPhi x ≠ 0) ∧ (Even n → 2 ≤ n → amKxL newtonPhi x ≠ 0) ∧
      (Odd n → amKL newtonPhi x ≠ 0) := by
  sorry

/-- The nonsingular configurations are those of at least two bodies without collisions. -/
theorem amNonsingular_iff {n : ℕ} {x : Fin n → ℝ} :
    AMNonsingular x ↔ 2 ≤ n ∧ Function.Injective x := by
  sorry

/-- **The Albouy–Moeckel conjecture.** For the Newtonian potential, `K_n(x)` and `K_n^{xL}(x)`
(`n` even) and `K_n^L(x)` (`n` odd) are nonzero for all nonsingular configurations `x`. -/
theorem albouy_moeckel_conjecture (n : ℕ) (x : Fin n → ℝ) (hx : AMNonsingular x) :
    (Even n → amK newtonPhi x ≠ 0 ∧ amKxL newtonPhi x ≠ 0) ∧
      (Odd n → amKL newtonPhi x ≠ 0) := by
  sorry

end ConvexPfaffian
