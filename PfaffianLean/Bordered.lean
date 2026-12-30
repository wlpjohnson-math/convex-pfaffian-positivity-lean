module

public import PfaffianLean.Rainbow

/-!
# Bordered Pfaffians

* Singly bordered Pfaffian: for odd `n = 2m + 1`, `K ∈ 𝒜_n` and `L = (1, …, 1)`,
  `Pf [[0, Lᵀ], [-L, K]] ≥ K(1, n)^m`.
* Doubly bordered Pfaffian: for even `n = 2m ≥ 2`, `K ∈ 𝒜_n` and `x_1 < ⋯ < x_n`,
  `Pf [[0, 0, xᵀ], [0, 0, Lᵀ], [-x, -L, K]] ≥ K(1, n)^(m-1) ∑_{k=1}^{m} (x_{2k} - x_{2k-1})`.

Each has a kernel form, for `K = A_f(x)`.

## Index conventions

`singleBorder u A` puts the border at the new index `0` and leaves the points on `[n] = Icc 1 n`,
so the bordered matrix lives on `Icc 0 n = insert 0 (Icc 1 n)`. The first-row expansion
`pfaffian_insert_of_forall_lt` then applies directly, and its cofactors are the
`Pf([n] ∖ {t})` of `prefixSum`, with no reindexing. (`oneBorder` in `Rainbow.lean` instead numbers
the new point `1` and shifts the others, because it must be a family on `[n + 1]`.)

`doubleBorder u v A` needs two indices below the points. The border rows are `0` (the row of `u`)
and `1` (the row of `v`), and the point `k ∈ [n]` has index `k + 1`, so the bordered matrix lives
on `Icc 0 (n + 1)`.

Both definitions fill in the entries below the diagonal as the paper does. `pfaffian` does not
read them.
-/

@[expose] public section

open Finset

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

/-! ### The singly bordered Pfaffian -/

/-- **Border expansion.** The Pfaffian of `K` bordered by `L = (1, …, 1)` is the full alternating
prefix sum: `Pf [[0, Lᵀ], [-L, K]] = Z_{n+1}(K)`. (For even `n` both sides are `0`.) -/
theorem pfaffian_singleBorder_eq_prefixSum (n : ℕ) (K : Matrix ℕ ℕ ℝ) :
    pfaffian (Icc 0 n) (singleBorder (fun _ => 1) K) = prefixSum n K (n + 1) := by
  sorry

/-- **Singly bordered Pfaffian.** For odd `n = 2m + 1` and `K ∈ 𝒜_n`, with `L = (1, …, 1)`:
`Pf [[0, Lᵀ], [-L, K]] ≥ K(1, n)^m`. (For `n = 1` both sides are `1`.) -/
theorem additive_single_border_bound (n : ℕ) (hn : Odd n) (K : Matrix ℕ ℕ ℝ)
    (hK : K ∈ additiveClass n) :
    pfaffian (Icc 0 n) (singleBorder (fun _ => 1) K) ≥ K 1 n ^ (n / 2) := by
  sorry

/-- **Singly bordered Pfaffian, kernel form.** For `f` positive, nonincreasing and convex on
`(0, ∞)`, odd `n = 2m + 1` and `x_1 < ⋯ < x_n`, with `L = (1, …, 1)`:
`Pf [[0, Lᵀ], [-L, A_f(x)]] ≥ f(x_n - x_1)^m > 0`. -/
theorem convex_single_border_bound (f : ℝ → ℝ) (hpos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < f t)
    (hanti : AntitoneOn f (Set.Ioi 0)) (hconv : ConvexOn ℝ (Set.Ioi 0) f) (n : ℕ) (hn : Odd n)
    (x : ℕ → ℝ) (hx : StrictMonoOn x (Set.Icc 1 n)) :
    pfaffian (Icc 0 n) (singleBorder (fun _ => 1) (kernel f x)) ≥ f (x n - x 1) ^ (n / 2) ∧
      f (x n - x 1) ^ (n / 2) > 0 := by
  sorry

/-! ### The doubly bordered Pfaffian -/

/-- **Doubly bordered Pfaffian.** For even `n = 2m ≥ 2`, `K ∈ 𝒜_n` and `x_1 < ⋯ < x_n`, with
`L = (1, …, 1)`: `Pf [[0, 0, xᵀ], [0, 0, Lᵀ], [-x, -L, K]] ≥
K(1, n)^(m-1) ∑_{k=1}^{m} (x_{2k} - x_{2k-1})`. -/
theorem additive_double_border_bound (n : ℕ) (hn : Even n) (h2 : 2 ≤ n) (K : Matrix ℕ ℕ ℝ)
    (hK : K ∈ additiveClass n) (x : ℕ → ℝ) (hx : StrictMonoOn x (Set.Icc 1 n)) :
    pfaffian (Icc 0 (n + 1)) (doubleBorder x (fun _ => 1) K) ≥
      K 1 n ^ (n / 2 - 1) * ∑ k ∈ Icc 1 (n / 2), (x (2 * k) - x (2 * k - 1)) := by
  sorry

/-- **Doubly bordered Pfaffian, kernel form.** For `f` positive, nonincreasing and convex on
`(0, ∞)`, even `n = 2m ≥ 2` and `x_1 < ⋯ < x_n`, with `L = (1, …, 1)`:
`Pf [[0, 0, xᵀ], [0, 0, Lᵀ], [-x, -L, A_f(x)]] ≥
f(x_n - x_1)^(m-1) ∑_{k=1}^{m} (x_{2k} - x_{2k-1}) > 0`. -/
theorem convex_double_border_bound (f : ℝ → ℝ) (hpos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < f t)
    (hanti : AntitoneOn f (Set.Ioi 0)) (hconv : ConvexOn ℝ (Set.Ioi 0) f) (n : ℕ) (hn : Even n)
    (h2 : 2 ≤ n) (x : ℕ → ℝ) (hx : StrictMonoOn x (Set.Icc 1 n)) :
    pfaffian (Icc 0 (n + 1)) (doubleBorder x (fun _ => 1) (kernel f x)) ≥
        f (x n - x 1) ^ (n / 2 - 1) * ∑ k ∈ Icc 1 (n / 2), (x (2 * k) - x (2 * k - 1)) ∧
      f (x n - x 1) ^ (n / 2 - 1) * ∑ k ∈ Icc 1 (n / 2), (x (2 * k) - x (2 * k - 1)) > 0 := by
  sorry
