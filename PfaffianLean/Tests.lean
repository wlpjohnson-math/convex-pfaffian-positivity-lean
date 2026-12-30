module

public import PfaffianLean.Pfaffian
public import PfaffianLean.AlbouyMoeckel
meta import PfaffianLean.Pfaffian -- for the `#guard` evaluation below

/-!
# Sanity tests for the Pfaffian

Small cases of the definition: the `2 × 2` and `4 × 4` formulas, a numerical `4 × 4` value
evaluated by `#guard`, and `Pf(𝒯) = 1` for the skew matrix `𝒯` with all upper entries `1` at
`n = 2, 4, 6`.

Small cases of the bordered matrices, of the two-form identities and of the Albouy–Moeckel
functions: `n = 1, 3` for one border, `n = 2` for two borders, and `K_2`, `K_2^{xL}`, `K_1^L` in
closed form. These are proved without the general theorems, so they test the statements.
-/

@[expose] public section

open Finset

namespace PfaffianTests

variable {R : Type*} [CommRing R]

/-- `Pf` of a `2 × 2` matrix: `Pf [[0, a], [-a, 0]] = a`. -/
theorem pfaffian_Icc_two (A : Matrix ℕ ℕ R) : pfaffian (Icc 1 2) A = A 1 2 := by
  rw [show (Icc 1 2 : Finset ℕ) = insert 1 {2} by decide]
  simp [pfaffian_insert_of_forall_lt, pfaffian_empty, filter_singleton]

/-- The `4 × 4` formula: `Pf A = A₁₂ A₃₄ - A₁₃ A₂₄ + A₁₄ A₂₃`. -/
theorem pfaffian_Icc_four (A : Matrix ℕ ℕ R) :
    pfaffian (Icc 1 4) A = A 1 2 * A 3 4 - A 1 3 * A 2 4 + A 1 4 * A 2 3 := by
  rw [show (Icc 1 4 : Finset ℕ) = insert 1 (insert 2 (insert 3 {4})) by decide]
  simp [pfaffian_insert_of_forall_lt, pfaffian_empty, sum_insert, filter_insert,
    erase_insert_of_ne, filter_singleton]
  ring

-- A numerical `4 × 4` value, for the skew matrix with `A_ij = 10 i + j` for `i < j`:
-- `A₁₂ A₃₄ - A₁₃ A₂₄ + A₁₄ A₂₃ = 408 - 312 + 322 = 418`. `#guard` succeeds silently, which the
-- `#`-command linter would flag.
set_option linter.hashCommand false in
#guard pfaffian (Icc 1 4) (Matrix.of fun i j => ((10 * i + j : ℕ) : ℤ)) = 418

/-- The skew matrix `𝒯` with all upper entries `1`. -/
def skewOnes : Matrix ℕ ℕ R :=
  skewExtension (Matrix.of fun _ _ => 1)

theorem pfaffian_skewOnes_two : pfaffian (Icc 1 2) (skewOnes : Matrix ℕ ℕ R) = 1 := by
  rw [pfaffian_Icc_two]
  simp [skewOnes, skewExtension]

theorem pfaffian_skewOnes_four : pfaffian (Icc 1 4) (skewOnes : Matrix ℕ ℕ R) = 1 := by
  rw [pfaffian_Icc_four]
  simp [skewOnes, skewExtension]

theorem pfaffian_skewOnes_six : pfaffian (Icc 1 6) (skewOnes : Matrix ℕ ℕ R) = 1 := by
  rw [show (Icc 1 6 : Finset ℕ) = insert 1 (insert 2 (insert 3 (insert 4 (insert 5 {6})))) by
    decide]
  simp [pfaffian_insert_of_forall_lt, pfaffian_empty, sum_insert, filter_insert,
    erase_insert_of_ne, filter_singleton, skewOnes, skewExtension]
  norm_num

/-! ### Bordered matrices -/

/-- One border, one point: `Pf [[0, u₁], [-u₁, 0]] = u₁`. -/
theorem pfaffian_singleBorder_one (u : ℕ → R) (A : Matrix ℕ ℕ R) :
    pfaffian (Icc 0 1) (singleBorder u A) = u 1 := by
  rw [show (Icc 0 1 : Finset ℕ) = insert 0 {1} by decide]
  simp [pfaffian_insert_of_forall_lt, pfaffian_empty, filter_singleton, singleBorder]

/-- One border, three points: `Pf = u₁ A₂₃ - u₂ A₁₃ + u₃ A₁₂`. -/
theorem pfaffian_singleBorder_three (u : ℕ → R) (A : Matrix ℕ ℕ R) :
    pfaffian (Icc 0 3) (singleBorder u A) = u 1 * A 2 3 - u 2 * A 1 3 + u 3 * A 1 2 := by
  rw [show (Icc 0 3 : Finset ℕ) = insert 0 (insert 1 (insert 2 {3})) by decide]
  simp [pfaffian_insert_of_forall_lt, pfaffian_empty, sum_insert, filter_insert,
    erase_insert_of_ne, filter_singleton, singleBorder]
  ring

/-- Two borders, two points: `Pf = u₂ v₁ - u₁ v₂`. For `v = L` this is `u₂ - u₁`, the bound of
`additive_double_border_bound` with equality. -/
theorem pfaffian_doubleBorder_two (u v : ℕ → R) (A : Matrix ℕ ℕ R) :
    pfaffian (Icc 0 3) (doubleBorder u v A) = u 2 * v 1 - u 1 * v 2 := by
  rw [show (Icc 0 3 : Finset ℕ) = insert 0 (insert 1 (insert 2 {3})) by decide]
  simp [pfaffian_insert_of_forall_lt, pfaffian_empty, sum_insert, filter_insert,
    erase_insert_of_ne, filter_singleton, doubleBorder]
  ring

/-- The entries of the paper's doubly bordered matrix, on `Fin 4`. -/
theorem doubleBorderMatrix_two (u₀ u₁ v₀ v₁ a b c d : R) :
    doubleBorderMatrix ![u₀, u₁] ![v₀, v₁] !![a, b; c, d] =
      !![0, 0, u₀, u₁; 0, 0, v₀, v₁; -u₀, -v₀, a, b; -u₁, -v₁, c, d] := by
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | simp [doubleBorderMatrix, borderMatrix]

/-! ### Two-forms -/

/-- The `4 × 4` formula on `Fin 4`. -/
theorem pfaffian_univ_four (A : Matrix (Fin 4) (Fin 4) R) :
    pfaffian univ A = A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2 := by
  rw [show (univ : Finset (Fin 4)) = insert 0 (insert 1 (insert 2 {3})) by decide]
  simp [pfaffian_insert_of_forall_lt, pfaffian_empty, sum_insert, filter_insert,
    erase_insert_of_ne, filter_singleton]
  ring

/-- `topCoeff` of a product of two vectors in `R²` is the `2 × 2` determinant. -/
theorem topCoeff_ι_mul_ι (u v : Fin 2 → R) :
    topCoeff R 2 (ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v) = u 0 * v 1 - u 1 * v 0 := by
  have h : ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v = ExteriorAlgebra.ιMulti R 2 ![u, v] := by
    simp [ExteriorAlgebra.ιMulti_apply]
  rw [h, topCoeff_ιMulti, Matrix.det_fin_two]
  simp

/-- `topCoeff` of a product of three vectors in `R³` is the `3 × 3` determinant. -/
theorem topCoeff_ι_mul_ι_mul_ι (u v w : Fin 3 → R) :
    topCoeff R 3 (ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v * ExteriorAlgebra.ι R w) =
      Matrix.det !![u 0, u 1, u 2; v 0, v 1, v 2; w 0, w 1, w 2] := by
  have h : ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v * ExteriorAlgebra.ι R w =
      ExteriorAlgebra.ιMulti R 3 ![u, v, w] := by
    simp [ExteriorAlgebra.ιMulti_apply, mul_assoc]
  rw [h, topCoeff_ιMulti]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The case `n = 2`, `k = 1` of `twoForm_pow`. -/
theorem topCoeff_twoForm_two (A : Matrix (Fin 2) (Fin 2) R) :
    topCoeff R 2 (twoForm A) = A 0 1 := by
  simp [twoForm, Fin.sum_univ_two, show Ioi (0 : Fin 2) = {1} by decide,
    show Ioi (1 : Fin 2) = ∅ by decide, topCoeff_ι_mul_ι]

/-- The case `n = 3`, `k = 1` of `twoForm_pow_mul_ι`, sign included. -/
theorem topCoeff_twoForm_mul_ι_three (A : Matrix (Fin 3) (Fin 3) R) (v : Fin 3 → R) :
    topCoeff R 3 (twoForm A * ExteriorAlgebra.ι R v) = pfaffian univ (borderMatrix v A) := by
  rw [pfaffian_univ_four]
  change _ = v 0 * A 1 2 - v 1 * A 0 2 + v 2 * A 0 1
  simp [twoForm, Fin.sum_univ_three, show Ioi (0 : Fin 3) = {1, 2} by decide,
    show Ioi (1 : Fin 3) = {2} by decide, show Ioi (2 : Fin 3) = ∅ by decide, add_mul,
    topCoeff_ι_mul_ι_mul_ι, Matrix.det_fin_three]
  ring

/-- The case `n = 2`, `k = 0` of `twoForm_pow_mul_ι_mul_ι`, with its minus sign. -/
theorem topCoeff_ι_mul_ι_eq_neg_pfaffian (A : Matrix (Fin 2) (Fin 2) R) (u v : Fin 2 → R) :
    topCoeff R 2 (ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v) =
      -pfaffian univ (doubleBorderMatrix u v A) := by
  rw [pfaffian_univ_four, topCoeff_ι_mul_ι]
  change _ = -(0 * A 0 1 - u 0 * v 1 + u 1 * v 0)
  ring

/-! ### Albouy–Moeckel functions -/

/-- `K_2(x) = φ((x₁ - x₂)²) (x₁ - x₂)`, for every force law. -/
theorem amK_two (φ : ℝ → ℝ) (x : Fin 2 → ℝ) :
    amK φ x = φ ((x 0 - x 1) ^ 2) * (x 0 - x 1) := by
  rw [amK, amForm_eq_twoForm, show 2 / 2 = 1 from rfl, pow_one, topCoeff_twoForm_two]
  rfl

/-- `K_2^{xL}(x) = x₁ - x₂`, for every force law. -/
theorem amKxL_two (φ : ℝ → ℝ) (x : Fin 2 → ℝ) : amKxL φ x = x 0 - x 1 := by
  rw [amKxL, show 2 / 2 - 1 = 0 from rfl, pow_zero, one_mul, topCoeff_ι_mul_ι]
  simp [amL]

/-- `K_1^L(x) = 1`: the case `n = 1` is not degenerate. -/
theorem amKL_one (φ : ℝ → ℝ) (x : Fin 1 → ℝ) : amKL φ x = 1 := by
  have h : ExteriorAlgebra.ι ℝ (amL 1) = ExteriorAlgebra.ιMulti ℝ 1 ![amL 1] := by
    simp [ExteriorAlgebra.ιMulti_apply]
  rw [amKL, show 1 / 2 = 0 from rfl, pow_zero, one_mul, h, topCoeff_ιMulti]
  simp [amL]

/-- `K_0(x) = 1`. -/
theorem amK_zero (φ : ℝ → ℝ) (x : Fin 0 → ℝ) : amK φ x = 1 := by
  have h : (1 : ExteriorAlgebra ℝ (Fin 0 → ℝ)) = ExteriorAlgebra.ιMulti ℝ 0 ![] := by simp
  rw [amK, show 0 / 2 = 0 from rfl, pow_zero, h, topCoeff_ιMulti]
  simp

/-- `K_0^{xL}(x) = 0`: the hypothesis `2 ≤ n` for `K_n^{xL}` cannot be dropped. -/
theorem amKxL_zero (φ : ℝ → ℝ) (x : Fin 0 → ℝ) : amKxL φ x = 0 := by
  rw [amKxL, Subsingleton.elim x 0, map_zero, mul_zero, zero_mul, map_zero]

/-- A numerical value: `K_2(0, 2) = -1/4` for the Newtonian law, that is, `-(x₂ - x₁)⁻²`. -/
theorem amK_newtonPhi_two : amK newtonPhi ![0, 2] = -(1 / 4) := by
  have h : ((2 : ℝ) ^ 2) ^ (-(3 / 2 : ℝ)) = 1 / 8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((2 : ℕ) : ℝ) * -(3 / 2) = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num
  rw [amK_two]
  simp only [newtonPhi, Matrix.cons_val_zero, Matrix.cons_val_one, zero_sub, neg_sq, h]
  norm_num

end PfaffianTests
