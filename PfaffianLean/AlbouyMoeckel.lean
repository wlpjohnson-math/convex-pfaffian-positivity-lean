module

public import PfaffianLean.Bordered
public import PfaffianLean.ExteriorPfaffian
public import PfaffianLean.PowerKernels

/-!
# The Albouy–Moeckel conjecture

A. Albouy and R. Moeckel, *The inverse problem for collinear central configurations* (2000),
§2–3. For a configuration `x ∈ ℝⁿ` and a force law `φ`, put

`α = ∑_{i<j} S_ij (x_i - x_j) e_i ∧ e_j`, `S_ij = φ(r_ij²)`, `r_ij = |x_i - x_j|`,

and `L = (1, …, 1)`. Their Pfaffian functions are defined by their equation (10):

* `n = 2k`: `α^k = K_n(x) e_1 ∧ ⋯ ∧ e_n` and `α^(k-1) ∧ x ∧ L = K_n^{xL}(x) e_1 ∧ ⋯ ∧ e_n`;
* `n = 2k + 1`: `α^k ∧ L = K_n^L(x) e_1 ∧ ⋯ ∧ e_n` and `α^k ∧ x = K_n^x(x) e_1 ∧ ⋯ ∧ e_n`.

They conjecture that for the Newtonian law `φ(s) = s^(-3/2)` the functions `K_n`, `K_n^{xL}` and
`K_n^L` vanish at no nonsingular configuration (`albouy_moeckel_conjecture`). The fourth function
`K_n^x` is not part of the conjecture: it is not translation invariant and can vanish.

Here `amK`, `amKxL`, `amKL` and `amKx` are the coefficients of `e_1 ∧ ⋯ ∧ e_n` (`topCoeff`) in the
left-hand sides, with `k = n / 2`; the theorems `amForm_pow_eq`, … are equation (10). The functions
are defined for every `n`; for `n` of the wrong parity they are `0` and mean nothing.

## Signs, checked by hand

For `x_1 < ⋯ < x_n` the Newtonian entry is
`α_ij = |x_i - x_j|⁻³ (x_i - x_j) = -(x_j - x_i)⁻² = -f(x_j - x_i)`, `f(r) = r⁻²`. So `α = -ω`,
with `ω` the two-form of `A_f(x)`, and `twoForm_pow`, `twoForm_pow_mul_ι` and
`twoForm_pow_mul_ι_mul_ι` give

* `K_{2m} = (-1)^m m! Pf(A_f)`;
* `K^L_{2m+1} = (-1)^m m! Pf(single border)`;
* `K^{xL}_{2m} = (-1)^(m-1) · (-(m-1)!) Pf(double border) = (-1)^m (m-1)! Pf(double border)`.

These are the paper's formulas. For `n = 2`: `K_2 = -(x_2 - x_1)⁻²`; and
`x ∧ L = (x_1 - x_2) e_1 ∧ e_2`, so `K^{xL}_2 = x_1 - x_2`, while `Pf(double border) = x_2 - x_1`.
For `n = 1`: `K^L_1 = 1`.
-/

@[expose] public section

open Finset

variable {n : ℕ}

/-! ### Definitions -/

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

/-! ### Equation (10): the functions are the coefficients -/

/-- `α` is the two-form of the matrix `α_ij = φ((x_i - x_j)²) (x_i - x_j)`. -/
theorem amForm_eq_twoForm (φ : ℝ → ℝ) (x : Fin n → ℝ) :
    amForm φ x = twoForm (Matrix.of fun i j => φ ((x i - x j) ^ 2) * (x i - x j)) :=
  rfl

/-- `α^k` has degree `2k`. -/
theorem amForm_pow_mem (φ : ℝ → ℝ) (x : Fin n → ℝ) (k : ℕ) :
    amForm φ x ^ k ∈ ⋀[ℝ]^(2 * k) (Fin n → ℝ) := by
  rw [ExteriorAlgebra.exteriorPower, pow_mul]
  exact Submodule.pow_mem_pow _ (twoForm_mem _) k

/-- Albouy–Moeckel (10), `n = 2k`: `α^k = K_n(x) e_1 ∧ ⋯ ∧ e_n`. -/
theorem amForm_pow_eq (φ : ℝ → ℝ) {k : ℕ} (hn : n = 2 * k) (x : Fin n → ℝ) :
    amForm φ x ^ k = amK φ x • topForm ℝ n := by
  have hk : n / 2 = k := by omega
  rw [amK, hk]
  refine eq_topCoeff_smul_topForm ?_
  have h := amForm_pow_mem φ x k
  rwa [← hn] at h

/-- Albouy–Moeckel (10), `n = 2k ≥ 2`: `α^(k-1) ∧ x ∧ L = K_n^{xL}(x) e_1 ∧ ⋯ ∧ e_n`. -/
theorem amForm_pow_mul_x_mul_L_eq (φ : ℝ → ℝ) {k : ℕ} (hk : 1 ≤ k) (hn : n = 2 * k)
    (x : Fin n → ℝ) :
    amForm φ x ^ (k - 1) * ExteriorAlgebra.ι ℝ x * ExteriorAlgebra.ι ℝ (amL n) =
      amKxL φ x • topForm ℝ n := by
  have hk' : n / 2 = k := by omega
  rw [amKxL, hk']
  refine eq_topCoeff_smul_topForm ?_
  have h := Submodule.mul_mem_mul (Submodule.mul_mem_mul (amForm_pow_mem φ x (k - 1))
    (LinearMap.mem_range_self (ExteriorAlgebra.ι ℝ) x))
    (LinearMap.mem_range_self (ExteriorAlgebra.ι ℝ) (amL n))
  rwa [ExteriorAlgebra.exteriorPower, ← pow_succ, ← pow_succ,
    show 2 * (k - 1) + 1 + 1 = n by omega] at h

/-- Albouy–Moeckel (10), `n = 2k + 1`: `α^k ∧ L = K_n^L(x) e_1 ∧ ⋯ ∧ e_n`. -/
theorem amForm_pow_mul_L_eq (φ : ℝ → ℝ) {k : ℕ} (hn : n = 2 * k + 1) (x : Fin n → ℝ) :
    amForm φ x ^ k * ExteriorAlgebra.ι ℝ (amL n) = amKL φ x • topForm ℝ n := by
  have hk : n / 2 = k := by omega
  rw [amKL, hk]
  refine eq_topCoeff_smul_topForm ?_
  have h := Submodule.mul_mem_mul (amForm_pow_mem φ x k)
    (LinearMap.mem_range_self (ExteriorAlgebra.ι ℝ) (amL n))
  rwa [ExteriorAlgebra.exteriorPower, ← pow_succ, ← hn] at h

/-- Albouy–Moeckel (10), `n = 2k + 1`: `α^k ∧ x = K_n^x(x) e_1 ∧ ⋯ ∧ e_n`. -/
theorem amForm_pow_mul_x_eq (φ : ℝ → ℝ) {k : ℕ} (hn : n = 2 * k + 1) (x : Fin n → ℝ) :
    amForm φ x ^ k * ExteriorAlgebra.ι ℝ x = amKx φ x • topForm ℝ n := by
  have hk : n / 2 = k := by omega
  rw [amKx, hk]
  refine eq_topCoeff_smul_topForm ?_
  have h := Submodule.mul_mem_mul (amForm_pow_mem φ x k)
    (LinearMap.mem_range_self (ExteriorAlgebra.ι ℝ) x)
  rwa [ExteriorAlgebra.exteriorPower, ← pow_succ, ← hn] at h

/-! ### The normalizations -/

/-- On ordered configurations the Newtonian two-form is minus the two-form of the kernel
`f(r) = r⁻²`. -/
theorem amForm_newtonPhi_eq_neg_twoForm (x : ℕ → ℝ) (hx : StrictMonoOn x (Set.Icc 1 n)) :
    amForm newtonPhi (amConfig n x) = (-1 : ℝ) • twoForm (Matrix.of fun i j : Fin n =>
      kernel (fun r => r ^ (-2 : ℝ)) x (i.val + 1) (j.val + 1)) := by
  rw [amForm, twoForm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [smul_smul]
  congr 1
  have hij : i.val < j.val := by simpa using hj
  have hd : 0 < x (j.val + 1) - x (i.val + 1) :=
    sub_pos.2 (hx ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega))
  simp only [newtonPhi, amConfig, kernel, Matrix.of_apply]
  set d := x (j.val + 1) - x (i.val + 1) with hdd
  have h1 : x (i.val + 1) - x (j.val + 1) = -d := by rw [hdd]; ring
  have h2 : (d ^ 2) ^ (-(3 / 2) : ℝ) = d ^ (-3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd.le]
    norm_num
  have h3 : d ^ (-2 : ℝ) = d ^ (-3 : ℝ) * d := by
    rw [show (-2 : ℝ) = -3 + 1 by norm_num, Real.rpow_add hd, Real.rpow_one]
  rw [h1, neg_sq, h2, h3]
  ring

/-- The indices `i ↦ i` of `Fin (m + 1)` fill `[0, m]`. -/
theorem image_val_univ_eq_Icc (m : ℕ) :
    (univ : Finset (Fin (m + 1))).image Fin.val = Icc 0 m := by
  ext k
  simp only [mem_image, mem_univ, true_and, mem_Icc, Nat.zero_le]
  exact ⟨fun ⟨i, hi⟩ => by omega, fun hk => ⟨⟨k, by omega⟩, rfl⟩⟩

/-- **Normalization of `K_{2m}`.** For `x_1 < ⋯ < x_n`, `n = 2m` and `f(r) = r⁻²`:
`K_n(x) = (-1)^m m! Pf(A_f(x))`. -/
theorem amK_eq_pfaffian (n : ℕ) (hn : Even n) (x : ℕ → ℝ) (hx : StrictMonoOn x (Set.Icc 1 n)) :
    amK newtonPhi (amConfig n x) =
      (-1) ^ (n / 2) * (n / 2).factorial *
        pfaffian (Icc 1 n) (kernel (fun r => r ^ (-2 : ℝ)) x) := by
  obtain ⟨m, hm⟩ := hn
  have hm2 : n = 2 * m := by omega
  have hdiv : n / 2 = m := by omega
  set B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    kernel (fun r => r ^ (-2 : ℝ)) x (i.val + 1) (j.val + 1) with hB
  have hPf : pfaffian univ B = pfaffian (Icc 1 n) (kernel (fun r => r ^ (-2 : ℝ)) x) := by
    have hψ : StrictMono fun i : Fin n => i.val + 1 := fun a b h => Nat.succ_lt_succ h
    have himg : (univ : Finset (Fin n)).image (fun i => i.val + 1) = Icc 1 n := by
      ext k
      simp only [mem_image, mem_univ, true_and, mem_Icc]
      exact ⟨fun ⟨i, hi⟩ => by omega, fun hk => ⟨⟨k - 1, by omega⟩, by simp; omega⟩⟩
    rw [← himg, pfaffian_image_strictMono hψ]
    rfl
  rw [amK, amForm_newtonPhi_eq_neg_twoForm x hx, ← hB, smul_pow, hdiv, twoForm_pow hm2,
    map_smul, map_smul, topCoeff_topForm, hPf]
  simp only [smul_eq_mul]
  ring

/-- **Normalization of `K^L_{2m+1}`.** For `x_1 < ⋯ < x_n`, `n = 2m + 1` and `f(r) = r⁻²`:
`K_n^L(x) = (-1)^m m! Pf [[0, Lᵀ], [-L, A_f(x)]]`. -/
theorem amKL_eq_pfaffian (n : ℕ) (hn : Odd n) (x : ℕ → ℝ) (hx : StrictMonoOn x (Set.Icc 1 n)) :
    amKL newtonPhi (amConfig n x) =
      (-1) ^ (n / 2) * (n / 2).factorial *
        pfaffian (Icc 0 n) (singleBorder (fun _ => 1) (kernel (fun r => r ^ (-2 : ℝ)) x)) := by
  obtain ⟨m, hm⟩ := hn
  have hdiv : n / 2 = m := by omega
  set B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    kernel (fun r => r ^ (-2 : ℝ)) x (i.val + 1) (j.val + 1) with hB
  have hPf : pfaffian univ (borderMatrix (amL n) B) =
      pfaffian (Icc 0 n) (singleBorder (fun _ => 1) (kernel (fun r => r ^ (-2 : ℝ)) x)) := by
    rw [← image_val_univ_eq_Icc, pfaffian_image_strictMono Fin.val_strictMono]
    refine pfaffian_congr fun a _ b _ hab => ?_
    cases b using Fin.cases with
    | zero => exact absurd hab (Fin.not_lt_zero _)
    | succ b =>
      cases a using Fin.cases with
      | zero => simp [borderMatrix, singleBorder, amL]
      | succ a => simp [borderMatrix, singleBorder, hB]
  rw [amKL, amForm_newtonPhi_eq_neg_twoForm x hx, ← hB, smul_pow, hdiv, smul_mul_assoc,
    twoForm_pow_mul_ι hm, map_smul, map_smul, topCoeff_topForm, hPf]
  simp only [smul_eq_mul]
  ring

/-- **Normalization of `K^{xL}_{2m}`.** For `x_1 < ⋯ < x_n`, `n = 2m ≥ 2` and `f(r) = r⁻²`:
`K_n^{xL}(x) = (-1)^m (m-1)! Pf [[0, 0, xᵀ], [0, 0, Lᵀ], [-x, -L, A_f(x)]]`. -/
theorem amKxL_eq_pfaffian (n : ℕ) (hn : Even n) (h2 : 2 ≤ n) (x : ℕ → ℝ)
    (hx : StrictMonoOn x (Set.Icc 1 n)) :
    amKxL newtonPhi (amConfig n x) =
      (-1) ^ (n / 2) * (n / 2 - 1).factorial *
        pfaffian (Icc 0 (n + 1))
          (doubleBorder x (fun _ => 1) (kernel (fun r => r ^ (-2 : ℝ)) x)) := by
  obtain ⟨m, hm⟩ := hn
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hk : n = 2 * k + 2 := by omega
  have hdiv : n / 2 = k + 1 := by omega
  set B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    kernel (fun r => r ^ (-2 : ℝ)) x (i.val + 1) (j.val + 1) with hB
  have hPf : pfaffian univ (doubleBorderMatrix (amConfig n x) (amL n) B) =
      pfaffian (Icc 0 (n + 1))
        (doubleBorder x (fun _ => 1) (kernel (fun r => r ^ (-2 : ℝ)) x)) := by
    rw [← image_val_univ_eq_Icc, pfaffian_image_strictMono Fin.val_strictMono]
    refine pfaffian_congr fun a _ b _ hab => ?_
    cases b using Fin.cases with
    | zero => exact absurd hab (Fin.not_lt_zero _)
    | succ b =>
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => simp [doubleBorderMatrix, borderMatrix, doubleBorder]
        | succ b => simp [doubleBorderMatrix, borderMatrix, doubleBorder, amConfig]
      | succ a =>
        cases b using Fin.cases with
        | zero => exact absurd (Fin.succ_lt_succ_iff.1 hab) (Fin.not_lt_zero _)
        | succ b =>
          cases a using Fin.cases with
          | zero => simp [doubleBorderMatrix, borderMatrix, doubleBorder, amL]
          | succ a => simp [doubleBorderMatrix, borderMatrix, doubleBorder, hB]
  rw [amKxL, amForm_newtonPhi_eq_neg_twoForm x hx, ← hB, smul_pow, hdiv, Nat.add_sub_cancel,
    smul_mul_assoc, smul_mul_assoc, twoForm_pow_mul_ι_mul_ι hk, map_smul, map_smul,
    topCoeff_topForm, hPf]
  simp only [smul_eq_mul, pow_succ]
  ring

/-! ### Permuting the bodies -/

/-- Permuting the coordinates of `ℝⁿ` multiplies the top coefficient by the sign of the
permutation. -/
theorem topCoeff_map_funLeft (σ : Equiv.Perm (Fin n)) (z : ExteriorAlgebra ℝ (Fin n → ℝ)) :
    topCoeff ℝ n (ExteriorAlgebra.map (LinearMap.funLeft ℝ ℝ σ) z) =
      (Equiv.Perm.sign σ : ℝ) * topCoeff ℝ n z := by
  have h : (topCoeff ℝ n).comp (ExteriorAlgebra.map (LinearMap.funLeft ℝ ℝ σ)).toLinearMap =
      (Equiv.Perm.sign σ : ℝ) • topCoeff ℝ n := by
    refine ExteriorAlgebra.lhom_ext fun i => AlternatingMap.ext fun v => ?_
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      ExteriorAlgebra.map_apply_ιMulti, LinearMap.smul_apply, smul_eq_mul]
    by_cases hi : i = n
    · subst hi
      rw [topCoeff_ιMulti, topCoeff_ιMulti, ← Matrix.det_permute' σ]
      rfl
    · rw [topCoeff_ιMulti_of_ne hi, topCoeff_ιMulti_of_ne hi, mul_zero]
  exact LinearMap.congr_fun h z

/-- The two-form of a skew-symmetric matrix is half the sum over all ordered pairs. -/
theorem twoForm_eq_half_sum (M : Matrix (Fin n) (Fin n) ℝ) (hM : ∀ i j, M j i = -M i j) :
    twoForm M = (2 : ℝ)⁻¹ • ∑ i, ∑ j,
      M i j • (ExteriorAlgebra.ι ℝ (Pi.single i 1) * ExteriorAlgebra.ι ℝ (Pi.single j 1)) := by
  set t : Fin n → Fin n → ExteriorAlgebra ℝ (Fin n → ℝ) := fun i j =>
    M i j • (ExteriorAlgebra.ι ℝ (Pi.single i 1) * ExteriorAlgebra.ι ℝ (Pi.single j 1)) with ht
  have hsymm : ∀ i j, t j i = t i j := by
    intro i j
    have hswap : ExteriorAlgebra.ι ℝ (Pi.single j 1 : Fin n → ℝ) *
          ExteriorAlgebra.ι ℝ (Pi.single i 1) =
        -(ExteriorAlgebra.ι ℝ (Pi.single i 1) * ExteriorAlgebra.ι ℝ (Pi.single j 1)) :=
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
    simp only [ht]
    rw [hM i j, hswap, neg_smul_neg]
  have hdiag : ∀ i, t i i = 0 := by
    intro i
    simp only [ht]
    rw [ExteriorAlgebra.ι_sq_zero, smul_zero]
  have hsplit : ∀ i j, t i j = (if i < j then t i j else 0) + if j < i then t j i else 0 := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · rw [ite_eq_left h, ite_eq_right h.not_gt, add_zero]
    · rw [hdiag, ite_eq_right (lt_irrefl i), add_zero]
    · rw [ite_eq_right h.not_gt, ite_eq_left h, zero_add, hsymm]
  have hup : twoForm M = ∑ i, ∑ j, if i < j then t i j else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter, Finset.filter_lt_eq_Ioi]
  have htot : ∑ i, ∑ j, t i j = (2 : ℝ) • twoForm M := by
    calc ∑ i, ∑ j, t i j
        = ∑ i, ∑ j, ((if i < j then t i j else 0) + if j < i then t j i else 0) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit i j
      _ = (2 : ℝ) • twoForm M := by
          simp only [Finset.sum_add_distrib]
          rw [two_smul, hup]
          congr 1
          exact Finset.sum_comm
  rw [htot, smul_smul, inv_mul_cancel₀ (two_ne_zero' ℝ), one_smul]

/-- Permuting the bodies permutes the basis vectors in `α`. -/
theorem amForm_comp_perm (φ : ℝ → ℝ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    amForm φ (x ∘ σ) = ExteriorAlgebra.map (LinearMap.funLeft ℝ ℝ σ) (amForm φ x) := by
  have hskew : ∀ y : Fin n → ℝ, ∀ i j : Fin n,
      (Matrix.of fun i j => φ ((y i - y j) ^ 2) * (y i - y j)) j i =
        -(Matrix.of fun i j => φ ((y i - y j) ^ 2) * (y i - y j)) i j := by
    intro y i j
    simp only [Matrix.of_apply]
    rw [show (y j - y i) ^ 2 = (y i - y j) ^ 2 by ring]
    ring
  have hsingle : ∀ i, LinearMap.funLeft ℝ ℝ σ (Pi.single (σ i) 1) = Pi.single i 1 := by
    intro i
    ext k
    simp [LinearMap.funLeft_apply, Pi.single_apply]
  rw [amForm_eq_twoForm, amForm_eq_twoForm, twoForm_eq_half_sum _ (hskew _),
    twoForm_eq_half_sum _ (hskew _), map_smul, map_sum]
  congr 1
  rw [← Equiv.sum_comp σ (fun i => ExteriorAlgebra.map (LinearMap.funLeft ℝ ℝ σ) _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, ← Equiv.sum_comp σ (fun j => ExteriorAlgebra.map (LinearMap.funLeft ℝ ℝ σ) _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_mul, ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι, hsingle,
    hsingle]
  rfl

/-- Permuting the bodies multiplies `K_n` by the sign of the permutation. -/
theorem amK_comp_perm (φ : ℝ → ℝ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    amK φ (x ∘ σ) = (Equiv.Perm.sign σ : ℝ) * amK φ x := by
  rw [amK, amK, amForm_comp_perm, ← map_pow, topCoeff_map_funLeft]

/-- Permuting the bodies multiplies `K_n^{xL}` by the sign of the permutation. -/
theorem amKxL_comp_perm (φ : ℝ → ℝ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    amKxL φ (x ∘ σ) = (Equiv.Perm.sign σ : ℝ) * amKxL φ x := by
  rw [amKxL, amKxL, ← topCoeff_map_funLeft]
  congr 1
  rw [map_mul, map_mul, map_pow, ← amForm_comp_perm,
    ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι]
  rfl

/-- Permuting the bodies multiplies `K_n^L` by the sign of the permutation. -/
theorem amKL_comp_perm (φ : ℝ → ℝ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    amKL φ (x ∘ σ) = (Equiv.Perm.sign σ : ℝ) * amKL φ x := by
  rw [amKL, amKL, ← topCoeff_map_funLeft]
  congr 1
  rw [map_mul, map_pow, ← amForm_comp_perm,
    ExteriorAlgebra.map_apply_ι]
  rfl

/-! ### Ordered configurations -/

/-- A strictly increasing configuration is `amConfig` of a sequence increasing on `[n]`. -/
theorem exists_amConfig_eq {x : Fin n → ℝ} (hx : StrictMono x) :
    ∃ y : ℕ → ℝ, StrictMonoOn y (Set.Icc 1 n) ∧ amConfig n y = x := by
  refine ⟨fun k => if h : k - 1 < n then x ⟨k - 1, h⟩ else 0, ?_, ?_⟩
  · intro a ha b hb hab
    simp only [Set.mem_Icc] at ha hb
    have ha' : a - 1 < n := by omega
    have hb' : b - 1 < n := by omega
    simp only [dite_eq_left ha', dite_eq_left hb']
    exact hx (Fin.mk_lt_mk.2 (by omega))
  · funext i
    simp [amConfig]

/-- `(-1)^m ((-1)^m a b) = a b`. -/
theorem neg_one_pow_mul_cancel (m : ℕ) (a b : ℝ) : (-1) ^ m * ((-1) ^ m * a * b) = a * b := by
  rw [← mul_assoc, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- For `x_1 < ⋯ < x_n` and even `n = 2m`, `K_n(x)` has the sign `(-1)^m`. (`K_0 = 1`.) -/
theorem amK_sign_of_strictMono (hn : Even n) {x : Fin n → ℝ} (hx : StrictMono x) :
    0 < (-1) ^ (n / 2) * amK newtonPhi x := by
  obtain ⟨y, hy, rfl⟩ := exists_amConfig_eq hx
  rw [amK_eq_pfaffian n hn y hy, neg_one_pow_mul_cancel]
  exact mul_pos (Nat.cast_pos.2 (Nat.factorial_pos _)) (albouy_moeckel_pos n hn y hy)

/-- For `x_1 < ⋯ < x_n` and odd `n = 2m + 1`, `K_n^L(x)` has the sign `(-1)^m`.
(`K_1^L = 1`.) -/
theorem amKL_sign_of_strictMono (hn : Odd n) {x : Fin n → ℝ} (hx : StrictMono x) :
    0 < (-1) ^ (n / 2) * amKL newtonPhi x := by
  obtain ⟨y, hy, rfl⟩ := exists_amConfig_eq hx
  rw [amKL_eq_pfaffian n hn y hy, neg_one_pow_mul_cancel]
  obtain ⟨hge, hpos⟩ := convex_single_border_bound (fun r => r ^ (-2 : ℝ))
    (fun t ht => Real.rpow_pos_of_pos ht _)
    (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by norm_num))
    (convexOn_rpow_neg two_pos) n hn y hy
  exact mul_pos (Nat.cast_pos.2 (Nat.factorial_pos _)) (lt_of_lt_of_le hpos hge)

/-- For `x_1 < ⋯ < x_n` and even `n = 2m ≥ 2`, `K_n^{xL}(x)` has the sign `(-1)^m`. -/
theorem amKxL_sign_of_strictMono (hn : Even n) (h2 : 2 ≤ n) {x : Fin n → ℝ} (hx : StrictMono x) :
    0 < (-1) ^ (n / 2) * amKxL newtonPhi x := by
  obtain ⟨y, hy, rfl⟩ := exists_amConfig_eq hx
  rw [amKxL_eq_pfaffian n hn h2 y hy, neg_one_pow_mul_cancel]
  obtain ⟨hge, hpos⟩ := convex_double_border_bound (fun r => r ^ (-2 : ℝ))
    (fun t ht => Real.rpow_pos_of_pos ht _)
    (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by norm_num))
    (convexOn_rpow_neg two_pos) n hn h2 y hy
  exact mul_pos (Nat.cast_pos.2 (Nat.factorial_pos _)) (lt_of_lt_of_le hpos hge)

/-- **Albouy–Moeckel, ordered configurations.** For `x_1 < ⋯ < x_n` and the Newtonian law:
`K_n(x) ≠ 0` for even `n`, `K_n^{xL}(x) ≠ 0` for even `n ≥ 2`, and `K_n^L(x) ≠ 0` for odd `n`. -/
theorem albouy_moeckel_of_strictMono {x : Fin n → ℝ} (hx : StrictMono x) :
    (Even n → amK newtonPhi x ≠ 0) ∧ (Even n → 2 ≤ n → amKxL newtonPhi x ≠ 0) ∧
      (Odd n → amKL newtonPhi x ≠ 0) :=
  ⟨fun hn => right_ne_zero_of_mul (amK_sign_of_strictMono hn hx).ne',
    fun hn h2 => right_ne_zero_of_mul (amKxL_sign_of_strictMono hn h2 hx).ne',
    fun hn => right_ne_zero_of_mul (amKL_sign_of_strictMono hn hx).ne'⟩

/-! ### The conjecture -/

/-- **Albouy–Moeckel, configurations without collisions.** For injective `x : Fin n → ℝ`, in any
order, and the Newtonian law: `K_n(x) ≠ 0` for even `n`, `K_n^{xL}(x) ≠ 0` for even `n ≥ 2`, and
`K_n^L(x) ≠ 0` for odd `n`. -/
theorem albouy_moeckel_of_injective {x : Fin n → ℝ} (hx : Function.Injective x) :
    (Even n → amK newtonPhi x ≠ 0) ∧ (Even n → 2 ≤ n → amKxL newtonPhi x ≠ 0) ∧
      (Odd n → amKL newtonPhi x ≠ 0) := by
  have hmono : StrictMono (x ∘ Tuple.sort x) :=
    (Tuple.monotone_sort x).strictMono_of_injective (hx.comp (Tuple.sort x).injective)
  obtain ⟨h, hxL, hL⟩ := albouy_moeckel_of_strictMono hmono
  refine ⟨fun hn h0 => h hn ?_, fun hn h2 h0 => hxL hn h2 ?_, fun hn h0 => hL hn ?_⟩
  · rw [amK_comp_perm, h0, mul_zero]
  · rw [amKxL_comp_perm, h0, mul_zero]
  · rw [amKL_comp_perm, h0, mul_zero]

/-- A nonsingular configuration has at least two bodies. -/
theorem AMNonsingular.two_le {x : Fin n → ℝ} (hx : AMNonsingular x) : 2 ≤ n := by
  by_contra h
  have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.2 (by omega)
  refine hx.2 ?_
  rcases isEmpty_or_nonempty (Fin n) with he | ⟨⟨i⟩⟩
  · exact ⟨0, Subsingleton.elim _ _⟩
  · exact ⟨x i, funext fun j => by simp [amL, Subsingleton.elim j i]⟩

/-- The nonsingular configurations are those of at least two bodies without collisions. -/
theorem amNonsingular_iff {x : Fin n → ℝ} :
    AMNonsingular x ↔ 2 ≤ n ∧ Function.Injective x := by
  constructor
  · intro hx
    refine ⟨hx.two_le, fun i j hij => ?_⟩
    rcases lt_trichotomy i j with h | h | h
    · exact absurd (hx.1 i j h) (by simp [hij])
    · exact h
    · exact absurd (hx.1 j i h) (by simp [hij])
  · rintro ⟨h2, hx⟩
    refine ⟨fun i j hij => sq_pos_of_ne_zero (sub_ne_zero.2 fun h => hij.ne (hx h)), ?_⟩
    rintro ⟨c, rfl⟩
    have h : (⟨0, by omega⟩ : Fin n) = ⟨1, by omega⟩ := hx (by simp [amL])
    simp at h

/-- **The Albouy–Moeckel conjecture.** For the Newtonian potential, `K_n(x)` and `K_n^{xL}(x)`
(`n` even) and `K_n^L(x)` (`n` odd) are nonzero for all nonsingular configurations `x`. -/
theorem albouy_moeckel_conjecture (n : ℕ) (x : Fin n → ℝ) (hx : AMNonsingular x) :
    (Even n → amK newtonPhi x ≠ 0 ∧ amKxL newtonPhi x ≠ 0) ∧
      (Odd n → amKL newtonPhi x ≠ 0) := by
  obtain ⟨h2, hinj⟩ := amNonsingular_iff.1 hx
  obtain ⟨h, hxL, hL⟩ := albouy_moeckel_of_injective hinj
  exact ⟨fun hn => ⟨h hn, hxL hn h2⟩, hL⟩
