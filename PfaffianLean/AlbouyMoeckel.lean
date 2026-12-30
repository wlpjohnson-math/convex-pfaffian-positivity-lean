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

/-- **Normalization of `K_{2m}`.** For `x_1 < ⋯ < x_n`, `n = 2m` and `f(r) = r⁻²`:
`K_n(x) = (-1)^m m! Pf(A_f(x))`. -/
theorem amK_eq_pfaffian (n : ℕ) (hn : Even n) (x : ℕ → ℝ) (hx : StrictMonoOn x (Set.Icc 1 n)) :
    amK newtonPhi (amConfig n x) =
      (-1) ^ (n / 2) * (n / 2).factorial *
        pfaffian (Icc 1 n) (kernel (fun r => r ^ (-2 : ℝ)) x) := by
  sorry

/-- **Normalization of `K^L_{2m+1}`.** For `x_1 < ⋯ < x_n`, `n = 2m + 1` and `f(r) = r⁻²`:
`K_n^L(x) = (-1)^m m! Pf [[0, Lᵀ], [-L, A_f(x)]]`. -/
theorem amKL_eq_pfaffian (n : ℕ) (hn : Odd n) (x : ℕ → ℝ) (hx : StrictMonoOn x (Set.Icc 1 n)) :
    amKL newtonPhi (amConfig n x) =
      (-1) ^ (n / 2) * (n / 2).factorial *
        pfaffian (Icc 0 n) (singleBorder (fun _ => 1) (kernel (fun r => r ^ (-2 : ℝ)) x)) := by
  sorry

/-- **Normalization of `K^{xL}_{2m}`.** For `x_1 < ⋯ < x_n`, `n = 2m ≥ 2` and `f(r) = r⁻²`:
`K_n^{xL}(x) = (-1)^m (m-1)! Pf [[0, 0, xᵀ], [0, 0, Lᵀ], [-x, -L, A_f(x)]]`. -/
theorem amKxL_eq_pfaffian (n : ℕ) (hn : Even n) (h2 : 2 ≤ n) (x : ℕ → ℝ)
    (hx : StrictMonoOn x (Set.Icc 1 n)) :
    amKxL newtonPhi (amConfig n x) =
      (-1) ^ (n / 2) * (n / 2 - 1).factorial *
        pfaffian (Icc 0 (n + 1))
          (doubleBorder x (fun _ => 1) (kernel (fun r => r ^ (-2 : ℝ)) x)) := by
  sorry

/-! ### Permuting the bodies -/

/-- Permuting the bodies multiplies `K_n` by the sign of the permutation. -/
theorem amK_comp_perm (φ : ℝ → ℝ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    amK φ (x ∘ σ) = (Equiv.Perm.sign σ : ℝ) * amK φ x := by
  sorry

/-- Permuting the bodies multiplies `K_n^{xL}` by the sign of the permutation. -/
theorem amKxL_comp_perm (φ : ℝ → ℝ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    amKxL φ (x ∘ σ) = (Equiv.Perm.sign σ : ℝ) * amKxL φ x := by
  sorry

/-- Permuting the bodies multiplies `K_n^L` by the sign of the permutation. -/
theorem amKL_comp_perm (φ : ℝ → ℝ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    amKL φ (x ∘ σ) = (Equiv.Perm.sign σ : ℝ) * amKL φ x := by
  sorry

/-! ### Ordered configurations -/

/-- For `x_1 < ⋯ < x_n` and even `n = 2m`, `K_n(x)` has the sign `(-1)^m`. (`K_0 = 1`.) -/
theorem amK_sign_of_strictMono (hn : Even n) {x : Fin n → ℝ} (hx : StrictMono x) :
    0 < (-1) ^ (n / 2) * amK newtonPhi x := by
  sorry

/-- For `x_1 < ⋯ < x_n` and odd `n = 2m + 1`, `K_n^L(x)` has the sign `(-1)^m`.
(`K_1^L = 1`.) -/
theorem amKL_sign_of_strictMono (hn : Odd n) {x : Fin n → ℝ} (hx : StrictMono x) :
    0 < (-1) ^ (n / 2) * amKL newtonPhi x := by
  sorry

/-- For `x_1 < ⋯ < x_n` and even `n = 2m ≥ 2`, `K_n^{xL}(x)` has the sign `(-1)^m`. -/
theorem amKxL_sign_of_strictMono (hn : Even n) (h2 : 2 ≤ n) {x : Fin n → ℝ} (hx : StrictMono x) :
    0 < (-1) ^ (n / 2) * amKxL newtonPhi x := by
  sorry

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
  sorry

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
