module

public import PfaffianLean.Pfaffian

/-!
# Pfaffians and powers of two-forms

Let `R` be a commutative ring and `e_1, …, e_n` the standard basis of `Rⁿ = Fin n → R`. For a
matrix `A`, put `ω_A = ∑_{i<j} A i j e_i ∧ e_j` in the exterior algebra of `Rⁿ`. Then

* `ω_A^k = k! Pf(A) e_1 ∧ ⋯ ∧ e_n` for `n = 2k`;
* `ω_A^k ∧ v = k! Pf [[0, vᵀ], [-v, A]] e_1 ∧ ⋯ ∧ e_n` for `n = 2k + 1`;
* `ω_A^k ∧ u ∧ v = -k! Pf [[0, 0, uᵀ], [0, 0, vᵀ], [-u, -v, A]] e_1 ∧ ⋯ ∧ e_n` for `n = 2k + 2`.

The wedge product is the multiplication of `ExteriorAlgebra R (Fin n → R)`, and a vector enters
through `ExteriorAlgebra.ι`. The Pfaffian of a matrix on `Fin n` is `pfaffian Finset.univ A`.

The file also defines the coefficient functional `topCoeff`, which reads off the coefficient of
`e_1 ∧ ⋯ ∧ e_n`.

## Signs, checked by hand in small cases

Indices are `0, …, n - 1`, as in `Fin n`, and `e_{01} = e_0 ∧ e_1`, etc.

* `n = 2`, `k = 1`: `ω = A₀₁ e_{01}`, and `Pf A = A₀₁`.
* `n = 4`, `k = 2`: `ω² = 2 (A₀₁ A₂₃ - A₀₂ A₁₃ + A₀₃ A₁₂) e_{0123}`, since
  `e_{02} ∧ e_{13} = -e_{0123}` and `e_{03} ∧ e_{12} = e_{0123}`; the bracket is `Pf A`.
* One border, `n = 1`, `k = 0`: `v = v₀ e_0`, and `Pf [[0, v₀], [-v₀, 0]] = v₀`.
* One border, `n = 3`, `k = 1`: `ω ∧ v = (A₀₁ v₂ - A₀₂ v₁ + A₁₂ v₀) e_{012}`. With the border
  first, the `4 × 4` formula gives `Pf = v₀ A₁₂ - v₁ A₀₂ + v₂ A₀₁`, the same.
* Two borders, `n = 2`, `k = 0`: `u ∧ v = (u₀ v₁ - u₁ v₀) e_{01}`. The `4 × 4` formula with rows
  ordered `u, v, 0, 1` gives `Pf = 0 · A₀₁ - u₀ v₁ + u₁ v₀`, the **negative**.
* Two borders, `n = 4`, `k = 1`: the coefficient of `A₀₁` in `ω ∧ u ∧ v` is `u₂ v₃ - u₃ v₂`. In
  the Pfaffian, `{(u,2), (v,3)}` is a crossing and `{(u,3), (v,2)}` is not, so the coefficient of
  `A₀₁` is `-u₂ v₃ + u₃ v₂`, again the negative.

The general sign of the two-border case comes from `a ∧ u ∧ b ∧ v = -(a ∧ b) ∧ (u ∧ v)`, where
`a` and `b` are the basis vectors of the two border rows.
-/

@[expose] public section

open Finset

variable {R : Type*} [CommRing R] {n : ℕ}

/-! ### Definitions -/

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

/-! ### The coefficient functional -/

/-- In degree `n`, `topCoeff` is the determinant. -/
theorem topCoeff_ιMulti (v : Fin n → Fin n → R) :
    topCoeff R n (ExteriorAlgebra.ιMulti R n v) = Matrix.det (Matrix.of v) := by
  rw [topCoeff, ExteriorAlgebra.liftAlternating_apply_ιMulti, Pi.single_eq_same]
  rfl

/-- In degrees other than `n`, `topCoeff` is `0`. -/
theorem topCoeff_ιMulti_of_ne {i : ℕ} (hi : i ≠ n) (v : Fin i → Fin n → R) :
    topCoeff R n (ExteriorAlgebra.ιMulti R i v) = 0 := by
  rw [topCoeff, ExteriorAlgebra.liftAlternating_apply_ιMulti, Pi.single_eq_of_ne hi]
  rfl

variable (R n) in
/-- The coefficient of `e_1 ∧ ⋯ ∧ e_n` in itself is `1`. -/
theorem topCoeff_topForm : topCoeff R n (topForm R n) = 1 := by
  rw [topForm, topCoeff_ιMulti, ← Matrix.det_one (n := Fin n) (R := R)]
  congr 1
  ext i j
  simp [Matrix.one_apply, Pi.single_apply, eq_comm]

/-- **`topCoeff` is the coefficient.** Every element `z` of degree `n` of the exterior algebra of
`Rⁿ` is `topCoeff z` times `e_1 ∧ ⋯ ∧ e_n`. -/
theorem eq_topCoeff_smul_topForm {z : ExteriorAlgebra R (Fin n → R)}
    (hz : z ∈ ⋀[R]^n (Fin n → R)) : z = topCoeff R n z • topForm R n := by
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree] at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨v, rfl⟩ := hz
    -- Both sides are alternating in `v`, so it is enough to check permutations of the basis.
    have h : ExteriorAlgebra.ιMulti R n =
        (LinearMap.toSpanSingleton R _ (topForm R n)).compAlternatingMap
          (Matrix.detRowAlternating : (Fin n → R) [⋀^Fin n]→ₗ[R] R) := by
      refine Module.Basis.ext_alternating (Pi.basisFun R (Fin n)) fun i hi => ?_
      let σ : Equiv.Perm (Fin n) := Equiv.ofBijective i (Finite.injective_iff_bijective.1 hi)
      have hσ : (fun k => Pi.basisFun R (Fin n) (i k)) =
          (fun k => (Pi.single k 1 : Fin n → R)) ∘ σ := by
        ext k
        simp [σ]
      have hone : (Matrix.detRowAlternating : (Fin n → R) [⋀^Fin n]→ₗ[R] R)
          (fun k => Pi.single k 1) = 1 :=
        (topCoeff_ιMulti _).symm.trans (topCoeff_topForm R n)
      rw [hσ, AlternatingMap.map_perm, AlternatingMap.map_perm]
      simp [hone, topForm]
    rw [topCoeff_ιMulti]
    exact congrArg (fun g => g v) h
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, add_smul, ← ha, ← hb]
  | smul r a _ ha => rw [map_smul, smul_assoc, ← ha]

/-- `ω_A` has degree `2`. -/
theorem twoForm_mem (A : Matrix (Fin n) (Fin n) R) : twoForm A ∈ ⋀[R]^2 (Fin n → R) := by
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  rw [ExteriorAlgebra.exteriorPower, pow_two]
  exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _)

/-! ### Powers of a two-form are Pfaffians -/

/-- **Powers of a two-form.** For `n = 2k`,
`(∑_{i<j} A i j e_i ∧ e_j)^k = k! Pf(A) e_1 ∧ ⋯ ∧ e_n`. -/
theorem twoForm_pow {k : ℕ} (hn : n = 2 * k) (A : Matrix (Fin n) (Fin n) R) :
    twoForm A ^ k = ((k.factorial : R) * pfaffian univ A) • topForm R n := by
  sorry

/-- **Powers of a two-form, one border.** For `n = 2k + 1` and a vector `v`,
`(∑_{i<j} A i j e_i ∧ e_j)^k ∧ v = k! Pf [[0, vᵀ], [-v, A]] e_1 ∧ ⋯ ∧ e_n`. -/
theorem twoForm_pow_mul_ι {k : ℕ} (hn : n = 2 * k + 1) (A : Matrix (Fin n) (Fin n) R)
    (v : Fin n → R) :
    twoForm A ^ k * ExteriorAlgebra.ι R v =
      ((k.factorial : R) * pfaffian univ (borderMatrix v A)) • topForm R n := by
  sorry

/-- **Powers of a two-form, two borders.** For `n = 2k + 2` and vectors `u`, `v`,
`(∑_{i<j} A i j e_i ∧ e_j)^k ∧ u ∧ v =
-k! Pf [[0, 0, uᵀ], [0, 0, vᵀ], [-u, -v, A]] e_1 ∧ ⋯ ∧ e_n`. Note the sign. -/
theorem twoForm_pow_mul_ι_mul_ι {k : ℕ} (hn : n = 2 * k + 2) (A : Matrix (Fin n) (Fin n) R)
    (u v : Fin n → R) :
    twoForm A ^ k * ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v =
      (-((k.factorial : R) * pfaffian univ (doubleBorderMatrix u v A))) • topForm R n := by
  sorry
