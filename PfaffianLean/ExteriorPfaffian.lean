module

public import PfaffianLean.PfaffianFacts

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
/-! ### Lemmas for the bridge -/

/-- A wedge of more than `n` vectors of `Rⁿ` vanishes. -/
theorem ιMulti_eq_zero_of_lt {i : ℕ} (hi : n < i) (v : Fin i → Fin n → R) :
    ExteriorAlgebra.ιMulti R i v = 0 := by
  have h : (ExteriorAlgebra.ιMulti R i : (Fin n → R) [⋀^Fin i]→ₗ[R] _) = 0 := by
    refine Module.Basis.ext_alternating (Pi.basisFun R (Fin n)) fun f hf => ?_
    have := Fintype.card_le_of_injective f hf
    simp only [Fintype.card_fin] at this
    omega
  rw [h]
  rfl

/-- Elements of degree greater than `n` vanish. -/
theorem eq_zero_of_mem_exteriorPower_of_lt {i : ℕ} (hi : n < i)
    {z : ExteriorAlgebra R (Fin n → R)} (hz : z ∈ ⋀[R]^i (Fin n → R)) : z = 0 := by
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree] at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨v, rfl⟩ := hz
    exact ιMulti_eq_zero_of_lt hi v
  | zero => rfl
  | add a b _ _ ha hb => rw [ha, hb, add_zero]
  | smul r a _ ha => rw [ha, smul_zero]

/-- Moving a vector across a wedge of `m` vectors costs the sign `(-1)^m`. -/
theorem ιMulti_mul_ι {M : Type*} [AddCommGroup M] [Module R M] (m : ℕ) (w : Fin m → M) (v : M) :
    ExteriorAlgebra.ιMulti R m w * ExteriorAlgebra.ι R v =
      (-1 : R) ^ m • (ExteriorAlgebra.ι R v * ExteriorAlgebra.ιMulti R m w) := by
  induction m with
  | zero => simp [ExteriorAlgebra.ιMulti_zero_apply]
  | succ m ih =>
    have hswap : ExteriorAlgebra.ι R (w 0) * ExteriorAlgebra.ι R v =
        -(ExteriorAlgebra.ι R v * ExteriorAlgebra.ι R (w 0)) :=
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
    rw [ExteriorAlgebra.ιMulti_succ_apply, mul_assoc, ih, mul_smul_comm, ← mul_assoc, hswap,
      pow_succ, mul_neg_one, neg_smul, neg_mul, smul_neg, mul_assoc]

/-- The inclusion `Rⁿ → Rⁿ⁺¹` that skips the coordinate `l`. -/
noncomputable def embed (R : Type*) [CommRing R] {n : ℕ} (l : Fin (n + 1)) :
    (Fin n → R) →ₗ[R] (Fin (n + 1) → R) :=
  (Pi.basisFun R (Fin n)).constr R fun i => Pi.single (l.succAbove i) 1

theorem embed_single (l : Fin (n + 1)) (i : Fin n) :
    embed R l (Pi.single i 1) = Pi.single (l.succAbove i) 1 := by
  rw [← Pi.basisFun_apply, embed, Module.Basis.constr_basis]

/-- `v ∈ Rⁿ⁺¹` is its part off `l` plus `v_l e_l`. -/
theorem eq_embed_add (l : Fin (n + 1)) (v : Fin (n + 1) → R) :
    v = embed R l (fun i => v (l.succAbove i)) + v l • Pi.single l 1 := by
  have h : embed R l (fun i => v (l.succAbove i)) =
      ∑ i, v (l.succAbove i) • Pi.single (l.succAbove i) 1 := by
    rw [embed, Module.Basis.constr_apply_fintype]
    simp
  conv_lhs => rw [pi_eq_sum_univ' v]
  rw [h, Fin.sum_univ_succAbove _ l]
  exact add_comm _ _

/-- The top form of the coordinates other than `l`, wedged with `e_l`. -/
theorem map_topForm_mul_ι (l : Fin (n + 1)) :
    ExteriorAlgebra.map (embed R l) (topForm R n) * ExteriorAlgebra.ι R (Pi.single l 1) =
      (-1 : R) ^ (n + l.val) • topForm R (n + 1) := by
  set e : Fin (n + 1) → Fin (n + 1) → R := fun i => Pi.single i 1 with he
  have hmap : ExteriorAlgebra.map (embed R l) (topForm R n) =
      ExteriorAlgebra.ιMulti R n (fun i => e (l.succAbove i)) := by
    rw [topForm, ExteriorAlgebra.map_apply_ιMulti]
    exact congrArg _ (funext fun i => embed_single l i)
  have htop : topForm R (n + 1) = (-1 : R) ^ l.val •
      (ExteriorAlgebra.ι R (e l) * ExteriorAlgebra.ιMulti R n (fun i => e (l.succAbove i))) := by
    have h := (ExteriorAlgebra.ιMulti R (n + 1) (M := Fin (n + 1) → R)).map_insertNth l (e l)
      (fun i => e (l.succAbove i))
    have h' : l.insertNth (α := fun _ => Fin (n + 1) → R) (e l) (fun i => e (l.succAbove i)) = e :=
      Fin.insertNth_self_removeNth l e
    rw [h'] at h
    rw [topForm, h, ExteriorAlgebra.ιMulti_succ_apply]
    simp [Matrix.vecTail, Function.comp_def, ← Int.cast_smul_eq_zsmul R]
  rw [hmap, ιMulti_mul_ι, htop, smul_smul, ← pow_add]
  congr 1
  rw [show n + l.val + l.val = n + 2 * l.val by omega, pow_add, pow_mul, neg_one_sq, one_pow,
    mul_one]

/-- `ω_A` commutes with vectors. -/
theorem commute_twoForm_ι (A : Matrix (Fin n) (Fin n) R) (v : Fin n → R) :
    Commute (twoForm A) (ExteriorAlgebra.ι R v) := by
  refine Commute.sum_left _ _ _ fun i _ => Commute.sum_left _ _ _ fun j _ => Commute.smul_left ?_ _
  have h := ιMulti_mul_ι (R := R) 2 ![Pi.single i 1, Pi.single j 1] v
  simpa [Commute, SemiconjBy, ExteriorAlgebra.ιMulti_succ_apply, Matrix.vecTail] using h

/-- Split off the terms of `ω_A` that contain `e_l`. -/
theorem twoForm_split (l : Fin (n + 1)) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    twoForm A = ExteriorAlgebra.map (embed R l) (twoForm (A.submatrix l.succAbove l.succAbove)) +
      ExteriorAlgebra.ι R (embed R l fun i =>
          if l.succAbove i < l then A (l.succAbove i) l else -A l (l.succAbove i)) *
        ExteriorAlgebra.ι R (Pi.single l 1) := by
  set E : Fin (n + 1) → ExteriorAlgebra R (Fin (n + 1) → R) :=
    fun i => ExteriorAlgebra.ι R (Pi.single i 1) with hE
  have hsum : ∀ (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R),
      twoForm M = ∑ i, ∑ j, if i < j then M i j • (E i * E j) else 0 := by
    intro M
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter, Finset.filter_lt_eq_Ioi]
  have hsub : ExteriorAlgebra.map (embed R l) (twoForm (A.submatrix l.succAbove l.succAbove)) =
      ∑ i, ∑ j, if l.succAbove i < l.succAbove j then
        A (l.succAbove i) (l.succAbove j) • (E (l.succAbove i) * E (l.succAbove j)) else 0 := by
    rw [twoForm, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum, ← Finset.filter_lt_eq_Ioi, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Fin.succAbove_lt_succAbove_iff]
    split_ifs
    · simp [hE, embed_single, ExteriorAlgebra.map_apply_ι]
    · rfl
  have hw : ExteriorAlgebra.ι R (embed R l fun i =>
        if l.succAbove i < l then A (l.succAbove i) l else -A l (l.succAbove i)) * E l =
      ∑ i, ((if l < l.succAbove i then A l (l.succAbove i) • (E l * E (l.succAbove i)) else 0) +
        (if l.succAbove i < l then A (l.succAbove i) l • (E (l.succAbove i) * E l) else 0)) := by
    rw [embed, Module.Basis.constr_apply_fintype, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_mul_assoc, Pi.basisFun_equivFun, LinearEquiv.refl_apply]
    rcases lt_or_gt_of_ne (Fin.succAbove_ne l i) with h | h
    · rw [ite_eq_left h, ite_eq_right h.not_gt, ite_eq_left h, zero_add]
    · have hswap : E (l.succAbove i) * E l = -(E l * E (l.succAbove i)) :=
        eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
      rw [ite_eq_right h.not_gt, ite_eq_left h, ite_eq_right h.not_gt, add_zero]
      change (-A l (l.succAbove i)) • (E (l.succAbove i) * E l) = _
      rw [hswap, neg_smul_neg]
  rw [hw, hsub, hsum, Fin.sum_univ_succAbove _ l, Fin.sum_univ_succAbove _ l,
    ite_eq_right (lt_irrefl l),
    zero_add, Finset.sum_add_distrib]
  have : ∀ i, (∑ j, if l.succAbove i < j then A (l.succAbove i) j • (E (l.succAbove i) * E j)
        else 0) =
      (if l.succAbove i < l then A (l.succAbove i) l • (E (l.succAbove i) * E l) else 0) +
        ∑ j, if l.succAbove i < l.succAbove j then
          A (l.succAbove i) (l.succAbove j) • (E (l.succAbove i) * E (l.succAbove j)) else 0 :=
    fun i => Fin.sum_univ_succAbove _ l
  simp only [this, Finset.sum_add_distrib]
  abel

/-- First-row expansion of a Pfaffian on `Fin (m + 1)`. -/
theorem pfaffian_fin_succ {m : ℕ} (M : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) R) :
    pfaffian univ M = ∑ j : Fin (m + 1), (-1) ^ j.val * M 0 j.succ *
      pfaffian (univ.image j.succAbove) (M.submatrix Fin.succ Fin.succ) := by
  have huniv : (univ : Finset (Fin (m + 1 + 1))) = insert 0 (univ.image Fin.succ) := by
    ext x
    cases x using Fin.cases <;> simp
  conv_lhs => rw [huniv]
  rw [pfaffian_insert_of_forall_lt (fun x hx => by
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
      exact Fin.succ_pos y),
    Finset.sum_image (Fin.succ_injective _).injOn]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcard : #{x ∈ univ.image (Fin.succ (n := m + 1)) | x < j.succ} = j.val := by
    rw [Finset.filter_image, Finset.card_image_of_injective _ (Fin.succ_injective _)]
    simp only [Fin.succ_lt_succ_iff, Finset.filter_gt_eq_Iio, Fin.card_Iio]
  have herase : (univ.image (Fin.succ (n := m + 1))).erase j.succ =
      (univ.image j.succAbove).image Fin.succ := by
    rw [← Finset.image_erase (Fin.succ_injective _)]
    rw [Fin.image_succAbove_univ, Finset.compl_singleton]
  rw [hcard, herase, pfaffian_image_strictMono Fin.strictMono_succ]

/-- First-row expansion of a bordered Pfaffian. -/
theorem pfaffian_borderMatrix (v : Fin (n + 1) → R) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    pfaffian univ (borderMatrix v A) = ∑ j : Fin (n + 1), (-1) ^ j.val * v j *
      pfaffian univ (A.submatrix j.succAbove j.succAbove) := by
  rw [pfaffian_fin_succ]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : (borderMatrix v A).submatrix Fin.succ Fin.succ = A := by
    ext a b
    simp [borderMatrix]
  rw [h, pfaffian_image_strictMono (Fin.strictMono_succAbove j)]
  simp [borderMatrix]

/-- One border on `2k + 1` points, from no border on `2k` points. -/
theorem twoForm_pow_mul_ι_of_pow {k : ℕ}
    (ih : ∀ B : Matrix (Fin (2 * k)) (Fin (2 * k)) R,
      twoForm B ^ k = ((k.factorial : R) * pfaffian univ B) • topForm R (2 * k))
    (A : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) R) (v : Fin (2 * k + 1) → R) :
    twoForm A ^ k * ExteriorAlgebra.ι R v =
      ((k.factorial : R) * pfaffian univ (borderMatrix v A)) • topForm R (2 * k + 1) := by
  -- The case of a basis vector.
  have hbasis : ∀ l : Fin (2 * k + 1),
      twoForm A ^ k * ExteriorAlgebra.ι R (Pi.single l 1) =
        ((-1) ^ l.val * ((k.factorial : R) *
          pfaffian univ (A.submatrix l.succAbove l.succAbove))) • topForm R (2 * k + 1) := by
    intro l
    set e := ExteriorAlgebra.ι R (Pi.single l 1 : Fin (2 * k + 1) → R) with he
    set ω' := ExteriorAlgebra.map (embed R l) (twoForm (A.submatrix l.succAbove l.succAbove))
      with hω'
    have hone : twoForm A * e = ω' * e := by
      conv_lhs => rw [twoForm_split l A]
      rw [add_mul, ← hω', ← he, mul_assoc, he, ExteriorAlgebra.ι_sq_zero, mul_zero, add_zero]
    have hcomm : Commute ω' e := by
      have h := (commute_twoForm_ι (A.submatrix l.succAbove l.succAbove)
        (fun _ => 0)).map (ExteriorAlgebra.map (embed R l))
      clear h
      have hA := commute_twoForm_ι A (Pi.single l 1)
      rw [← he] at hA
      have hr : Commute (ExteriorAlgebra.ι R (embed R l fun i =>
          if l.succAbove i < l then A (l.succAbove i) l else -A l (l.succAbove i)) * e) e := by
        have h0 : ∀ a : Fin (2 * k + 1) → R,
            (ExteriorAlgebra.ι R a * e) * e = 0 ∧ e * (ExteriorAlgebra.ι R a * e) = 0 := by
          intro a
          have hsq : e * e = 0 := ExteriorAlgebra.ι_sq_zero _
          have hsw : e * ExteriorAlgebra.ι R a = -(ExteriorAlgebra.ι R a * e) :=
            eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
          refine ⟨by rw [mul_assoc, hsq, mul_zero], ?_⟩
          rw [← mul_assoc, hsw, neg_mul, mul_assoc, hsq, mul_zero, neg_zero]
        exact (h0 _).1.trans (h0 _).2.symm
      have hsplit := twoForm_split l A
      rw [← hω', ← he] at hsplit
      have := hA.sub_left hr
      rwa [hsplit, add_sub_cancel_right] at this
    have hpow : ∀ j : ℕ, twoForm A ^ j * e = ω' ^ j * e := by
      intro j
      induction j with
      | zero => simp
      | succ j ihj =>
        rw [pow_succ, mul_assoc, hone, hcomm.eq, ← mul_assoc, ihj, mul_assoc, ← hcomm.eq,
          ← mul_assoc, ← pow_succ]
    rw [hpow, hω', ← map_pow, ih, map_smul, smul_mul_assoc, he, map_topForm_mul_ι, smul_smul,
      pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
    congr 1
    ring
  have hv : ExteriorAlgebra.ι R v = ∑ l, v l • ExteriorAlgebra.ι R (Pi.single l 1) := by
    conv_lhs => rw [pi_eq_sum_univ' v]
    rw [map_sum]
    simp only [map_smul]
  rw [hv, Finset.mul_sum, pfaffian_borderMatrix, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_smul_comm, hbasis, smul_smul]
  congr 1
  ring

/-- No border on `2k + 2` points, from one border on `2k + 1` points. -/
theorem twoForm_pow_succ_of_pow_mul_ι {k : ℕ}
    (ih : ∀ (B : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) R) (v : Fin (2 * k + 1) → R),
      twoForm B ^ k * ExteriorAlgebra.ι R v =
        ((k.factorial : R) * pfaffian univ (borderMatrix v B)) • topForm R (2 * k + 1))
    (A : Matrix (Fin (2 * k + 1 + 1)) (Fin (2 * k + 1 + 1)) R) :
    twoForm A ^ (k + 1) =
      (((k + 1).factorial : R) * pfaffian univ A) • topForm R (2 * k + 1 + 1) := by
  set B := A.submatrix (Fin.succAbove 0) (Fin.succAbove 0) with hB
  set v : Fin (2 * k + 1) → R := fun i => A 0 (Fin.succ i) with hv
  set e := ExteriorAlgebra.ι R (Pi.single 0 1 : Fin (2 * k + 1 + 1) → R) with he
  set ω' := ExteriorAlgebra.map (embed R 0) (twoForm B) with hω'
  set w := ExteriorAlgebra.ι R (embed R 0 v) with hw
  have hsplit : twoForm A = ω' + -(w * e) := by
    have h := twoForm_split 0 A
    have hf : (fun i => if Fin.succAbove 0 i < (0 : Fin (2 * k + 1 + 1))
        then A (Fin.succAbove 0 i) 0 else -A 0 (Fin.succAbove 0 i)) = -v := by
      funext i
      simp [hv]
    rw [hf, map_neg, map_neg, neg_mul] at h
    exact h
  -- `ω'` lives in `2k + 1` dimensions, so its `(k+1)`-st power vanishes.
  have hzero : ω' ^ (k + 1) = 0 := by
    have h0 : twoForm B ^ (k + 1) = 0 := by
      refine eq_zero_of_mem_exteriorPower_of_lt (i := 2 * (k + 1)) (by omega) ?_
      rw [ExteriorAlgebra.exteriorPower, pow_mul]
      exact Submodule.pow_mem_pow _ (twoForm_mem _) _
    rw [hω', ← map_pow, h0, map_zero]
  have hcw : Commute ω' w := by
    have h := (commute_twoForm_ι B v).map (ExteriorAlgebra.map (embed R 0))
    rwa [ExteriorAlgebra.map_apply_ι] at h
  have hce : Commute ω' e := by
    have h := commute_twoForm_ι A (Pi.single 0 1)
    rw [← he, hsplit] at h
    have hr : Commute (-(w * e)) e := by
      have hsq : e * e = 0 := ExteriorAlgebra.ι_sq_zero _
      have hsw : e * w = -(w * e) :=
        eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
      refine Commute.neg_left ?_
      change w * e * e = e * (w * e)
      rw [mul_assoc, hsq, mul_zero, ← mul_assoc, hsw, neg_mul, mul_assoc, hsq, mul_zero, neg_zero]
    have := h.sub_left hr
    rwa [add_sub_cancel_right] at this
  set r := w * e with hr
  have hrr : r * r = 0 := by
    have hsw : e * w = -(w * e) :=
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
    rw [hr, mul_assoc, ← mul_assoc e, hsw, neg_mul, mul_assoc, show e * e = 0 from
      ExteriorAlgebra.ι_sq_zero _, mul_zero, neg_zero, mul_zero]
  have hcr : Commute ω' r := hcw.mul_right hce
  have hpow : ∀ j : ℕ, (ω' + -r) ^ (j + 1) = ω' ^ (j + 1) - (j + 1) • (ω' ^ j * r) := by
    intro j
    induction j with
    | zero => simp [sub_eq_add_neg]
    | succ j ihj =>
      have h1 : ω' ^ j * r * ω' = ω' ^ (j + 1) * r := by
        rw [mul_assoc, ← hcr.eq, ← mul_assoc, ← pow_succ]
      have h2 : ω' ^ j * r * r = 0 := by rw [mul_assoc, hrr, mul_zero]
      rw [pow_succ, ihj, sub_mul, mul_add, smul_mul_assoc, mul_add, mul_neg, mul_neg, h1, h2,
        neg_zero, add_zero, ← pow_succ, succ_nsmul _ (j + 1)]
      abel
  have hwr : ω' ^ k * r = -(((k.factorial : R) * pfaffian univ A) •
      topForm R (2 * k + 1 + 1)) := by
    have h1 : ω' ^ k * w = ((k.factorial : R) * pfaffian univ (borderMatrix v B)) •
        ExteriorAlgebra.map (embed R 0) (topForm R (2 * k + 1)) := by
      rw [← map_smul, ← ih, map_mul, map_pow, ExteriorAlgebra.map_apply_ι]
    have h2 : pfaffian univ (borderMatrix v B) = pfaffian univ A := by
      refine pfaffian_congr fun a _ b _ hab => ?_
      cases b using Fin.cases with
      | zero => exact absurd hab (Fin.not_lt_zero _)
      | succ b =>
        cases a using Fin.cases with
        | zero => simp [borderMatrix, hv]
        | succ a => simp [borderMatrix, hB]
    have h3 : (-1 : R) ^ (2 * k + 1 + ((0 : Fin (2 * k + 1 + 1)) : ℕ)) = -1 := by
      rw [Fin.val_zero, add_zero, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    rw [hr, ← mul_assoc, h1, smul_mul_assoc, he, map_topForm_mul_ι, h2, h3, neg_one_smul,
      smul_neg]
  rw [hsplit, hpow, hzero, zero_sub, hwr, smul_neg, neg_neg, ← Nat.cast_smul_eq_nsmul R,
    smul_smul, Nat.factorial_succ]
  push_cast
  rw [mul_assoc]

/-- Powers of a two-form on `2k` points. -/
theorem twoForm_pow_two_mul (k : ℕ) (A : Matrix (Fin (2 * k)) (Fin (2 * k)) R) :
    twoForm A ^ k = ((k.factorial : R) * pfaffian univ A) • topForm R (2 * k) := by
  induction k with
  | zero =>
    have h : (univ : Finset (Fin (2 * 0))) = ∅ := rfl
    rw [h, pfaffian_empty]
    simp [topForm, ExteriorAlgebra.ιMulti_zero_apply]
  | succ k ih =>
    exact twoForm_pow_succ_of_pow_mul_ι (fun B v => twoForm_pow_mul_ι_of_pow ih B v) A

/-! ### Powers of a two-form are Pfaffians -/

/-- **Powers of a two-form.** For `n = 2k`,
`(∑_{i<j} A i j e_i ∧ e_j)^k = k! Pf(A) e_1 ∧ ⋯ ∧ e_n`. -/
theorem twoForm_pow {k : ℕ} (hn : n = 2 * k) (A : Matrix (Fin n) (Fin n) R) :
    twoForm A ^ k = ((k.factorial : R) * pfaffian univ A) • topForm R n := by
  subst hn
  exact twoForm_pow_two_mul k A

/-- **Powers of a two-form, one border.** For `n = 2k + 1` and a vector `v`,
`(∑_{i<j} A i j e_i ∧ e_j)^k ∧ v = k! Pf [[0, vᵀ], [-v, A]] e_1 ∧ ⋯ ∧ e_n`. -/
theorem twoForm_pow_mul_ι {k : ℕ} (hn : n = 2 * k + 1) (A : Matrix (Fin n) (Fin n) R)
    (v : Fin n → R) :
    twoForm A ^ k * ExteriorAlgebra.ι R v =
      ((k.factorial : R) * pfaffian univ (borderMatrix v A)) • topForm R n := by
  subst hn
  exact twoForm_pow_mul_ι_of_pow (twoForm_pow_two_mul k) A v

/-- **Powers of a two-form, two borders.** For `n = 2k + 2` and vectors `u`, `v`,
`(∑_{i<j} A i j e_i ∧ e_j)^k ∧ u ∧ v =
-k! Pf [[0, 0, uᵀ], [0, 0, vᵀ], [-u, -v, A]] e_1 ∧ ⋯ ∧ e_n`. Note the sign. -/
theorem twoForm_pow_mul_ι_mul_ι {k : ℕ} (hn : n = 2 * k + 2) (A : Matrix (Fin n) (Fin n) R)
    (u v : Fin n → R) :
    twoForm A ^ k * ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v =
      (-((k.factorial : R) * pfaffian univ (doubleBorderMatrix u v A))) • topForm R n := by
  obtain rfl : n = 2 * k + 1 + 1 := hn
  have hbasis : ∀ l : Fin (2 * k + 1 + 1),
      twoForm A ^ k * ExteriorAlgebra.ι R (Pi.single l 1) * ExteriorAlgebra.ι R v =
        ((-1) ^ l.val * ((k.factorial : R) * pfaffian univ
          (borderMatrix (fun i => v (l.succAbove i)) (A.submatrix l.succAbove l.succAbove)))) •
          topForm R (2 * k + 1 + 1) := by
    intro l
    set e := ExteriorAlgebra.ι R (Pi.single l 1 : Fin (2 * k + 1 + 1) → R) with he
    set B := A.submatrix l.succAbove l.succAbove with hB
    set vl : Fin (2 * k + 1) → R := fun i => v (l.succAbove i) with hvl
    set ω' := ExteriorAlgebra.map (embed R l) (twoForm B) with hω'
    set w := ExteriorAlgebra.ι R (embed R l vl) with hw
    have hsq : e * e = 0 := ExteriorAlgebra.ι_sq_zero _
    have hsw : ∀ a : Fin (2 * k + 1 + 1) → R,
        e * ExteriorAlgebra.ι R a = -(ExteriorAlgebra.ι R a * e) := fun a =>
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
    have hv' : ExteriorAlgebra.ι R v = w + v l • e := by
      conv_lhs => rw [eq_embed_add l v]
      rw [map_add, map_smul]
    have hev : e * ExteriorAlgebra.ι R v = -(w * e) := by
      rw [hv', mul_add, mul_smul_comm, hsq, smul_zero, add_zero, hw, hsw]
    have hone : twoForm A * e = ω' * e := by
      conv_lhs => rw [twoForm_split l A]
      rw [add_mul, ← hB, ← hω', ← he, mul_assoc, hsq, mul_zero, add_zero]
    have hcomm : Commute ω' e := by
      have hA := commute_twoForm_ι A (Pi.single l 1)
      rw [← he] at hA
      have hsplit := twoForm_split l A
      rw [← hB, ← hω', ← he] at hsplit
      have hr : Commute (ExteriorAlgebra.ι R (embed R l fun i =>
          if l.succAbove i < l then A (l.succAbove i) l else -A l (l.succAbove i)) * e) e := by
        change _ * e * e = e * (_ * e)
        rw [mul_assoc, hsq, mul_zero, ← mul_assoc, hsw, neg_mul, mul_assoc, hsq, mul_zero,
          neg_zero]
      have := hA.sub_left hr
      rwa [hsplit, add_sub_cancel_right] at this
    have hpow : ∀ j : ℕ, twoForm A ^ j * e = ω' ^ j * e := by
      intro j
      induction j with
      | zero => simp
      | succ j ihj =>
        rw [pow_succ, mul_assoc, hone, hcomm.eq, ← mul_assoc, ihj, mul_assoc, ← hcomm.eq,
          ← mul_assoc, ← pow_succ]
    have h1 : ω' ^ k * w = ((k.factorial : R) * pfaffian univ (borderMatrix vl B)) •
        ExteriorAlgebra.map (embed R l) (topForm R (2 * k + 1)) := by
      rw [← map_smul, ← twoForm_pow_mul_ι_of_pow (twoForm_pow_two_mul k), map_mul, map_pow,
        ExteriorAlgebra.map_apply_ι]
    have h3 : (-1 : R) ^ (2 * k + 1 + (l : ℕ)) = -(-1) ^ (l : ℕ) := by
      rw [pow_add, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul]
    rw [hpow, mul_assoc, hev, mul_neg, ← mul_assoc, h1, smul_mul_assoc, he, map_topForm_mul_ι,
      h3, smul_smul, ← neg_smul]
    congr 1
    ring
  have hu : ExteriorAlgebra.ι R u = ∑ l, u l • ExteriorAlgebra.ι R (Pi.single l 1) := by
    conv_lhs => rw [pi_eq_sum_univ' u]
    rw [map_sum]
    simp only [map_smul]
  have hsub : ∀ l : Fin (2 * k + 1 + 1),
      (borderMatrix v A).submatrix l.succ.succAbove l.succ.succAbove =
        borderMatrix (fun i => v (l.succAbove i)) (A.submatrix l.succAbove l.succAbove) := by
    intro l
    ext a b
    cases a using Fin.cases <;> cases b using Fin.cases <;> simp [borderMatrix]
  have hPf : pfaffian univ (doubleBorderMatrix u v A) =
      -∑ l : Fin (2 * k + 1 + 1), u l * ((-1) ^ l.val * pfaffian univ
        (borderMatrix (fun i => v (l.succAbove i)) (A.submatrix l.succAbove l.succAbove))) := by
    rw [doubleBorderMatrix, pfaffian_borderMatrix, Fin.sum_univ_succ, Fin.cons_zero, mul_zero,
      zero_mul, zero_add, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hsub, Fin.cons_succ, Fin.val_succ, pow_succ]
    ring
  rw [hu, Finset.mul_sum, Finset.sum_mul, hPf, mul_neg, neg_neg, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, hbasis, smul_smul]
  congr 1
  ring

end
