module

public import PfaffianLean

@[expose] public section

/-!
# Proved solution

Each declaration below has the same statement as its counterpart in `Challenge.lean` and is
proved from the development in `PfaffianLean/`. The definitions appearing in the statements are
those of the library; Comparator checks that they agree with the ones in `Challenge.lean`.
-/

open Finset MvPolynomial

namespace ConvexPfaffian

theorem diameter_bound (f : ℝ → ℝ) (hpos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < f t)
    (hanti : AntitoneOn f (Set.Ioi 0)) (hconv : ConvexOn ℝ (Set.Ioi 0) f) (n : ℕ) (hn : Even n)
    (x : ℕ → ℝ) (hx : StrictMonoOn x (Set.Icc 1 n)) :
    pfaffian (Icc 1 n) (kernel f x) ≥ f (x n - x 1) ^ (n / 2) ∧ f (x n - x 1) ^ (n / 2) > 0 :=
  convex_lower_bound f hpos hanti hconv n hn x hx

theorem diameter_bound_skew (f : ℝ → ℝ) (hpos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < f t)
    (hanti : AntitoneOn f (Set.Ioi 0)) (hconv : ConvexOn ℝ (Set.Ioi 0) f) (n : ℕ) (hn : Even n)
    (x : ℕ → ℝ) (hx : StrictMonoOn x (Set.Icc 1 n)) :
    pfaffian (Icc 1 n) (skewExtension (kernel f x)) ≥ f (x n - x 1) ^ (n / 2) ∧
      f (x n - x 1) ^ (n / 2) > 0 :=
  convex_lower_bound_skew f hpos hanti hconv n hn x hx

theorem rainbow_bound (f : ℝ → ℝ) (hpos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < f t)
    (hanti : AntitoneOn f (Set.Ioi 0)) (hconv : ConvexOn ℝ (Set.Ioi 0) f) (n : ℕ) (hn : Even n)
    (x : ℕ → ℝ) (hx : StrictMonoOn x (Set.Icc 1 n)) :
    pfaffian (Icc 1 n) (kernel f x) ≥ ∏ k ∈ Icc 1 (n / 2), f (x (n + 1 - k) - x k) ∧
      ∏ k ∈ Icc 1 (n / 2), f (x (n + 1 - k) - x k) > 0 :=
  convex_rainbow_bound f hpos hanti hconv n hn x hx

theorem rainbow_bound_of_nonneg_coefficients (n : ℕ) (hn : Even n) (K : Matrix ℕ ℕ ℝ)
    (hK : K ∈ additiveClass n) :
    pfaffian (Icc 1 n) K ≥ ∏ k ∈ Icc 1 (n / 2), K k (n + 1 - k) ∧
      ∏ k ∈ Icc 1 (n / 2), K k (n + 1 - k) ≥ K 1 n ^ (n / 2) :=
  additive_rainbow_bound n hn K hK

theorem interval_decomposition (n : ℕ) (K : Matrix ℕ ℕ ℝ) {i j : ℕ} (hi : 1 ≤ i)
    (hij : i < j) (hj : j ≤ n) :
    K i j = ∑ J ∈ intervals n with i ∈ Icc J.1 J.2 ∧ j ∈ Icc J.1 J.2, alpha n K J :=
  _root_.interval_decomposition n K hi hij hj

theorem interval_decomposition_corner (n : ℕ) (K : Matrix ℕ ℕ ℝ) :
    alpha n K (1, n) = K 1 n :=
  _root_.interval_decomposition_corner n K

theorem interval_decomposition_pfaffian (n : ℕ) (K : Matrix ℕ ℕ ℝ) :
    pfaffian (Icc 1 n) K =
      MvPolynomial.aeval (fun J : intervals n => alpha n K J) (intervalPfaffian n) :=
  _root_.interval_decomposition_pfaffian n K

theorem twin_rows {R : Type*} [CommRing R] (n : ℕ) (A : Matrix ℕ ℕ R) {y : ℕ}
    (hy : 1 ≤ y) (hyn : y + 1 ≤ n)
    (htwin_right : ∀ z ∈ Icc 1 n, y + 1 < z → A y z = A (y + 1) z)
    (htwin_left : ∀ z ∈ Icc 1 n, z < y → A z y = A z (y + 1)) :
    pfaffian (Icc 1 n) A = A y (y + 1) * pfaffian (Icc 1 n \ {y, y + 1}) A :=
  pf_twin_rows n A hy hyn htwin_right htwin_left

theorem twin_rows_consecutive {ι : Type*} [LinearOrder ι] {R : Type*} [CommRing R]
    {S : Finset ι} (A : Matrix ι ι R) {y y' : ι} (hy : y ∈ S) (hy' : y' ∈ S) (hyy' : y < y')
    (hcons : ∀ z ∈ S, ¬(y < z ∧ z < y'))
    (htwin_right : ∀ z ∈ S, y' < z → A y z = A y' z)
    (htwin_left : ∀ z ∈ S, z < y → A z y = A z y') :
    pfaffian S A = A y y' * pfaffian (S \ {y, y'}) A :=
  pf_twin_rows_consecutive A hy hy' hyy' hcons htwin_right htwin_left

theorem coeff_nonneg (n : ℕ) (m : intervals n →₀ ℕ) :
    0 ≤ (intervalPfaffian n).coeff m :=
  _root_.coeff_nonneg n m

theorem homogeneous (n : ℕ) : (intervalPfaffian n).IsHomogeneous (n / 2) :=
  intervalPfaffian_isHomogeneous n

theorem coeff_corner (n : ℕ) (hn : Even n) (h : (1, n) ∈ intervals n) :
    (intervalPfaffian n).coeff (Finsupp.single ⟨(1, n), h⟩ (n / 2)) = 1 := by
  have h2 : 2 ≤ n := by
    simp only [intervals, mem_filter, mem_product, mem_Icc] at h
    omega
  exact _root_.coeff_corner n hn h2

theorem pfaffian_all_ones {R : Type*} [CommRing R] (n : ℕ) (hn : Even n) :
    pfaffian (Icc 1 n) (skewExtension (Matrix.of fun _ _ => (1 : R))) = 1 :=
  pfaffian_skewOnes n hn

theorem interval_coefficients_nonneg (f : ℝ → ℝ) (hf : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ f t)
    (hanti : AntitoneOn f (Set.Ioi 0)) (hconv : ConvexOn ℝ (Set.Ioi 0) f) (n : ℕ) (x : ℕ → ℝ)
    (hx : StrictMonoOn x (Set.Icc 1 n)) :
    kernel f x ∈ additiveClass n ∧ alpha n (kernel f x) (1, n) = f (x n - x 1) :=
  convex_kernel_additive f hf hanti hconv n x hx

theorem alternating_prefix_sum_nonneg {N : ℕ} (hN : Odd N) {L : Matrix ℕ ℕ ℝ}
    (hL : L ∈ additiveClass N) {q : ℕ} (hq : q ≤ N + 1) : 0 ≤ prefixSum N L q :=
  prefixSum_nonneg hN hL hq

theorem endpoint_inequality (n : ℕ) (hn : Even n) (h2 : 2 ≤ n) (K : Matrix ℕ ℕ ℝ)
    (hK : K ∈ additiveClass n) :
    pfaffian (Icc 1 n) K ≥ K 1 n * pfaffian (Icc 2 (n - 1)) K :=
  outer_pair_bound n hn h2 K hK

theorem albouy_moeckel_even_pos (n : ℕ) (hn : Even n) (x : ℕ → ℝ)
    (hx : StrictMonoOn x (Set.Icc 1 n)) :
    pfaffian (Icc 1 n) (kernel (fun r => r ^ (-2 : ℝ)) x) > 0 :=
  albouy_moeckel_pos n hn x hx

theorem rainbow_mem_perfectMatchings (n : ℕ) (hn : Even n) :
    rainbow n ∈ perfectMatchings (Icc 1 n) :=
  _root_.rainbow_mem_perfectMatchings n hn

theorem non_rainbow_not_lower_bound (n : ℕ) (hn : Even n) (M : Finset (ℕ × ℕ))
    (hM : M ∈ perfectMatchings (Icc 1 n)) (hMr : M ≠ rainbow n) :
    ∃ f : ℝ → ℝ, (∀ t ∈ Set.Ioi (0 : ℝ), 0 < f t) ∧ AntitoneOn f (Set.Ioi 0) ∧
      ConvexOn ℝ (Set.Ioi 0) f ∧
      ∃ x : ℕ → ℝ, StrictMonoOn x (Set.Icc 1 n) ∧
        pfaffian (Icc 1 n) (kernel f x) < ∏ e ∈ M, f (x e.2 - x e.1) :=
  exists_pfaffian_lt_prod_of_ne_rainbow n hn M hM hMr

theorem pfaffian_singleBorder_eq_prefixSum (n : ℕ) (K : Matrix ℕ ℕ ℝ) :
    pfaffian (Icc 0 n) (singleBorder (fun _ => 1) K) = prefixSum n K (n + 1) :=
  _root_.pfaffian_singleBorder_eq_prefixSum n K

theorem additive_single_border_bound (n : ℕ) (hn : Odd n) (K : Matrix ℕ ℕ ℝ)
    (hK : K ∈ additiveClass n) :
    pfaffian (Icc 0 n) (singleBorder (fun _ => 1) K) ≥ K 1 n ^ (n / 2) :=
  _root_.additive_single_border_bound n hn K hK

theorem convex_single_border_bound (f : ℝ → ℝ) (hpos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < f t)
    (hanti : AntitoneOn f (Set.Ioi 0)) (hconv : ConvexOn ℝ (Set.Ioi 0) f) (n : ℕ) (hn : Odd n)
    (x : ℕ → ℝ) (hx : StrictMonoOn x (Set.Icc 1 n)) :
    pfaffian (Icc 0 n) (singleBorder (fun _ => 1) (kernel f x)) ≥ f (x n - x 1) ^ (n / 2) ∧
      f (x n - x 1) ^ (n / 2) > 0 :=
  _root_.convex_single_border_bound f hpos hanti hconv n hn x hx

theorem additive_double_border_bound (n : ℕ) (hn : Even n) (h2 : 2 ≤ n) (K : Matrix ℕ ℕ ℝ)
    (hK : K ∈ additiveClass n) (x : ℕ → ℝ) (hx : StrictMonoOn x (Set.Icc 1 n)) :
    pfaffian (Icc 0 (n + 1)) (doubleBorder x (fun _ => 1) K) ≥
      K 1 n ^ (n / 2 - 1) * ∑ k ∈ Icc 1 (n / 2), (x (2 * k) - x (2 * k - 1)) :=
  _root_.additive_double_border_bound n hn h2 K hK x hx

theorem convex_double_border_bound (f : ℝ → ℝ) (hpos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < f t)
    (hanti : AntitoneOn f (Set.Ioi 0)) (hconv : ConvexOn ℝ (Set.Ioi 0) f) (n : ℕ) (hn : Even n)
    (h2 : 2 ≤ n) (x : ℕ → ℝ) (hx : StrictMonoOn x (Set.Icc 1 n)) :
    pfaffian (Icc 0 (n + 1)) (doubleBorder x (fun _ => 1) (kernel f x)) ≥
        f (x n - x 1) ^ (n / 2 - 1) * ∑ k ∈ Icc 1 (n / 2), (x (2 * k) - x (2 * k - 1)) ∧
      f (x n - x 1) ^ (n / 2 - 1) * ∑ k ∈ Icc 1 (n / 2), (x (2 * k) - x (2 * k - 1)) > 0 :=
  _root_.convex_double_border_bound f hpos hanti hconv n hn h2 x hx

theorem topCoeff_ιMulti {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → Fin n → R) :
    topCoeff R n (ExteriorAlgebra.ιMulti R n v) = Matrix.det (Matrix.of v) :=
  _root_.topCoeff_ιMulti v

theorem topCoeff_ιMulti_of_ne {R : Type*} [CommRing R] {n i : ℕ} (hi : i ≠ n)
    (v : Fin i → Fin n → R) :
    topCoeff R n (ExteriorAlgebra.ιMulti R i v) = 0 :=
  _root_.topCoeff_ιMulti_of_ne hi v

theorem topCoeff_topForm (R : Type*) [CommRing R] (n : ℕ) :
    topCoeff R n (topForm R n) = 1 :=
  _root_.topCoeff_topForm R n

theorem twoForm_pow {R : Type*} [CommRing R] {n k : ℕ} (hn : n = 2 * k)
    (A : Matrix (Fin n) (Fin n) R) :
    twoForm A ^ k = ((k.factorial : R) * pfaffian univ A) • topForm R n :=
  _root_.twoForm_pow hn A

theorem twoForm_pow_mul_ι {R : Type*} [CommRing R] {n k : ℕ} (hn : n = 2 * k + 1)
    (A : Matrix (Fin n) (Fin n) R) (v : Fin n → R) :
    twoForm A ^ k * ExteriorAlgebra.ι R v =
      ((k.factorial : R) * pfaffian univ (borderMatrix v A)) • topForm R n :=
  _root_.twoForm_pow_mul_ι hn A v

theorem twoForm_pow_mul_ι_mul_ι {R : Type*} [CommRing R] {n k : ℕ} (hn : n = 2 * k + 2)
    (A : Matrix (Fin n) (Fin n) R) (u v : Fin n → R) :
    twoForm A ^ k * ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v =
      (-((k.factorial : R) * pfaffian univ (doubleBorderMatrix u v A))) • topForm R n :=
  _root_.twoForm_pow_mul_ι_mul_ι hn A u v

theorem amForm_pow_eq {n : ℕ} (φ : ℝ → ℝ) {k : ℕ} (hn : n = 2 * k) (x : Fin n → ℝ) :
    amForm φ x ^ k = amK φ x • topForm ℝ n :=
  _root_.amForm_pow_eq φ hn x

theorem amForm_pow_mul_x_mul_L_eq {n : ℕ} (φ : ℝ → ℝ) {k : ℕ} (hk : 1 ≤ k) (hn : n = 2 * k)
    (x : Fin n → ℝ) :
    amForm φ x ^ (k - 1) * ExteriorAlgebra.ι ℝ x * ExteriorAlgebra.ι ℝ (amL n) =
      amKxL φ x • topForm ℝ n :=
  _root_.amForm_pow_mul_x_mul_L_eq φ hk hn x

theorem amForm_pow_mul_L_eq {n : ℕ} (φ : ℝ → ℝ) {k : ℕ} (hn : n = 2 * k + 1) (x : Fin n → ℝ) :
    amForm φ x ^ k * ExteriorAlgebra.ι ℝ (amL n) = amKL φ x • topForm ℝ n :=
  _root_.amForm_pow_mul_L_eq φ hn x

theorem amForm_pow_mul_x_eq {n : ℕ} (φ : ℝ → ℝ) {k : ℕ} (hn : n = 2 * k + 1) (x : Fin n → ℝ) :
    amForm φ x ^ k * ExteriorAlgebra.ι ℝ x = amKx φ x • topForm ℝ n :=
  _root_.amForm_pow_mul_x_eq φ hn x

theorem amK_eq_pfaffian (n : ℕ) (hn : Even n) (x : ℕ → ℝ) (hx : StrictMonoOn x (Set.Icc 1 n)) :
    amK newtonPhi (amConfig n x) =
      (-1) ^ (n / 2) * (n / 2).factorial *
        pfaffian (Icc 1 n) (kernel (fun r => r ^ (-2 : ℝ)) x) :=
  _root_.amK_eq_pfaffian n hn x hx

theorem amKL_eq_pfaffian (n : ℕ) (hn : Odd n) (x : ℕ → ℝ) (hx : StrictMonoOn x (Set.Icc 1 n)) :
    amKL newtonPhi (amConfig n x) =
      (-1) ^ (n / 2) * (n / 2).factorial *
        pfaffian (Icc 0 n) (singleBorder (fun _ => 1) (kernel (fun r => r ^ (-2 : ℝ)) x)) :=
  _root_.amKL_eq_pfaffian n hn x hx

theorem amKxL_eq_pfaffian (n : ℕ) (hn : Even n) (h2 : 2 ≤ n) (x : ℕ → ℝ)
    (hx : StrictMonoOn x (Set.Icc 1 n)) :
    amKxL newtonPhi (amConfig n x) =
      (-1) ^ (n / 2) * (n / 2 - 1).factorial *
        pfaffian (Icc 0 (n + 1))
          (doubleBorder x (fun _ => 1) (kernel (fun r => r ^ (-2 : ℝ)) x)) :=
  _root_.amKxL_eq_pfaffian n hn h2 x hx

theorem amK_comp_perm {n : ℕ} (φ : ℝ → ℝ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    amK φ (x ∘ σ) = (Equiv.Perm.sign σ : ℝ) * amK φ x :=
  _root_.amK_comp_perm φ x σ

theorem amKxL_comp_perm {n : ℕ} (φ : ℝ → ℝ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    amKxL φ (x ∘ σ) = (Equiv.Perm.sign σ : ℝ) * amKxL φ x :=
  _root_.amKxL_comp_perm φ x σ

theorem amKL_comp_perm {n : ℕ} (φ : ℝ → ℝ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    amKL φ (x ∘ σ) = (Equiv.Perm.sign σ : ℝ) * amKL φ x :=
  _root_.amKL_comp_perm φ x σ

theorem amK_sign_of_strictMono {n : ℕ} (hn : Even n) {x : Fin n → ℝ} (hx : StrictMono x) :
    0 < (-1) ^ (n / 2) * amK newtonPhi x :=
  _root_.amK_sign_of_strictMono hn hx

theorem amKL_sign_of_strictMono {n : ℕ} (hn : Odd n) {x : Fin n → ℝ} (hx : StrictMono x) :
    0 < (-1) ^ (n / 2) * amKL newtonPhi x :=
  _root_.amKL_sign_of_strictMono hn hx

theorem amKxL_sign_of_strictMono {n : ℕ} (hn : Even n) (h2 : 2 ≤ n) {x : Fin n → ℝ}
    (hx : StrictMono x) :
    0 < (-1) ^ (n / 2) * amKxL newtonPhi x :=
  _root_.amKxL_sign_of_strictMono hn h2 hx

theorem albouy_moeckel_of_strictMono {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x) :
    (Even n → amK newtonPhi x ≠ 0) ∧ (Even n → 2 ≤ n → amKxL newtonPhi x ≠ 0) ∧
      (Odd n → amKL newtonPhi x ≠ 0) :=
  _root_.albouy_moeckel_of_strictMono hx

theorem albouy_moeckel_of_injective {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x) :
    (Even n → amK newtonPhi x ≠ 0) ∧ (Even n → 2 ≤ n → amKxL newtonPhi x ≠ 0) ∧
      (Odd n → amKL newtonPhi x ≠ 0) :=
  _root_.albouy_moeckel_of_injective hx

theorem amNonsingular_iff {n : ℕ} {x : Fin n → ℝ} :
    AMNonsingular x ↔ 2 ≤ n ∧ Function.Injective x :=
  _root_.amNonsingular_iff

theorem albouy_moeckel_conjecture (n : ℕ) (x : Fin n → ℝ) (hx : AMNonsingular x) :
    (Even n → amK newtonPhi x ≠ 0 ∧ amKxL newtonPhi x ≠ 0) ∧
      (Odd n → amKL newtonPhi x ≠ 0) :=
  _root_.albouy_moeckel_conjecture n x hx

end ConvexPfaffian
