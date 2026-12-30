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
  have hins : Icc 0 n = insert 0 (Icc 1 n) := by
    ext x
    simp only [mem_insert, mem_Icc]
    omega
  rw [hins, pfaffian_insert_of_forall_lt (fun x hx => by simp only [mem_Icc] at hx; omega),
    prefixSum, show Ico 1 (n + 1) = Icc 1 n by ext x; simp only [mem_Ico, mem_Icc]; omega]
  refine sum_congr rfl fun t ht => ?_
  simp only [mem_Icc] at ht
  have hcard : #{x ∈ Icc 1 n | x < t} = t - 1 := by
    rw [show {x ∈ Icc 1 n | x < t} = Ico 1 t by
      ext x; simp only [mem_filter, mem_Icc, mem_Ico]; omega, Nat.card_Ico]
  have hpf : pfaffian ((Icc 1 n).erase t) (singleBorder (fun _ => 1) K) =
      pfaffian (Icc 1 n \ {t}) K := by
    rw [sdiff_singleton_eq_erase]
    refine pfaffian_congr fun a ha b hb _ => ?_
    simp only [mem_erase, mem_Icc] at ha hb
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    simp [singleBorder, ha0, hb0]
  have ht0 : t ≠ 0 := by omega
  have hentry : singleBorder (fun _ => (1 : ℝ)) K 0 t = 1 := by simp [singleBorder, ht0]
  rw [hcard, hpf, hentry, mul_one, show t + 1 = t - 1 + 2 by omega, pow_add, neg_one_sq,
    mul_one]

/-- **Singly bordered Pfaffian.** For odd `n = 2m + 1` and `K ∈ 𝒜_n`, with `L = (1, …, 1)`:
`Pf [[0, Lᵀ], [-L, K]] ≥ K(1, n)^m`. (For `n = 1` both sides are `1`.) -/
theorem additive_single_border_bound (n : ℕ) (hn : Odd n) (K : Matrix ℕ ℕ ℝ)
    (hK : K ∈ additiveClass n) :
    pfaffian (Icc 0 n) (singleBorder (fun _ => 1) K) ≥ K 1 n ^ (n / 2) := by
  rw [pfaffian_singleBorder_eq_prefixSum]
  obtain ⟨m, hm⟩ := hn
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · obtain rfl : n = 1 := by omega
    simp [prefixSum, pfaffian_empty]
  have hdiv : n / 2 = m := by omega
  have hcorner : alpha n K (1, n) = K 1 n := by
    have h1 : n ≠ n + 1 := by omega
    have h2 : 1 ≠ n + 1 := by omega
    simp [alpha, pad]
  have hmem : (1, n) ∈ intervals n := by
    simp only [intervals, mem_filter, mem_product, mem_Icc]
    omega
  set c := K 1 n with hc
  have hc0 : 0 ≤ c := hcorner ▸ hK _ hmem
  rcases hc0.eq_or_lt with hc0 | hc0
  · rw [← hc0, hdiv, zero_pow (by omega)]
    exact prefixSum_nonneg ⟨m, hm⟩ hK le_rfl
  -- Subtract the corner from every entry; the result is additive with corner `0`.
  set L : Matrix ℕ ℕ ℝ := Matrix.of fun i j => K i j - c with hL
  have hLadd : L ∈ additiveClass n := by
    rintro ⟨p, r⟩ hJ
    have hJ' := hJ
    simp only [intervals, mem_filter, mem_product, mem_Icc] at hJ'
    obtain ⟨⟨⟨hp1, -⟩, -, hrn⟩, hpr⟩ := hJ'
    have hpad : ∀ i j, pad n L i j = pad n K i j - if i = 0 ∨ j = n + 1 then 0 else c := by
      intro i j
      unfold pad
      split_ifs <;> simp [hL]
    have hα : alpha n L (p, r) =
        alpha n K (p, r) - if p = 1 ∧ r = n then c else 0 := by
      have hr1 : r ≠ n + 1 := by omega
      have hp0 : p ≠ 0 := by omega
      simp only [alpha, hpad, hr1, hp0, or_false, false_or, ite_false]
      by_cases hp : p = 1
      · by_cases hr : r = n
        · simp [hp, hr]
        · have : r + 1 ≠ n + 1 := by omega
          simp [hp, hr]
      · have hp' : p - 1 ≠ 0 := by omega
        by_cases hr : r = n
        · simp [hp, hp', hr]
        · have : r + 1 ≠ n + 1 := by omega
          simp [hp, hp', hr]
          ring
    rw [hα]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      rw [hcorner, sub_self]
    · rw [sub_zero]
      exact hK _ hJ
  have hB := oneBorder_mem_additiveClass hLadd (n + 1) hc0.le
  obtain ⟨hpf, hge, -⟩ :=
    additive_lower_bound (n + 1) (Odd.add_one ⟨m, hm⟩) (by omega) _ hB
  have hcornerB : oneBorder L (n + 1) c 1 (n + 1) = c := by simp [oneBorder]
  have hZ : prefixSum n (Matrix.of fun i j => L i j + if j < n + 1 then c else 0) (n + 1) =
      prefixSum n K (n + 1) := by
    refine sum_congr rfl fun t _ => ?_
    congr 1
    refine pfaffian_congr fun a _ b hb _ => ?_
    simp only [mem_sdiff, mem_Icc] at hb
    have : b ≤ n := by omega
    simp [hL, this]
  have h := pfaffian_oneBorder n L (q := n + 1) le_rfl c
  rw [hpf, hZ] at h
  rw [h, hcornerB, show (n + 1) / 2 = m + 1 by omega, pow_succ'] at hge
  rw [hdiv]
  exact le_of_mul_le_mul_left hge hc0

/-- **Singly bordered Pfaffian, kernel form.** For `f` positive, nonincreasing and convex on
`(0, ∞)`, odd `n = 2m + 1` and `x_1 < ⋯ < x_n`, with `L = (1, …, 1)`:
`Pf [[0, Lᵀ], [-L, A_f(x)]] ≥ f(x_n - x_1)^m > 0`. -/
theorem convex_single_border_bound (f : ℝ → ℝ) (hpos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < f t)
    (hanti : AntitoneOn f (Set.Ioi 0)) (hconv : ConvexOn ℝ (Set.Ioi 0) f) (n : ℕ) (hn : Odd n)
    (x : ℕ → ℝ) (hx : StrictMonoOn x (Set.Icc 1 n)) :
    pfaffian (Icc 0 n) (singleBorder (fun _ => 1) (kernel f x)) ≥ f (x n - x 1) ^ (n / 2) ∧
      f (x n - x 1) ^ (n / 2) > 0 := by
  have hadd := (convex_kernel_additive f (fun t ht => (hpos t ht).le) hanti hconv n x hx).1
  refine ⟨additive_single_border_bound n hn _ hadd, ?_⟩
  obtain ⟨m, hm⟩ := hn
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · rw [show n / 2 = 0 by omega, pow_zero]
    exact one_pos
  have hlt : x 1 < x n := hx ⟨le_rfl, by omega⟩ ⟨by omega, le_rfl⟩ (by omega)
  exact pow_pos (hpos _ (sub_pos.2 hlt)) _

/-! ### The doubly bordered Pfaffian -/

/-- **Last-point expansion.** If `z` is larger than every element of `s`, the
Pfaffian expands along the column of `z`, with the signs `(-1)^#{x ∈ s | x < l}`. -/
theorem pfaffian_insert_of_forall_gt {R : Type*} [CommRing R] {z : ℕ} {s : Finset ℕ}
    (h : ∀ x ∈ s, x < z) (A : Matrix ℕ ℕ R) :
    pfaffian (insert z s) A =
      ∑ l ∈ s, (-1) ^ #{x ∈ s | x < l} * A l z * pfaffian (s.erase l) A := by
  have hz : z ∉ s := fun hz => lt_irrefl z (h z hz)
  -- Every perfect matching of `insert z s` has exactly one edge at `z`.
  have hsplit : ∀ g : Finset (ℕ × ℕ) → R, ∑ M ∈ perfectMatchings (insert z s), g M =
      ∑ l ∈ s, ∑ M ∈ perfectMatchings (insert z s) with (l, z) ∈ M, g M := by
    intro g
    have hone : ∀ M ∈ perfectMatchings (insert z s),
        g M = ∑ l ∈ s, if (l, z) ∈ M then g M else 0 := by
      intro M hM
      have hzS : z ∈ insert z s := mem_insert_self _ _
      obtain ⟨e, he⟩ := card_eq_one.1 ((mem_perfectMatchings.1 hM).2 z hzS)
      have hemem : e ∈ M ∧ (e.1 = z ∨ e.2 = z) := by
        have : e ∈ ({e} : Finset (ℕ × ℕ)) := mem_singleton_self e
        rwa [← he, mem_filter] at this
      obtain ⟨h1, h2, h12⟩ := PerfectMatching.edge hM hemem.1
      have he2 : e.2 = z := by
        rcases hemem.2 with h' | h'
        · rcases mem_insert.1 h2 with h2' | h2'
          · exact h2'
          · have := h _ h2'
            omega
        · exact h'
      have he1 : e.1 ∈ s := by
        rcases mem_insert.1 h1 with h1' | h1'
        · omega
        · exact h1'
      have heq : e = (e.1, z) := Prod.ext rfl he2
      rw [sum_eq_single_of_mem e.1 he1, ite_eq_left (heq ▸ hemem.1)]
      intro l hl hne
      refine ite_eq_right fun hmem => hne ?_
      have := PerfectMatching.eq_of_mem hM hzS hmem hemem.1 (Or.inr rfl) (Or.inr he2)
      exact congrArg Prod.fst this
    rw [sum_congr rfl hone, sum_comm]
    exact sum_congr rfl fun l _ => (sum_filter _ _).symm
  rw [pfaffian, hsplit]
  refine sum_congr rfl fun l hl => ?_
  have hlz : l < z := h l hl
  rw [sum_perfectMatchings_filter_mem (mem_insert_of_mem hl) (mem_insert_self _ _) hlz]
  have hset : insert z s \ {l, z} = s.erase l := by
    ext x
    simp only [mem_sdiff, mem_insert, mem_singleton, mem_erase]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact absurd (Or.inr h1) h2
      · exact ⟨fun h3 => h2 (Or.inl h3), h1⟩
    · rintro ⟨h1, h2⟩
      refine ⟨Or.inr h2, ?_⟩
      rintro (h3 | h3)
      · exact h1 h3
      · exact hz (h3 ▸ h2)
  rw [hset, pfaffian, mul_sum]
  refine sum_congr rfl fun M hM => ?_
  have hlnot : l ∉ s.erase l := notMem_erase _ _
  have hnot : (l, z) ∉ M := fun hmem => hlnot (PerfectMatching.edge hM hmem).1
  have hcross : crossings (insert (l, z) M) =
      crossings M + #{e ∈ M | e.1 < l ∧ l < e.2} := by
    rw [crossings_eq_sum_sum, crossings_eq_sum_sum, sum_insert hnot, card_filter]
    have h0 : (∑ f ∈ insert (l, z) M,
        if (l, z).1 < f.1 ∧ f.1 < (l, z).2 ∧ (l, z).2 < f.2 then 1 else 0) = 0 := by
      refine sum_eq_zero fun f hf => ite_eq_right ?_
      rcases mem_insert.1 hf with rfl | hf
      · exact fun h' => lt_irrefl _ h'.1
      · have := h _ (mem_of_mem_erase (PerfectMatching.edge hM hf).2.1)
        simp only
        omega
    rw [h0, zero_add, add_comm (∑ e ∈ M, ∑ f ∈ M, _), ← sum_add_distrib]
    refine sum_congr rfl fun e he => ?_
    rw [sum_insert hnot]
    have := h _ (mem_of_mem_erase (PerfectMatching.edge hM he).2.1)
    simp only [this, and_true]
  have hsign : (-1 : R) ^ #{e ∈ M | e.1 < l ∧ l < e.2} = (-1) ^ #{x ∈ s | x < l} := by
    have h1 := PerfectMatching.card_filter_lt hM hlnot
    have h2 : #{x ∈ s.erase l | x < l} = #{x ∈ s | x < l} := by
      rw [filter_erase, erase_eq_of_notMem (by simp)]
    rw [← h2, h1, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [prod_insert hnot, hcross, pow_add, hsign]
  ring

/-- Scaling rows and columns by `d` multiplies the Pfaffian by `∏ d`. -/
theorem pfaffian_mul_mul (S : Finset ℕ) (d : ℕ → ℝ) (A : Matrix ℕ ℕ ℝ) :
    pfaffian S (Matrix.of fun i j => d i * d j * A i j) = (∏ t ∈ S, d t) * pfaffian S A := by
  rw [pfaffian, pfaffian, mul_sum]
  refine sum_congr rfl fun M hM => ?_
  have h : ∏ t ∈ S, d t = ∏ e ∈ M, d e.1 * d e.2 :=
    PerfectMatching.sum_eq (β := Additive ℝ) hM fun t => Additive.ofMul (d t)
  simp only [Matrix.of_apply]
  rw [h, prod_mul_distrib]
  ring

/-- `∑_{t=1}^{g} (-1)^(t+1)` is `1` for odd `g` and `0` for even `g`. -/
theorem sum_Icc_neg_one_pow_succ (g : ℕ) :
    ∑ t ∈ Icc 1 g, (-1 : ℝ) ^ (t + 1) = if Odd g then 1 else 0 := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [sum_Icc_succ_top (by omega), ih]
    rcases Nat.even_or_odd g with hg | hg
    · have h1 : Odd (g + 1) := hg.add_one
      have h2 : Even (g + 1 + 1) := h1.add_one
      simp [Nat.not_odd_iff_even.2 hg, h1, h2.neg_one_pow]
    · have h1 : Even (g + 1) := hg.add_one
      have h2 : Odd (g + 1 + 1) := h1.add_one
      simp [hg, Nat.not_odd_iff_even.2 h1, h2.neg_one_pow]

/-- For even `n` and `g ≤ n`: `∑_{j=g+1}^{n} (-1)^j` is `1` for odd `g` and `0` for even `g`. -/
theorem sum_Ioc_neg_one_pow {g n : ℕ} (hg : g ≤ n) (hn : Even n) :
    ∑ j ∈ Ioc g n, (-1 : ℝ) ^ j = if Odd g then 1 else 0 := by
  have hneg : ∀ k, ∑ j ∈ Ioc 0 k, (-1 : ℝ) ^ j = -if Odd k then 1 else 0 := by
    intro k
    rw [← sum_Icc_neg_one_pow_succ, ← sum_neg_distrib, show Ioc 0 k = Icc 1 k by
      ext x; simp only [mem_Ioc, mem_Icc]; omega]
    refine sum_congr rfl fun t _ => ?_
    rw [pow_succ]
    ring
  have h := sum_Ioc_consecutive (fun j => (-1 : ℝ) ^ j) (Nat.zero_le g) hg
  rw [hneg, hneg] at h
  simp only [Nat.not_odd_iff_even.2 hn, ite_false, neg_zero] at h
  linarith

/-- The signed double sum over ordered pairs of `[1, G]` of the two-point deletions cancels. -/
theorem sum_sum_pfaffian_sdiff_eq_zero (n G : ℕ) (hG : G ≤ n) (K : Matrix ℕ ℕ ℝ) :
    ∑ t ∈ Icc 1 G, (-1 : ℝ) ^ (t + 1) * ∑ j ∈ (Icc 1 G).erase t,
      (-1) ^ #{x ∈ (Icc 1 n).erase t | x < j} * pfaffian (((Icc 1 n).erase t).erase j) K = 0 := by
  set h : ℕ → ℕ → ℝ := fun t j => if t = j then 0 else
    (-1) ^ (t + 1) * ((-1) ^ #{x ∈ (Icc 1 n).erase t | x < j} *
      pfaffian (((Icc 1 n).erase t).erase j) K) with hh
  have hsum : ∑ t ∈ Icc 1 G, (-1 : ℝ) ^ (t + 1) * ∑ j ∈ (Icc 1 G).erase t,
      (-1) ^ #{x ∈ (Icc 1 n).erase t | x < j} * pfaffian (((Icc 1 n).erase t).erase j) K =
      ∑ t ∈ Icc 1 G, ∑ j ∈ Icc 1 G, h t j := by
    refine sum_congr rfl fun t _ => ?_
    rw [mul_sum, ← sum_erase (Icc 1 G) (show h t t = 0 by simp [hh])]
    refine sum_congr rfl fun j hj => ?_
    simp only [hh, ite_eq_right (ne_of_mem_erase hj).symm]
  have hcard : ∀ t ∈ Icc 1 G, ∀ j ∈ Icc 1 G, t < j →
      #{x ∈ (Icc 1 n).erase t | x < j} = j - 2 ∧
        #{x ∈ (Icc 1 n).erase j | x < t} = t - 1 := by
    intro t ht j hj htj
    simp only [mem_Icc] at ht hj
    constructor
    · rw [show {x ∈ (Icc 1 n).erase t | x < j} = (Ico 1 j).erase t by
        ext x; simp only [mem_filter, mem_erase, mem_Icc, mem_Ico]; omega,
        card_erase_of_mem (mem_Ico.2 ⟨ht.1, htj⟩), Nat.card_Ico]
      omega
    · rw [show {x ∈ (Icc 1 n).erase j | x < t} = Ico 1 t by
        ext x; simp only [mem_filter, mem_erase, mem_Icc, mem_Ico]; omega, Nat.card_Ico]
  have hanti : ∀ t ∈ Icc 1 G, ∀ j ∈ Icc 1 G, t < j → h j t = -h t j := by
    intro t ht j hj htj
    obtain ⟨h1, h2⟩ := hcard t ht j hj htj
    simp only [mem_Icc] at ht hj
    simp only [hh, ite_eq_right htj.ne, ite_eq_right htj.ne', h1, h2, erase_right_comm (a := j)]
    rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, ← neg_mul]
    congr 1
    rw [show j + 1 + (t - 1) = t + 1 + (j - 2) + 1 by omega, pow_succ, mul_neg_one]
  have hanti' : ∀ t ∈ Icc 1 G, ∀ j ∈ Icc 1 G, h j t = -h t j := by
    intro t ht j hj
    rcases lt_trichotomy t j with htj | rfl | htj
    · exact hanti t ht j hj htj
    · simp [hh]
    · rw [hanti j hj t ht htj, neg_neg]
  have hneg : ∑ t ∈ Icc 1 G, ∑ j ∈ Icc 1 G, h t j =
      -∑ t ∈ Icc 1 G, ∑ j ∈ Icc 1 G, h t j := by
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun t ht => ?_
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun j hj => hanti' t ht j hj
  rw [hsum]
  linarith

/-- `K` with a new last point `n + 1`, joined to each `i > g` with weight `s`, and `s` added to
every entry whose first index is beyond `g`. -/
def lastBorder (n g : ℕ) (K : Matrix ℕ ℕ ℝ) (s : ℝ) : Matrix ℕ ℕ ℝ :=
  Matrix.of fun i j => (if j = n + 1 then 0 else K i j) + if g < i then s else 0

/-- `lastBorder` preserves additivity. -/
theorem lastBorder_mem_additiveClass {n g : ℕ} {K : Matrix ℕ ℕ ℝ} (hK : K ∈ additiveClass n)
    {s : ℝ} (hs : 0 ≤ s) : lastBorder n g K s ∈ additiveClass (n + 1) := by
  have hpad : ∀ i j, j ≤ n + 1 → pad (n + 1) (lastBorder n g K s) i j =
      pad n K i j + if g < i then s else 0 := by
    intro i j hj
    have hj2 : j ≠ n + 1 + 1 := by omega
    by_cases hi : i = 0
    · simp [pad, hi]
    · by_cases hjn : j = n + 1 <;> simp [pad, lastBorder, hi, hj2, hjn]
  have hlast : ∀ i, pad (n + 1) (lastBorder n g K s) i (n + 1 + 1) = 0 := fun i => by simp [pad]
  have hcol : ∀ i, pad n K i (n + 1) = 0 := fun i => by simp [pad]
  rintro ⟨p, r⟩ hJ
  simp only [intervals, mem_filter, mem_product, mem_Icc] at hJ
  obtain ⟨⟨⟨hp1, -⟩, -, hrn⟩, hpr⟩ := hJ
  simp only [alpha]
  rcases (show r ≤ n ∨ r = n + 1 by omega) with hr | rfl
  · have hα := hK (p, r) (by
      simp only [intervals, mem_filter, mem_product, mem_Icc]
      omega)
    simp only [alpha] at hα
    rw [hpad p r (by omega), hpad (p - 1) r (by omega), hpad p (r + 1) (by omega),
      hpad (p - 1) (r + 1) (by omega)]
    linarith
  · rw [hlast, hlast, hpad p _ le_rfl, hpad (p - 1) _ le_rfl, hcol, hcol]
    simp only [zero_add, sub_zero, add_zero, sub_nonneg]
    split_ifs <;> first | omega | linarith

/-- The mixed differences are additive in the family. -/
theorem alpha_add (n : ℕ) (A B : Matrix ℕ ℕ ℝ) (J : ℕ × ℕ) :
    alpha n (A + B) J = alpha n A J + alpha n B J := by
  have h : ∀ i j, pad n (A + B) i j = pad n A i j + pad n B i j := by
    intro i j
    unfold pad
    split_ifs <;> simp
  simp only [alpha, h]
  ring

/-- `F_n` is monotone on nonnegative interval coefficients. -/
theorem aeval_intervalPfaffian_mono (n : ℕ) {a b : intervals n → ℝ} (ha : ∀ J, 0 ≤ a J)
    (hab : ∀ J, a J ≤ b J) :
    MvPolynomial.aeval a (intervalPfaffian n) ≤ MvPolynomial.aeval b (intervalPfaffian n) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq,
    MvPolynomial.eval₂_eq]
  refine sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ ?_
  · exact Finset.prod_le_prod₀ (fun J _ => pow_nonneg (ha J) _) fun J _ =>
      pow_le_pow_left₀ (ha J) (hab J) _
  · rw [eq_intCast]
    exact Int.cast_nonneg (coeff_nonneg n m)

/-- The quotient by `s²` of the Pfaffian of the family with two new points (see
`pfaffian_twoStep`). -/
noncomputable def twoStepQuot (n g : ℕ) (K : Matrix ℕ ℕ ℝ) (s : ℝ) : ℝ :=
  ∑ t ∈ Icc 1 g, (-1) ^ (t + 1) * pfaffian (Icc 1 (n + 1) \ {t})
    (Matrix.of fun i j => if j = n + 1 then (if g < i then 1 else 0)
      else K i j + (if g < i then s else 0) + if j < g + 1 then s else 0)

/-- With a new first point joined to `[1, g]` and a new last point joined to `[g + 1, n]`, both
with weight `s`, the Pfaffian is `s²` times a polynomial in `s`. -/
theorem pfaffian_twoStep {n g : ℕ} (hg : g < n) (K : Matrix ℕ ℕ ℝ) (s : ℝ) :
    pfaffian (Icc 1 (n + 2)) (oneBorder (lastBorder n g K s) (g + 1) s) =
      s ^ 2 * twoStepQuot n g K s := by
  rw [show n + 2 = n + 1 + 1 by omega, pfaffian_oneBorder (n + 1) _ (by omega), prefixSum,
    twoStepQuot, show Ico 1 (g + 1) = Icc 1 g by ext x; simp only [mem_Ico, mem_Icc]; omega,
    pow_two, mul_assoc]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun t ht => ?_
  simp only [mem_Icc] at ht
  rw [mul_left_comm]
  congr 1
  have hprod : ∏ k ∈ Icc 1 (n + 1) \ {t}, (if k = n + 1 then s else 1) = s := by
    rw [prod_ite_eq' (Icc 1 (n + 1) \ {t}) (n + 1) fun _ => s, ite_eq_left]
    simp only [mem_sdiff, mem_Icc, mem_singleton]
    omega
  conv_rhs => enter [1]; rw [← hprod]
  rw [← pfaffian_mul_mul]
  refine pfaffian_congr fun a ha b hb hab => ?_
  simp only [mem_sdiff, mem_Icc] at ha hb
  have ha' : a ≠ n + 1 := by omega
  by_cases hbn : b = n + 1
  · have : ¬b < g + 1 := by omega
    simp [lastBorder, hbn, ha', show ¬n < g by omega]
  · simp [lastBorder, hbn, ha']

/-- `twoStepQuot` is continuous in `s`. -/
theorem continuous_twoStepQuot (n g : ℕ) (K : Matrix ℕ ℕ ℝ) :
    Continuous (twoStepQuot n g K) := by
  refine continuous_finsetSum _ fun t _ => continuous_const.mul ?_
  unfold pfaffian
  refine continuous_finsetSum _ fun M _ => continuous_const.mul
    (continuous_finsetProd _ fun e _ => ?_)
  simp only [Matrix.of_apply]
  split_ifs <;> fun_prop

/-- At `s = 0` the quotient is the signed sum of the two-point deletions with one point on each
side of `g`. -/
theorem twoStepQuot_zero {n g : ℕ} (hg : g < n) (K : Matrix ℕ ℕ ℝ) :
    twoStepQuot n g K 0 = ∑ t ∈ Icc 1 g, (-1) ^ (t + 1) * ∑ j ∈ Ioc g n,
      (-1) ^ #{x ∈ (Icc 1 n).erase t | x < j} * pfaffian (((Icc 1 n).erase t).erase j) K := by
  refine sum_congr rfl fun t ht => ?_
  simp only [mem_Icc] at ht
  congr 1
  have htn : t ∈ Icc 1 n := mem_Icc.2 ⟨ht.1, by omega⟩
  have hset : Icc 1 (n + 1) \ {t} = insert (n + 1) ((Icc 1 n).erase t) := by
    ext x
    simp only [mem_sdiff, mem_Icc, mem_singleton, mem_insert, mem_erase]
    omega
  rw [hset, pfaffian_insert_of_forall_gt (fun x hx => by
    simp only [mem_erase, mem_Icc] at hx; omega),
    show Ioc g n = {j ∈ (Icc 1 n).erase t | g < j} by
      ext x; simp only [mem_Ioc, mem_filter, mem_erase, mem_Icc]; omega, sum_filter]
  refine sum_congr rfl fun j hj => ?_
  have hpf : pfaffian (((Icc 1 n).erase t).erase j)
      (Matrix.of fun i j => if j = n + 1 then (if g < i then (1 : ℝ) else 0)
        else K i j + (if g < i then 0 else 0) + if j < g + 1 then 0 else 0) =
      pfaffian (((Icc 1 n).erase t).erase j) K := by
    refine pfaffian_congr fun a _ b hb _ => ?_
    simp only [mem_erase, mem_Icc] at hb
    have : b ≠ n + 1 := by omega
    simp [this]
  rw [hpf]
  simp only [Matrix.of_apply, ite_true]
  split_ifs <;> ring

/-- **The `g`-th layer.** For even `n ≥ 2`, `K ∈ 𝒜_n` and `g < n`, the quotient at `0` is at
least its value for the constant family `K(1, n)`, namely `K(1, n)^(n/2 - 1)` for odd `g` and
`0` for even `g`. -/
theorem le_twoStepQuot_zero {n g : ℕ} (hn : Even n) (h2 : 2 ≤ n) (hg : g < n)
    {K : Matrix ℕ ℕ ℝ} (hK : K ∈ additiveClass n) :
    K 1 n ^ (n / 2 - 1) * (if Odd g then 1 else 0) ≤ twoStepQuot n g K 0 := by
  set c := K 1 n with hc
  set C : Matrix ℕ ℕ ℝ := Matrix.of fun _ _ => c with hC
  -- The constant family.
  have hconst : twoStepQuot n g C 0 = c ^ (n / 2 - 1) * (if Odd g then 1 else 0) := by
    rw [twoStepQuot_zero hg]
    have hterm : ∀ t ∈ Icc 1 g, ∀ j ∈ Ioc g n,
        (-1 : ℝ) ^ #{x ∈ (Icc 1 n).erase t | x < j} *
          pfaffian (((Icc 1 n).erase t).erase j) C = (-1) ^ j * c ^ (n / 2 - 1) := by
      intro t ht j hj
      simp only [mem_Icc] at ht
      simp only [mem_Ioc] at hj
      have htn : t ∈ Icc 1 n := mem_Icc.2 ⟨ht.1, by omega⟩
      have hjt : j ∈ (Icc 1 n).erase t := by
        simp only [mem_erase, mem_Icc]
        omega
      have hrank : #{x ∈ (Icc 1 n).erase t | x < j} = j - 2 := by
        rw [show {x ∈ (Icc 1 n).erase t | x < j} = (Ico 1 j).erase t by
          ext x; simp only [mem_filter, mem_erase, mem_Icc, mem_Ico]; omega,
          card_erase_of_mem (mem_Ico.2 ⟨ht.1, by omega⟩), Nat.card_Ico]
        omega
      have hcard : #(((Icc 1 n).erase t).erase j) = n - 2 := by
        rw [card_erase_of_mem hjt, card_erase_of_mem htn, Nat.card_Icc]
        omega
      have hC' : C = c • Matrix.of fun _ _ => (1 : ℝ) := by
        ext
        simp [hC]
      have heven : Even #(((Icc 1 n).erase t).erase j) := by
        rw [hcard]
        obtain ⟨m, hm⟩ := hn
        exact ⟨m - 1, by omega⟩
      rw [hrank, hC', pfaffian_smul, ← pfaffian_skewExtension _ (Matrix.of fun _ _ => (1 : ℝ)),
        pfaffian_skewExtension_ones_of_even_card heven, mul_one, hcard,
        show (n - 2) / 2 = n / 2 - 1 by omega]
      congr 1
      conv_rhs => rw [show j = j - 2 + 2 by omega, pow_add, neg_one_sq, mul_one]
    rw [sum_congr rfl fun t ht => by rw [sum_congr rfl (hterm t ht), ← sum_mul], ← sum_mul,
      sum_Icc_neg_one_pow_succ, sum_Ioc_neg_one_pow hg.le hn]
    split_ifs <;> ring
  -- The corner is nonnegative, and `C` and `K - C` are additive.
  have hcorner : alpha n K (1, n) = c := by
    have h1 : n ≠ n + 1 := by omega
    have h3 : n + 1 ≠ 1 := by omega
    simp [alpha, pad, hc]
  have hmem : (1, n) ∈ intervals n := by
    simp only [intervals, mem_filter, mem_product, mem_Icc]
    omega
  have hc0 : 0 ≤ c := hcorner ▸ hK _ hmem
  have hCα : ∀ J ∈ intervals n, alpha n C J = if J = (1, n) then c else 0 := by
    rintro ⟨p, r⟩ hJ
    simp only [intervals, mem_filter, mem_product, mem_Icc] at hJ
    obtain ⟨⟨⟨hp1, -⟩, -, hrn⟩, hpr⟩ := hJ
    have hpad : ∀ i j, pad n C i j = if i = 0 ∨ j = n + 1 then 0 else c := by
      intro i j
      simp [pad, hC]
    have hr1 : r ≠ n + 1 := by omega
    have hp0 : p ≠ 0 := by omega
    simp only [alpha, hpad, hr1, hp0, or_false, false_or, ite_false, Prod.mk.injEq]
    by_cases hp : p = 1
    · by_cases hr : r = n
      · simp [hp, hr]
      · have : r + 1 ≠ n + 1 := by omega
        simp [hp, hr]
    · have hp' : p - 1 ≠ 0 := by omega
      by_cases hr : r = n
      · simp [hp, hp', hr]
      · have : r + 1 ≠ n + 1 := by omega
        simp [hp, hp']
  have hCadd : C ∈ additiveClass n := by
    intro J hJ
    rw [hCα J hJ]
    split_ifs
    exacts [hc0, le_rfl]
  have hDadd : K - C ∈ additiveClass n := by
    intro J hJ
    have h := alpha_add n (K - C) C J
    rw [sub_add_cancel, hCα J hJ] at h
    split_ifs at h with hJn
    · rw [hJn] at h ⊢
      linarith
    · have := hK J hJ
      linarith
  -- Monotonicity of `F_{n+2}` for `s > 0`.
  have hmono : ∀ s > 0, twoStepQuot n g C s ≤ twoStepQuot n g K s := by
    intro s hs
    have hBC := oneBorder_mem_additiveClass (lastBorder_mem_additiveClass (g := g) hCadd hs.le)
      (g + 1) hs.le
    have hBD := oneBorder_mem_additiveClass
      (lastBorder_mem_additiveClass (g := g) hDadd le_rfl) (g + 1) le_rfl
    have hsum : oneBorder (lastBorder n g K s) (g + 1) s =
        oneBorder (lastBorder n g (K - C) 0) (g + 1) 0 +
          oneBorder (lastBorder n g C s) (g + 1) s := by
      ext i j
      simp only [oneBorder, lastBorder, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply,
        ite_self, add_zero]
      split_ifs <;> ring
    have h := aeval_intervalPfaffian_mono (n + 2)
      (a := fun J => alpha (n + 2) (oneBorder (lastBorder n g C s) (g + 1) s) J)
      (b := fun J => alpha (n + 2) (oneBorder (lastBorder n g K s) (g + 1) s) J)
      (fun J => hBC J.val J.property) (fun J => by
        have := hBD J.val J.property
        simp only [hsum, alpha_add]
        exact le_add_of_nonneg_left this)
    rw [← interval_decomposition_pfaffian, ← interval_decomposition_pfaffian,
      pfaffian_twoStep hg, pfaffian_twoStep hg] at h
    exact le_of_mul_le_mul_left h (pow_pos hs 2)
  rw [← hconst]
  exact le_of_tendsto_of_tendsto
    ((continuous_twoStepQuot n g C).continuousWithinAt (s := Set.Ioi 0) (x := 0))
    ((continuous_twoStepQuot n g K).continuousWithinAt (s := Set.Ioi 0) (x := 0))
    (eventually_mem_nhdsWithin.mono hmono)

/-- Expansion of the doubly bordered Pfaffian `[[0,0,xᵀ],[0,0,Lᵀ],[-x,-L,K]]` along the row
of `x`. -/
theorem pfaffian_doubleBorder_eq_sum (n : ℕ) (K : Matrix ℕ ℕ ℝ) (x : ℕ → ℝ) :
    pfaffian (Icc 0 (n + 1)) (doubleBorder x (fun _ => 1) K) =
      ∑ t ∈ Icc 1 n, (-1) ^ t * x t *
        ∑ j ∈ (Icc 1 n).erase t, (-1) ^ #{y ∈ (Icc 1 n).erase t | y < j} *
          pfaffian (((Icc 1 n).erase t).erase j) K := by
  have hins : Icc 0 (n + 1) = insert 0 (Icc 1 (n + 1)) := by
    ext y
    simp only [mem_insert, mem_Icc]
    omega
  have hins1 : Icc 1 (n + 1) = insert 1 ((Icc 1 n).image (· + 1)) := by
    rw [image_add_right_Icc]
    ext y
    simp only [mem_insert, mem_Icc]
    omega
  have h01 : doubleBorder x (fun _ => (1 : ℝ)) K 0 1 = 0 := by simp [doubleBorder]
  rw [hins, pfaffian_insert_of_forall_lt (fun y hy => by simp only [mem_Icc] at hy; omega)]
  conv_lhs => arg 1; rw [hins1]
  rw [sum_insert (by simp), h01, mul_zero, zero_mul, zero_add,
    sum_image fun a _ b _ hab => by simpa using hab]
  refine sum_congr rfl fun t ht => ?_
  have ht' := mem_Icc.1 ht
  have hrank : #{y ∈ Icc 1 (n + 1) | y < t + 1} = t := by
    rw [show {y ∈ Icc 1 (n + 1) | y < t + 1} = Icc 1 t by
      ext y; simp only [mem_filter, mem_Icc]; omega, Nat.card_Icc, Nat.add_sub_cancel]
  have hentry : doubleBorder x (fun _ => (1 : ℝ)) K 0 (t + 1) = x t := by
    have : ¬t + 1 ≤ 1 := by omega
    simp [doubleBorder, this]
  have hset : (Icc 1 (n + 1)).erase (t + 1) =
      (insert 0 ((Icc 1 n).erase t)).image (· + 1) := by
    ext y
    simp only [mem_erase, mem_Icc, mem_image, mem_insert]
    constructor
    · intro hy
      exact ⟨y - 1, by omega, by omega⟩
    · rintro ⟨z, hz, rfl⟩
      omega
  have hsub : pfaffian ((Icc 1 (n + 1)).erase (t + 1)) (doubleBorder x (fun _ => 1) K) =
      pfaffian (insert 0 ((Icc 1 n).erase t)) (singleBorder (fun _ => 1) K) := by
    rw [hset, pfaffian_image_strictMono (ψ := (· + 1)) fun a b h => Nat.succ_lt_succ h]
    refine pfaffian_congr fun a _ b _ hab => ?_
    have hb0 : b ≠ 0 := by omega
    have hb1 : ¬b + 1 ≤ 1 := by omega
    by_cases ha : a = 0
    · simp [doubleBorder, singleBorder, ha, hb0]
    · simp [doubleBorder, singleBorder, ha, hb0]
  refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg _ hrank) hentry) hsub).trans ?_
  rw [pfaffian_insert_of_forall_lt (fun y hy => by
    simp only [mem_erase, mem_Icc] at hy; omega)]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have hj0 : j ≠ 0 := by
    simp only [mem_erase, mem_Icc] at hj
    omega
  have h0j : singleBorder (fun _ => (1 : ℝ)) K 0 j = 1 := by simp [singleBorder, hj0]
  rw [h0j, mul_one]
  congr 1
  refine pfaffian_congr fun a ha b hb _ => ?_
  simp only [mem_erase, mem_Icc] at ha hb
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  simp [singleBorder, ha0, hb0]

/-- **Doubly bordered Pfaffian.** For even `n = 2m ≥ 2`, `K ∈ 𝒜_n` and `x_1 < ⋯ < x_n`, with
`L = (1, …, 1)`: `Pf [[0, 0, xᵀ], [0, 0, Lᵀ], [-x, -L, K]] ≥
K(1, n)^(m-1) ∑_{k=1}^{m} (x_{2k} - x_{2k-1})`. -/
theorem additive_double_border_bound (n : ℕ) (hn : Even n) (h2 : 2 ≤ n) (K : Matrix ℕ ℕ ℝ)
    (hK : K ∈ additiveClass n) (x : ℕ → ℝ) (hx : StrictMonoOn x (Set.Icc 1 n)) :
    pfaffian (Icc 0 (n + 1)) (doubleBorder x (fun _ => 1) K) ≥
      K 1 n ^ (n / 2 - 1) * ∑ k ∈ Icc 1 (n / 2), (x (2 * k) - x (2 * k - 1)) := by
  set P : ℕ → ℝ := fun t => ∑ j ∈ (Icc 1 n).erase t,
    (-1) ^ #{y ∈ (Icc 1 n).erase t | y < j} * pfaffian (((Icc 1 n).erase t).erase j) K with hP
  -- With the border `L` twice the Pfaffian vanishes.
  have hzero : ∑ t ∈ Icc 1 n, (-1 : ℝ) ^ (t + 1) * P t = 0 :=
    sum_sum_pfaffian_sdiff_eq_zero n n le_rfl K
  have hzero' : ∑ t ∈ Icc 1 n, (-1 : ℝ) ^ t * P t = 0 := by
    rw [← neg_eq_zero, ← sum_neg_distrib, ← hzero]
    refine sum_congr rfl fun t _ => ?_
    rw [pow_succ]
    ring
  -- The `g`-th layer.
  have hlayer : ∀ g ∈ Ico 1 n,
      K 1 n ^ (n / 2 - 1) * (if Odd g then 1 else 0) ≤ ∑ t ∈ Ioc g n, (-1) ^ t * P t := by
    intro g hg
    rw [mem_Ico] at hg
    refine (le_twoStepQuot_zero hn h2 hg.2 hK).trans_eq ?_
    have hsplit : ∑ t ∈ Ioc g n, (-1 : ℝ) ^ t * P t = ∑ t ∈ Icc 1 g, (-1) ^ (t + 1) * P t := by
      have h := sum_Ioc_consecutive (fun t => (-1 : ℝ) ^ t * P t) (Nat.zero_le g) hg.2.le
      rw [show Ioc 0 g = Icc 1 g by ext y; simp only [mem_Ioc, mem_Icc]; omega,
        show Ioc 0 n = Icc 1 n by ext y; simp only [mem_Ioc, mem_Icc]; omega, hzero'] at h
      rw [eq_neg_of_add_eq_zero_right h, ← sum_neg_distrib]
      refine sum_congr rfl fun t _ => ?_
      rw [pow_succ]
      ring
    have hPsplit : ∀ t ∈ Icc 1 g, P t =
        (∑ j ∈ (Icc 1 g).erase t, (-1) ^ #{y ∈ (Icc 1 n).erase t | y < j} *
          pfaffian (((Icc 1 n).erase t).erase j) K) +
        ∑ j ∈ Ioc g n, (-1) ^ #{y ∈ (Icc 1 n).erase t | y < j} *
          pfaffian (((Icc 1 n).erase t).erase j) K := by
      intro t ht
      rw [mem_Icc] at ht
      have hunion : (Icc 1 n).erase t = (Icc 1 g).erase t ∪ Ioc g n := by
        ext y
        simp only [mem_union, mem_erase, mem_Icc, mem_Ioc]
        omega
      have hdisj : Disjoint ((Icc 1 g).erase t) (Ioc g n) := by
        refine disjoint_left.2 fun y hy hy' => ?_
        simp only [mem_erase, mem_Icc, mem_Ioc] at hy hy'
        omega
      simp only [hP]
      conv_lhs => arg 1; rw [hunion]
      rw [sum_union hdisj]
    have hmul : ∀ t ∈ Icc 1 g, (-1 : ℝ) ^ (t + 1) * P t =
        (-1) ^ (t + 1) * (∑ j ∈ (Icc 1 g).erase t, (-1) ^ #{y ∈ (Icc 1 n).erase t | y < j} *
          pfaffian (((Icc 1 n).erase t).erase j) K) +
        (-1) ^ (t + 1) * ∑ j ∈ Ioc g n, (-1) ^ #{y ∈ (Icc 1 n).erase t | y < j} *
          pfaffian (((Icc 1 n).erase t).erase j) K := fun t ht => by rw [hPsplit t ht, mul_add]
    rw [twoStepQuot_zero hg.2, hsplit]
    symm
    rw [sum_congr rfl hmul, sum_add_distrib,
      sum_sum_pfaffian_sdiff_eq_zero n g hg.2.le K, zero_add]
  -- Sum the layers: `x_t = x_1 + ∑_{g < t} (x_{g+1} - x_g)`.
  have hPf : pfaffian (Icc 0 (n + 1)) (doubleBorder x (fun _ => 1) K) =
      ∑ g ∈ Ico 1 n, (x (g + 1) - x g) * ∑ t ∈ Ioc g n, (-1) ^ t * P t := by
    have h1 : pfaffian (Icc 0 (n + 1)) (doubleBorder x (fun _ => 1) K) =
        ∑ t ∈ Icc 1 n, ∑ g ∈ Ico 1 t, (x (g + 1) - x g) * ((-1) ^ t * P t) := by
      have h0 : ∑ t ∈ Icc 1 n, x 1 * ((-1 : ℝ) ^ t * P t) = 0 := by
        rw [← mul_sum, hzero', mul_zero]
      rw [pfaffian_doubleBorder_eq_sum, ← sub_zero (∑ t ∈ Icc 1 n, _), ← h0,
        ← sum_sub_distrib]
      refine sum_congr rfl fun t ht => ?_
      rw [← sum_mul, sum_Ico_sub x (mem_Icc.1 ht).1]
      ring
    rw [h1, sum_comm' (t' := Ico 1 n) (s' := fun g => Ioc g n) fun t g => by
      simp only [mem_Icc, mem_Ico, mem_Ioc]; omega]
    exact sum_congr rfl fun g _ => (mul_sum _ _ _).symm
  -- The odd layers.
  have hodd : ∑ g ∈ Ico 1 n, (x (g + 1) - x g) * (if Odd g then (1 : ℝ) else 0) =
      ∑ k ∈ Icc 1 (n / 2), (x (2 * k) - x (2 * k - 1)) := by
    obtain ⟨m, hm⟩ := hn
    simp only [mul_ite, mul_one, mul_zero]
    rw [← sum_filter]
    have himg : {g ∈ Ico 1 n | Odd g} = (Icc 1 (n / 2)).image fun k => 2 * k - 1 := by
      ext g
      simp only [mem_filter, mem_Ico, mem_image, mem_Icc, Nat.odd_iff]
      constructor
      · intro h
        exact ⟨(g + 1) / 2, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩
        omega
    rw [himg, sum_image fun a ha b hb hab => by
      simp only [coe_Icc, Set.mem_Icc] at ha hb
      omega]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_Icc] at hk
    rw [show 2 * k - 1 + 1 = 2 * k by omega]
  rw [ge_iff_le, hPf, ← hodd, mul_sum]
  refine sum_le_sum fun g hg => ?_
  have hg' := mem_Ico.1 hg
  have hd : 0 ≤ x (g + 1) - x g :=
    sub_nonneg.2 (hx ⟨hg'.1, by omega⟩ ⟨by omega, by omega⟩ (by omega)).le
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hlayer g hg) hd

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
  have hadd := (convex_kernel_additive f (fun t ht => (hpos t ht).le) hanti hconv n x hx).1
  refine ⟨additive_double_border_bound n hn h2 _ hadd x hx, ?_⟩
  have hlt : x 1 < x n := hx ⟨le_rfl, by omega⟩ ⟨by omega, le_rfl⟩ (by omega)
  refine mul_pos (pow_pos (hpos _ (sub_pos.2 hlt)) _) (sum_pos (fun k hk => ?_) ?_)
  · simp only [mem_Icc] at hk
    exact sub_pos.2 (hx ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega))
  · exact nonempty_Icc.2 (by omega)
