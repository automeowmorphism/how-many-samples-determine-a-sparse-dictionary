module

public import Sparse.Average

/-!
# Placing the blocks

We choose blocks of size `b` such that no pair lies in many blocks and every small set meets many
blocks.
-/

@[expose] public section

namespace SparseDictionary

open Finset Real

/-- Few sets of size `b` miss a given set of size `u`. -/
theorem card_disjoint_le {m b : ℕ} (hm : 0 < m) (R : Finset (Fin m)) (hR : R.card + b ≤ m) :
    (((powersetCard b (univ : Finset (Fin m))).filter (Disjoint R ·)).card : ℝ) *
      (1 + R.card * b / m) ≤ m.choose b := by
  classical
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : (powersetCard b (univ : Finset (Fin m))).filter (Disjoint R ·) = powersetCard b Rᶜ := by
    ext S
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
    rw [and_comm, ← subset_compl_iff_disjoint_left]
  rw [h1, card_powersetCard, card_compl, Fintype.card_fin]
  set u := R.card
  have h2 := pow_mul_choose_le (n := m) (k := m - b) (c := u) (by omega) (by omega)
  rw [Nat.choose_symm (by omega : b ≤ m), show (m - u).choose (m - b - u) = (m - u).choose b by
    rw [← Nat.choose_symm (by omega : b ≤ m - u)]; congr 1; omega] at h2
  have h3 : (m : ℝ) ^ u * (m - u).choose b ≤ (m - b) ^ u * m.choose b := by
    have : ((m - b : ℕ) : ℝ) = m - b := Nat.cast_sub (by omega)
    rw [← this]; exact_mod_cast h2
  have hbm : (b : ℝ) / m ≤ 1 := by
    rw [div_le_one hm']; exact_mod_cast (by omega : b ≤ m)
  have hb0 : (0 : ℝ) ≤ b / m := by positivity
  have h4 : ((m - u).choose b : ℝ) ≤ (1 - b / m) ^ u * m.choose b := by
    refine le_of_mul_le_mul_left ?_ (pow_pos hm' u)
    refine h3.trans (le_of_eq ?_)
    rw [← mul_assoc, ← mul_pow, mul_sub, mul_one, mul_div_cancel₀ _ hm'.ne']
  have h5 : (1 : ℝ) + u * b / m ≤ (1 + b / m) ^ u := by
    have := one_add_mul_le_pow (a := (b : ℝ) / m) (by linarith) u
    rwa [mul_div_assoc]
  have h6 : (1 - (b : ℝ) / m) ^ u * (1 + b / m) ^ u ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith)
  calc _ ≤ (1 - (b : ℝ) / m) ^ u * m.choose b * (1 + b / m) ^ u := by gcongr
    _ = (1 - (b : ℝ) / m) ^ u * (1 + b / m) ^ u * m.choose b := by ring
    _ ≤ 1 * m.choose b := by gcongr
    _ = _ := one_mul _

/-- The two failure probabilities add up to less than one. -/
theorem place_failure_lt_one {m : ℕ} (hm : 1 ≤ m) {L lam : ℝ} (hL : 4 * m ≤ L ^ 2) (hL0 : 0 < L)
    (hlam : 4096 * L ≤ lam) :
    (m : ℝ) ^ 2 * exp (-(3 / 64) * lam) + ((1 + exp (-(1 / 10) * lam)) ^ m - 1) < 1 := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (m : ℝ) ≤ exp (96 * L) / 16 := by
    have := quadratic_le_exp_of_nonneg (x := 96 * L) (by positivity)
    nlinarith
  have h2 : (m : ℝ) ^ 2 * exp (-(3 / 64) * lam) ≤ 1 / 256 := by
    calc (m : ℝ) ^ 2 * exp (-(3 / 64) * lam) ≤ (exp (96 * L) / 16) ^ 2 * exp (-(192 * L)) := by
          gcongr
          linarith
      _ = _ := by
          rw [div_pow, ← exp_natCast_mul, div_mul_eq_mul_div, ← exp_add]
          rw [show ((2 : ℕ) : ℝ) * (96 * L) + -(192 * L) = 0 by push_cast; ring, exp_zero]
          norm_num
  have h3 : (m : ℝ) * exp (-(1 / 10) * lam) ≤ 1 / 16 := by
    calc (m : ℝ) * exp (-(1 / 10) * lam) ≤ (exp (96 * L) / 16) * exp (-(96 * L)) := by
          gcongr
          linarith
      _ = _ := by
          rw [div_mul_eq_mul_div, ← exp_add, add_neg_cancel, exp_zero]
  have h4 : (1 + exp (-(1 / 10) * lam)) ^ m ≤ exp (1 / 16) := by
    calc _ ≤ exp (exp (-(1 / 10) * lam)) ^ m := by
          gcongr
          rw [add_comm]; exact add_one_le_exp _
      _ = exp (m * exp (-(1 / 10) * lam)) := (exp_natCast_mul _ _).symm
      _ ≤ _ := exp_le_exp.2 h3
  have h5 : exp (1 / 16 : ℝ) ≤ 3 / 2 := by
    have := exp_bound_div_one_sub_of_interval (x := 1 / 16) (by norm_num) (by norm_num)
    linarith
  linarith

/-- The blocks. Here `g b / m` is the average number of blocks that contain an element. -/
theorem exists_blocks {m b : ℕ} (hb : 1 ≤ b) (hbm : 128 * b ≤ m) {L : ℝ} (hL : 4 * m ≤ L ^ 2)
    (hL0 : 0 < L) (g : ℕ) (hg : 4096 * L ≤ g * b / m) :
    ∃ U : Fin g → Finset (Fin m), (∀ l, (U l).card = b) ∧
      (∀ i i', i ≠ i' →
        16 * ((univ.filter fun l ↦ i ∈ U l ∧ i' ∈ U l).card : ℝ) ≤ g * b / m) ∧
      ∀ R : Finset (Fin m), R.Nonempty → 32 * (R.card * b) ≤ m →
        g * b / m * R.card ≤ 2 * ((univ.filter fun l ↦ ¬ Disjoint R (U l)).card : ℝ) := by
  classical
  set lam : ℝ := g * b / m with hlam
  set F := powersetCard b (univ : Finset (Fin m)) with hF
  set W : ℝ := ((m.choose b : ℕ) : ℝ) with hW
  have hm0 : 0 < m := by omega
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
  have hW0 : 0 < W := Nat.cast_pos.2 (Nat.choose_pos (by omega))
  have hFc : (F.card : ℝ) = W := by rw [hF, card_powersetCard, card_univ, Fintype.card_fin]
  set Ω := Fintype.piFinset fun _ : Fin g ↦ F with hΩ
  have hΩc : (Ω.card : ℝ) = W ^ g := by
    rw [hΩ, Fintype.card_piFinset_const]; push_cast; rw [hFc]
  set 𝓟 := (univ : Finset (Fin m × Fin m)).filter fun p ↦ p.1 ≠ p.2 with h𝓟
  set 𝓡 := (univ : Finset (Finset (Fin m))).filter fun R ↦
    R.Nonempty ∧ 32 * (R.card * b) ≤ m with h𝓡
  set Φ1 : (Fin g → Finset (Fin m)) → ℝ := fun U ↦ ∑ p ∈ 𝓟,
    exp (-(1 / 16) * lam) * ∏ l, if p.1 ∈ U l ∧ p.2 ∈ U l then exp 1 else 1 with hΦ1
  set Φ2 : (Fin g → Finset (Fin m)) → ℝ := fun U ↦ ∑ R ∈ 𝓡,
    exp (1 / 2 * lam * R.card) * ∏ l, if Disjoint R (U l) then 1 else exp (-1) with hΦ2
  have he3 : exp 1 ≤ 3 := by linarith [exp_one_lt_d9]
  have he4 : exp (-1) ≤ 37 / 100 := by
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    linarith [exp_one_gt_d9]
  have avg1 : ∑ U ∈ Ω, Φ1 U ≤ (m : ℝ) ^ 2 * exp (-(3 / 64) * lam) * W ^ g := by
    rw [hΦ1, sum_comm]
    have : ∀ p ∈ 𝓟, ∑ U ∈ Ω, exp (-(1 / 16) * lam) *
        ∏ l, (if p.1 ∈ U l ∧ p.2 ∈ U l then exp 1 else 1) ≤ exp (-(3 / 64) * lam) * W ^ g := by
      intro p hp
      rw [← mul_sum, sum_prod_piFinset F fun _ S ↦ if p.1 ∈ S ∧ p.2 ∈ S then exp 1 else 1,
        prod_const, card_univ, Fintype.card_fin]
      have hp' : p.1 ≠ p.2 := (mem_filter.1 hp).2
      have h1 := card_filter_subset_le (k := b) (n := m) (p := b / m) (by omega)
        (by rw [div_mul_cancel₀ _ hm'.ne']) hm0 {p.1, p.2}
      rw [card_pair hp'] at h1
      simp only [insert_subset_iff, singleton_subset_iff] at h1
      have h2 : ∑ S ∈ F, (if p.1 ∈ S ∧ p.2 ∈ S then exp 1 else 1) ≤
          exp (b / m / 64) * W := by
        have h3 : ∀ S : Finset (Fin m), (if p.1 ∈ S ∧ p.2 ∈ S then exp 1 else 1) =
            1 + (exp 1 - 1) * if p.1 ∈ S ∧ p.2 ∈ S then 1 else 0 := fun S ↦ by
          split_ifs <;> ring
        simp_rw [h3]
        rw [sum_add_distrib, ← mul_sum, sum_boole, sum_const, nsmul_eq_mul, mul_one, hFc]
        have h4 : (b : ℝ) / m ≤ 1 / 128 := by
          rw [div_le_div_iff₀ hm' (by norm_num)]
          have : (128 * b : ℝ) ≤ m := by exact_mod_cast hbm
          linarith
        have h5 : (0 : ℝ) ≤ b / m := by positivity
        have h6 := add_one_le_exp ((b : ℝ) / m / 64)
        calc W + (exp 1 - 1) * _ ≤ W + 2 * (((b : ℝ) / m) ^ 2 * W) := by
              gcongr
              linarith
          _ = (1 + 2 * ((b : ℝ) / m) ^ 2) * W := by ring
          _ ≤ (1 + (b : ℝ) / m / 64) * W := by gcongr; nlinarith
          _ ≤ _ := by gcongr; linarith
      calc _ ≤ exp (-(1 / 16) * lam) * (exp (b / m / 64) * W) ^ g := by gcongr
        _ = _ := by
          rw [mul_pow, ← exp_natCast_mul, ← mul_assoc, ← exp_add]
          congr 2
          rw [hlam]; ring
    refine (sum_le_card_nsmul _ _ _ this).trans ?_
    rw [nsmul_eq_mul, mul_assoc]
    gcongr
    have : 𝓟.card ≤ m * m := (card_filter_le _ _).trans (by simp)
    rw [sq]; exact_mod_cast this
  have avg2 : ∑ U ∈ Ω, Φ2 U ≤ ((1 + exp (-(1 / 10) * lam)) ^ m - 1) * W ^ g := by
    rw [hΦ2, sum_comm]
    have : ∀ R ∈ 𝓡, ∑ U ∈ Ω, exp (1 / 2 * lam * R.card) *
        ∏ l, (if Disjoint R (U l) then 1 else exp (-1)) ≤
          exp (-(1 / 10) * lam) ^ R.card * W ^ g := by
      intro R hR
      obtain ⟨hRn, hRb⟩ := (mem_filter.1 hR).2
      rw [← mul_sum, sum_prod_piFinset F fun _ S ↦ if Disjoint R S then 1 else exp (-1),
        prod_const, card_univ, Fintype.card_fin]
      have hRb' : R.card * 1 ≤ R.card * b := Nat.mul_le_mul_left _ hb
      have h1 := card_disjoint_le (b := b) hm0 R (by omega)
      set y : ℝ := R.card * b / m with hy
      set D : ℝ := ((F.filter (Disjoint R ·)).card : ℝ) with hD
      have hy0 : 0 ≤ y := by positivity
      have hy1 : y ≤ 1 / 32 := by
        rw [hy, div_le_div_iff₀ hm' (by norm_num)]
        have : (32 * (R.card * b) : ℝ) ≤ m := by exact_mod_cast hRb
        linarith
      have h2 : ∑ S ∈ F, (if Disjoint R S then 1 else exp (-1)) ≤ exp (-(6 / 10) * y) * W := by
        have h3 : ∀ S : Finset (Fin m), (if Disjoint R S then 1 else exp (-1)) =
            exp (-1) + (1 - exp (-1)) * if Disjoint R S then 1 else 0 := fun S ↦ by
          split_ifs <;> ring
        simp_rw [h3]
        rw [sum_add_distrib, ← mul_sum, sum_boole, sum_const, nsmul_eq_mul, hFc]
        have h4 : D ≤ (1 - 32 / 33 * y) * W := by
          have h5 : 1 ≤ (1 - 32 / 33 * y) * (1 + y) := by nlinarith
          have hD0 : 0 ≤ D := Nat.cast_nonneg _
          calc D = D * 1 := (mul_one _).symm
            _ ≤ D * ((1 - 32 / 33 * y) * (1 + y)) := by gcongr
            _ = (1 - 32 / 33 * y) * (D * (1 + y)) := by ring
            _ ≤ _ := by gcongr; linarith
        have h6 := add_one_le_exp (-(6 / 10) * y)
        calc W * exp (-1) + (1 - exp (-1)) * D
            ≤ W * exp (-1) + (1 - exp (-1)) * ((1 - 32 / 33 * y) * W) := by
              gcongr
              linarith
          _ = (1 - (1 - exp (-1)) * (32 / 33 * y)) * W := by ring
          _ ≤ (-(6 / 10) * y + 1) * W := by
              gcongr
              nlinarith
          _ ≤ _ := by gcongr
      calc _ ≤ exp (1 / 2 * lam * R.card) * (exp (-(6 / 10) * y) * W) ^ g := by
            gcongr
        _ = _ := by
          rw [mul_pow, ← exp_natCast_mul, ← mul_assoc, ← exp_add, ← exp_natCast_mul]
          congr 2
          rw [hy, hlam]; ring
    refine (sum_le_sum this).trans ?_
    rw [← sum_mul]
    gcongr
    have h1 := sum_pow_mul_eq_add_pow (exp (-(1 / 10) * lam)) 1 (univ : Finset (Fin m))
    simp only [one_pow, mul_one, card_univ, Fintype.card_fin, powerset_univ] at h1
    rw [add_comm, ← h1, ← add_sum_erase _ _ (mem_univ ∅), card_empty, pow_zero, add_sub_cancel_left]
    refine sum_le_sum_of_subset_of_nonneg (fun R hR ↦ ?_) fun _ _ _ ↦ by positivity
    exact mem_erase.2 ⟨(mem_filter.1 hR).2.1.ne_empty, mem_univ _⟩
  obtain ⟨U, hUΩ, hU⟩ : ∃ U ∈ Ω, Φ1 U + Φ2 U < 1 := by
    refine exists_lt_of_sum_lt ?_ |>.imp fun S h ↦ h
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, hΩc]
    refine lt_of_le_of_lt (add_le_add avg1 avg2) ?_
    rw [← add_mul]
    exact mul_lt_of_lt_one_left (pow_pos hW0 _) (place_failure_lt_one hm0 hL hL0 hg)
  have hΦ1' : 0 ≤ Φ1 U := sum_nonneg fun p _ ↦ mul_nonneg (by positivity)
    (prod_nonneg fun l _ ↦ by split_ifs <;> positivity)
  have hΦ2' : 0 ≤ Φ2 U := sum_nonneg fun R _ ↦ mul_nonneg (by positivity)
    (prod_nonneg fun l _ ↦ by split_ifs <;> positivity)
  refine ⟨U, fun l ↦ (mem_powersetCard.1 (Fintype.mem_piFinset.1 hUΩ l)).2, fun i i' hii ↦ ?_,
    fun R hR hRb ↦ ?_⟩
  · by_contra hcon
    push Not at hcon
    have h1 : exp (-(1 / 16) * lam) * ∏ l, (if i ∈ U l ∧ i' ∈ U l then exp 1 else 1) ≤ Φ1 U :=
      single_le_sum (f := fun p : Fin m × Fin m ↦ exp (-(1 / 16) * lam) *
        ∏ l, if p.1 ∈ U l ∧ p.2 ∈ U l then exp 1 else 1) (fun p _ ↦ mul_nonneg (by positivity)
          (prod_nonneg fun l _ ↦ by split_ifs <;> positivity)) (a := (i, i')) (by simp [h𝓟, hii])
    rw [prod_ite, prod_const_one, mul_one, prod_const, ← exp_natCast_mul, ← exp_add] at h1
    have h2 := add_one_le_exp (-(1 / 16) * lam +
      (univ.filter fun l ↦ i ∈ U l ∧ i' ∈ U l).card * 1)
    linarith
  · by_contra hcon
    push Not at hcon
    have h1 : exp (1 / 2 * lam * R.card) * ∏ l, (if Disjoint R (U l) then 1 else exp (-1)) ≤ Φ2 U :=
      single_le_sum (f := fun R : Finset (Fin m) ↦ exp (1 / 2 * lam * R.card) *
        ∏ l, if Disjoint R (U l) then 1 else exp (-1)) (fun p _ ↦ mul_nonneg (by positivity)
          (prod_nonneg fun l _ ↦ by split_ifs <;> positivity)) (by simp [h𝓡, hR, hRb])
    rw [prod_ite, prod_const_one, one_mul, prod_const, ← exp_natCast_mul, ← exp_add] at h1
    have h2 := add_one_le_exp (1 / 2 * lam * R.card +
      (univ.filter fun l ↦ ¬ Disjoint R (U l)).card * -1)
    linarith

end SparseDictionary
