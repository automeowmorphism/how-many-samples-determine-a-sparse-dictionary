module

public import Mathlib

/-!
# Averages over sets of a fixed size

We replace random choices by sums over all sets of size `k`.
-/

@[expose] public section

namespace SparseDictionary

open Finset

/-- A given set of size `c` lies in at most a `(k / n) ^ c` part of the sets of size `k`. -/
theorem pow_mul_choose_le {n k c : ℕ} (hc : c ≤ k) (hk : k ≤ n) :
    n ^ c * (n - c).choose (k - c) ≤ k ^ c * n.choose k := by
  induction c with
  | zero => simp
  | succ c ih =>
    have h1 := Nat.add_one_mul_choose_eq (n - (c + 1)) (k - (c + 1))
    rw [show n - (c + 1) + 1 = n - c by omega, show k - (c + 1) + 1 = k - c by omega] at h1
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < n - c by omega)
    have h2 : n * (k - c) ≤ k * (n - c) := by
      rw [Nat.mul_sub, Nat.mul_sub, mul_comm k n]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hk) _
    calc (n - c) * (n ^ (c + 1) * (n - (c + 1)).choose (k - (c + 1)))
        = n ^ (c + 1) * ((n - c) * (n - (c + 1)).choose (k - (c + 1))) := by ring
      _ = n * (k - c) * (n ^ c * (n - c).choose (k - c)) := by rw [h1]; ring
      _ ≤ k * (n - c) * (k ^ c * n.choose k) := Nat.mul_le_mul h2 (ih (by omega))
      _ = (n - c) * (k ^ (c + 1) * n.choose k) := by ring

theorem card_filter_subset_le {n k : ℕ} (hk : k ≤ n) {p : ℝ} (hp : (k : ℝ) ≤ p * n)
    (hn : 0 < n) (C : Finset (Fin n)) :
    (((powersetCard k (univ : Finset (Fin n))).filter (C ⊆ ·)).card : ℝ) ≤
      p ^ C.card * n.choose k := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp0 : 0 ≤ p := by
    by_contra h
    have : p * n < 0 := mul_neg_of_neg_of_pos (not_le.1 h) hn'
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  by_cases hC : C.card ≤ k
  · rw [card_filter_powersetCard_subset C _ k (subset_univ _) hC, card_univ, Fintype.card_fin]
    have h1 : (n : ℝ) ^ C.card * (n - C.card).choose (k - C.card) ≤ k ^ C.card * n.choose k := by
      exact_mod_cast pow_mul_choose_le hC hk
    have h2 : (k : ℝ) ^ C.card ≤ (p * n) ^ C.card := pow_le_pow_left₀ (Nat.cast_nonneg _) hp _
    refine le_of_mul_le_mul_left ?_ (pow_pos hn' C.card)
    calc _ ≤ (k : ℝ) ^ C.card * n.choose k := h1
      _ ≤ (p * n) ^ C.card * n.choose k := by gcongr
      _ = _ := by rw [mul_pow]; ring
  · rw [filter_false_of_mem fun S hS h ↦ hC ((card_le_card h).trans (mem_powersetCard.1 hS).2.le)]
    simp only [card_empty, Nat.cast_zero]
    positivity

/-- The average of `θ ^ |U \ S|`. -/
theorem sum_pow_card_sdiff_le {n k : ℕ} (hk : k ≤ n) {p : ℝ} (hp : (k : ℝ) ≤ p * n)
    (hn : 0 < n) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (U : Finset (Fin n)) :
    ∑ S ∈ powersetCard k (univ : Finset (Fin n)), θ ^ (U \ S).card ≤
      ((1 - θ) * p + θ) ^ U.card * n.choose k := by
  have h : ∀ S : Finset (Fin n), θ ^ (U \ S).card =
      ∑ C ∈ U.powerset, if C ⊆ S then (1 - θ) ^ C.card * θ ^ (U.card - C.card) else 0 := by
    intro S
    have h2 := prod_add (fun u ↦ if u ∈ S then 1 - θ else 0) (fun _ ↦ θ) U
    have h3 : ∏ u ∈ U, ((if u ∈ S then 1 - θ else 0) + θ) = θ ^ (U \ S).card := by
      rw [← prod_filter_mul_prod_filter_not U (· ∈ S),
        prod_congr rfl (g := fun _ ↦ (1 : ℝ)) fun u hu ↦ by simp [(mem_filter.1 hu).2],
        prod_congr (s₂ := U.filter (· ∉ S)) rfl (g := fun _ ↦ θ) fun u hu ↦ by
          simp [(mem_filter.1 hu).2]]
      rw [prod_const_one, one_mul, prod_const, ← sdiff_eq_filter]
    rw [← h3, h2]
    refine sum_congr rfl fun C hC ↦ ?_
    rw [prod_const, card_sdiff_of_subset (mem_powerset.1 hC)]
    split_ifs with hCS
    · rw [prod_congr rfl fun u hu ↦ by rw [ite_eq_left (hCS hu)], prod_const]
    · obtain ⟨u, hu, huS⟩ := not_subset.1 hCS
      rw [prod_eq_zero hu (by rw [ite_eq_right huS]), zero_mul]
  simp_rw [h]
  rw [sum_comm]
  calc _ ≤ ∑ C ∈ U.powerset, (1 - θ) ^ C.card * θ ^ (U.card - C.card) *
        (p ^ C.card * n.choose k) := by
        refine sum_le_sum fun C _ ↦ ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left (card_filter_subset_le hk hp hn C)
          (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg h0 _))
    _ = (∑ C ∈ U.powerset, ((1 - θ) * p) ^ C.card * θ ^ (U.card - C.card)) * n.choose k := by
        rw [sum_mul]
        exact sum_congr rfl fun C _ ↦ by rw [mul_pow]; ring
    _ = _ := by rw [sum_pow_mul_eq_add_pow]

end SparseDictionary
