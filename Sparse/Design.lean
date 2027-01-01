module

public import Mathlib

/-!
# Supports in which pairs are rare

There are `m (16 m + 1)` sets of size `k` such that every index lies in many of them, and every
two indices lie together in clearly fewer of them.
-/

@[expose] public section

namespace SparseDictionary

open Finset

variable {m : ℕ} [NeZero m]

/-- The number of ordered pairs in `Q` with difference `δ`. -/
def pairCount (Q : Finset (Fin m)) (δ : Fin m) : ℕ := (Q.filter fun x ↦ x + δ ∈ Q).card

omit [NeZero m] in
theorem pairCount_le (Q : Finset (Fin m)) (δ : Fin m) : pairCount Q δ ≤ Q.card :=
  card_filter_le _ _

/-- On average a nonzero difference occurs at most `k / 2` times in a set of size `k`. -/
theorem sum_pairCount_le {k : ℕ} (hk : 2 ≤ k) (hm : 2 * k ≤ m) {δ : Fin m} (hδ : δ ≠ 0) :
    2 * ∑ Q ∈ powersetCard k (univ : Finset (Fin m)), pairCount Q δ ≤
      k * (powersetCard k (univ : Finset (Fin m))).card := by
  have h1 : ∑ Q ∈ powersetCard k (univ : Finset (Fin m)), pairCount Q δ =
      m * (m - 2).choose (k - 2) := by
    have h : ∀ x : Fin m, ((powersetCard k (univ : Finset (Fin m))).filter
        fun Q ↦ x ∈ Q ∧ x + δ ∈ Q).card = (m - 2).choose (k - 2) := by
      intro x
      have hx : x ≠ x + δ := fun h ↦ hδ (left_eq_add.1 h)
      have := card_filter_powersetCard_subset {x, x + δ} (univ : Finset (Fin m)) k
        (subset_univ _) (by rw [card_pair hx]; exact hk)
      rw [card_pair hx, card_univ, Fintype.card_fin] at this
      rw [← this]
      congr 1; ext Q; simp [insert_subset_iff]
    simp_rw [pairCount, card_eq_sum_ones, sum_filter]
    have : ∀ Q : Finset (Fin m), (∑ x ∈ Q, if x + δ ∈ Q then 1 else 0) =
        ∑ x : Fin m, if x ∈ Q ∧ x + δ ∈ Q then 1 else 0 := by
      intro Q
      rw [← sum_filter, ← sum_filter]
      congr 1; ext x; simp
    simp_rw [this]
    rw [sum_comm]
    simp_rw [← sum_filter, ← card_eq_sum_ones, h]
    simp
  rw [h1, card_powersetCard, card_univ, Fintype.card_fin]
  have h2 := Nat.add_one_mul_choose_eq (m - 1) (k - 1)
  have h3 := Nat.add_one_mul_choose_eq (m - 2) (k - 2)
  have e1 : m - 1 + 1 = m := by omega
  have e2 : k - 1 + 1 = k := by omega
  have e3 : m - 2 + 1 = m - 1 := by omega
  have e4 : k - 2 + 1 = k - 1 := by omega
  rw [e1, e2] at h2
  rw [e3, e4] at h3
  have hm1 : 0 < m - 1 := by omega
  refine Nat.le_of_mul_le_mul_left ?_ hm1
  calc (m - 1) * (2 * (m * (m - 2).choose (k - 2)))
      = 2 * m * ((m - 1) * (m - 2).choose (k - 2)) := by ring
    _ = 2 * (k - 1) * (m * (m - 1).choose (k - 1)) := by rw [h3]; ring
    _ = 2 * (k - 1) * (m.choose k * k) := by rw [h2]
    _ ≤ (m - 1) * (m.choose k * k) := Nat.mul_le_mul_right _ (by omega)
    _ = (m - 1) * (k * m.choose k) := by ring

/-- We choose sets one after another so that no difference occurs too often. -/
theorem exists_sets {k : ℕ} (hk : 2 ≤ k) (hm : 2 * k ≤ m) (t : ℕ) :
    ∃ Q : Fin t → Finset (Fin m), (∀ s, (Q s).card = k) ∧
      ∑ δ ∈ (univ : Finset (Fin m)).erase 0,
        (max 0 (∑ s, ((pairCount (Q s) δ : ℝ) - k / 2))) ^ 2 ≤ t * (m * (k : ℝ) ^ 2 / 4) := by
  induction t with
  | zero => exact ⟨fun s ↦ s.elim0, fun s ↦ s.elim0, by simp⟩
  | succ t ih =>
    obtain ⟨Q, hQ, hsum⟩ := ih
    set z : Fin m → ℝ := fun δ ↦ max 0 (∑ s, ((pairCount (Q s) δ : ℝ) - k / 2)) with hz
    set F := powersetCard k (univ : Finset (Fin m)) with hF
    have hFne : F.Nonempty := powersetCard_nonempty.2 (by simp; omega)
    obtain ⟨R, hRF, hR⟩ : ∃ R ∈ F, ∑ δ ∈ (univ : Finset (Fin m)).erase 0,
        z δ * ((pairCount R δ : ℝ) - k / 2) ≤ 0 := by
      refine exists_le_of_sum_le hFne ?_ |>.imp fun R h ↦ h
      rw [sum_comm, sum_const_zero]
      refine sum_nonpos fun δ hδ ↦ ?_
      rw [← mul_sum]
      refine mul_nonpos_of_nonneg_of_nonpos (le_max_left _ _) ?_
      have := sum_pairCount_le hk hm (ne_of_mem_erase hδ)
      have h' : (2 : ℝ) * ∑ R ∈ F, (pairCount R δ : ℝ) ≤ k * F.card := by exact_mod_cast this
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
      linarith
    have hRk : R.card = k := (mem_powersetCard.1 hRF).2
    refine ⟨Fin.snoc Q R, fun s ↦ ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun s ↦ ?_) s
      · simpa using hRk
      · simpa using hQ s
    have hterm : ∀ δ : Fin m,
        (max 0 (∑ s, ((pairCount (Fin.snoc (α := fun _ ↦ Finset (Fin m)) Q R s) δ : ℝ) - k / 2)))
          ^ 2 ≤ z δ ^ 2 + 2 * (z δ * ((pairCount R δ : ℝ) - k / 2)) + (k : ℝ) ^ 2 / 4 := by
      intro δ
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      have h0 : (pairCount R δ : ℝ) ≤ k := by exact_mod_cast hRk ▸ pairCount_le R δ
      have h0' : (0 : ℝ) ≤ pairCount R δ := Nat.cast_nonneg _
      have hzle : ∑ s, ((pairCount (Q s) δ : ℝ) - k / 2) ≤ z δ := le_max_right _ _
      set y : ℝ := (pairCount R δ : ℝ) - k / 2 with hy
      have hy2 : y ^ 2 ≤ (k : ℝ) ^ 2 / 4 := by nlinarith
      have h1 : (max 0 (∑ s, ((pairCount (Q s) δ : ℝ) - k / 2) + y)) ^ 2 ≤ (z δ + y) ^ 2 := by
        rcases le_total (∑ s, ((pairCount (Q s) δ : ℝ) - k / 2) + y) 0 with h | h
        · rw [max_eq_left h]; simpa using sq_nonneg _
        · rw [max_eq_right h]; exact pow_le_pow_left₀ h (by linarith) 2
      nlinarith
    calc _ ≤ ∑ δ ∈ (univ : Finset (Fin m)).erase 0,
          (z δ ^ 2 + 2 * (z δ * ((pairCount R δ : ℝ) - k / 2)) + (k : ℝ) ^ 2 / 4) :=
          sum_le_sum fun δ _ ↦ hterm δ
      _ = ∑ δ ∈ (univ : Finset (Fin m)).erase 0, z δ ^ 2 +
          2 * ∑ δ ∈ (univ : Finset (Fin m)).erase 0, z δ * ((pairCount R δ : ℝ) - k / 2) +
          ((univ : Finset (Fin m)).erase 0).card * ((k : ℝ) ^ 2 / 4) := by
          rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      _ ≤ t * (m * (k : ℝ) ^ 2 / 4) + 2 * 0 + m * ((k : ℝ) ^ 2 / 4) := by
          gcongr
          exact_mod_cast (card_erase_le).trans (by simp)
      _ = _ := by push_cast; ring

/-- Supports of size `k`, indexed by a shift and one of `t` sets. -/
theorem exists_supports {k t : ℕ} (hk : 2 ≤ k) (hm : 2 * k ≤ m) (ht : 16 * m < t) :
    ∃ S : Fin t × Fin m → Finset (Fin m), (∀ j, (S j).card = k) ∧
      (∀ i, (univ.filter fun j ↦ i ∈ S j).card = t * k) ∧
      ∀ i i', i ≠ i' → 4 * (univ.filter fun j ↦ i ∈ S j ∧ i' ∈ S j).card ≤ 3 * (t * k) := by
  obtain ⟨Q, hQ, hsum⟩ := exists_sets hk hm t
  refine ⟨fun j ↦ univ.filter fun i ↦ i - j.2 ∈ Q j.1, fun j ↦ ?_, fun i ↦ ?_, fun i i' hne ↦ ?_⟩
  · rw [← hQ j.1]
    exact card_bij (fun i _ ↦ i - j.2) (by simp) (by simp) fun b hb ↦ ⟨b + j.2, by simpa using hb⟩
  · have : (univ.filter fun j : Fin t × Fin m ↦ i ∈ univ.filter fun i ↦ i - j.2 ∈ Q j.1).card =
        ∑ s, (Q s).card := by
      rw [← card_sigma]
      refine card_bij (fun j _ ↦ ⟨j.1, i - j.2⟩) (by simp) (by simp [Prod.ext_iff]) ?_
      rintro ⟨s, x⟩ hx
      exact ⟨(s, i - x), by simpa using hx, by simp⟩
    rw [this]; simp [hQ]
  · set δ := i' - i with hδ
    have hδ0 : δ ≠ 0 := sub_ne_zero.2 hne.symm
    have hcard : (univ.filter fun j : Fin t × Fin m ↦
        i ∈ (univ.filter fun i ↦ i - j.2 ∈ Q j.1) ∧ i' ∈ univ.filter fun i ↦ i - j.2 ∈ Q j.1).card =
        ∑ s, pairCount (Q s) δ := by
      simp_rw [pairCount]
      rw [← card_sigma]
      refine card_bij (fun j _ ↦ ⟨j.1, i - j.2⟩) ?_ (by simp [Prod.ext_iff]) ?_
      · intro j hj
        have : i - j.2 + δ = i' - j.2 := by rw [hδ]; abel
        simpa [this] using hj
      · rintro ⟨s, x⟩ hx
        refine ⟨(s, i - x), ?_, by simp⟩
        have : i' - (i - x) = x + δ := by rw [hδ]; abel
        simpa [this] using hx
    rw [hcard]
    have h1 := (single_le_sum (f := fun δ ↦
      (max 0 (∑ s, ((pairCount (Q s) δ : ℝ) - k / 2))) ^ 2) (fun _ _ ↦ sq_nonneg _)
      (mem_erase.2 ⟨hδ0, mem_univ δ⟩)).trans hsum
    by_contra hcon
    push Not at hcon
    have hcon' : (3 : ℝ) * (t * k) < 4 * ∑ s, (pairCount (Q s) δ : ℝ) := by exact_mod_cast hcon
    have h2 : (t * k / 4 : ℝ) < ∑ s, ((pairCount (Q s) δ : ℝ) - k / 2) := by
      rw [sum_sub_distrib]; simp; linarith
    have h3 : (t * k / 4 : ℝ) ^ 2 < t * (m * (k : ℝ) ^ 2 / 4) :=
      (pow_lt_pow_left₀ (h2.trans_le (le_max_right 0 _)) (by positivity) two_ne_zero).trans_le h1
    have ht' : (16 * m : ℝ) < t := by exact_mod_cast ht
    have hk' : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have ht0 : (0 : ℝ) < t := lt_of_le_of_lt (by positivity) ht'
    have : (t : ℝ) * (16 * m) * k ^ 2 < t * t * k ^ 2 := by gcongr
    nlinarith

end SparseDictionary
