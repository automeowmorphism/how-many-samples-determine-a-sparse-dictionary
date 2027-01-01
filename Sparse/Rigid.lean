module

public import Sparse.Competitor

/-!
# Codes on cyclic intervals

The supports are the cyclic intervals of length `k` that start at `i` or end at `i`. At one special
point, the data to first order determine the dictionary up to the scale of its columns, even when
one code is left out.
-/

@[expose] public section

namespace SparseDictionary

open scoped Matrix

variable {n m k : ℕ}

/-- The cyclic interval of length `k` that starts at `i`. -/
def startingAt (k : ℕ) (i : Fin m) : Finset (Fin m) := Finset.univ.filter fun t ↦ (t - i).val < k

/-- The cyclic interval of length `k` that ends at `i`. -/
def endingAt (k : ℕ) (i : Fin m) : Finset (Fin m) := Finset.univ.filter fun t ↦ (i - t).val < k

/-- The support of each code. -/
def interval (k : ℕ) : Fin m ⊕ Fin m → Finset (Fin m) := Sum.elim (startingAt k) (endingAt k)

theorem mem_startingAt {i t : Fin m} : t ∈ startingAt k i ↔ (t - i).val < k := by simp [startingAt]

theorem mem_endingAt {i t : Fin m} : t ∈ endingAt k i ↔ (i - t).val < k := by simp [endingAt]

theorem val_sub_add (a b : Fin m) :
    (a - b).val + b.val = a.val ∨ (a - b).val + b.val = a.val + m := by
  have ha := a.2
  have hb := b.2
  rcases le_or_gt b a with h | h
  · rw [Fin.sub_val_of_le h]
    have : b.val ≤ a.val := h
    omega
  · rw [Fin.coe_sub_iff_lt.2 h]
    have : a.val < b.val := h
    omega

theorem card_endingAt (hm : k ≤ m) (i : Fin m) : (endingAt k i).card = k := by
  have : NeZero m := ⟨fun h ↦ (h ▸ i).elim0⟩
  have h : (endingAt k i).card = (Finset.univ.filter fun t : Fin m ↦ t.val < k).card := by
    refine Finset.card_nbij' (i - ·) (i - ·) ?_ ?_ ?_ ?_ <;> intro t ht <;>
      simp_all [endingAt]
  rw [h, Fin.card_filter_val_lt]
  omega

theorem card_startingAt (hm : k ≤ m) (i : Fin m) : (startingAt k i).card = k := by
  have : NeZero m := ⟨fun h ↦ (h ▸ i).elim0⟩
  have h : (startingAt k i).card = (Finset.univ.filter fun t : Fin m ↦ t.val < k).card := by
    refine Finset.card_nbij' (· - i) (· + i) ?_ ?_ ?_ ?_ <;> intro t ht <;>
      simp_all [startingAt]
  rw [h, Fin.card_filter_val_lt]
  omega

theorem card_interval (hm : k ≤ m) (h : Fin m ⊕ Fin m) : (interval k h).card = k := by
  rcases h with i | i
  · exact card_startingAt hm i
  · exact card_endingAt hm i

/-- Two different indices lie together in fewer than `k` of the intervals. -/
theorem card_pair_lt (hk : 1 ≤ k) (hm : 2 * k ≤ m) {i i' : Fin m} (hi : i ≠ i') :
    (Finset.univ.filter fun j ↦ i ∈ startingAt k j ∧ i' ∈ startingAt k j).card < k := by
  have : NeZero m := ⟨fun h ↦ (h ▸ i).elim0⟩
  conv_rhs => rw [← card_endingAt (by omega : k ≤ m) i]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun j hj ↦ ?_, fun heq ↦ ?_⟩)
  · simp only [Finset.mem_filter, mem_startingAt] at hj
    exact mem_endingAt.2 hj.2.1
  have h1 : ∀ j, (i - j).val < k → (i' - j).val < k := fun j hj ↦ by
    have : j ∈ endingAt k i := mem_endingAt.2 hj
    rw [← heq] at this
    simp only [Finset.mem_filter, mem_startingAt] at this
    exact this.2.2
  have hne : i.val ≠ i'.val := fun h ↦ hi (Fin.ext h)
  have h2 := h1 i (by simp; omega)
  have h3 := h1 (i - ⟨k - 1, by omega⟩) (by
    rw [sub_sub_cancel]; change k - 1 < k; omega)
  have h4 := val_sub_add i' i
  have h5 := val_sub_add i ⟨k - 1, by omega⟩
  have h6 := val_sub_add i' (i - ⟨k - 1, by omega⟩)
  have h7 := i.2
  have h8 := i'.2
  have h9 := (i - ⟨k - 1, by omega⟩ : Fin m).2
  simp only at h5
  omega

/-- A vector in the span of two sets of at most `2 k` columns lies in the span of the common
columns. -/
theorem SparkCondition.mem_span_inter {A : Matrix (Fin n) (Fin m) ℝ} (hA : SparkCondition k A)
    {P U : Finset (Fin m)} (hPU : (P ∪ U).card ≤ 2 * k) {y : Fin n → ℝ}
    (hP : y ∈ Submodule.span ℝ (A.col '' P)) (hU : y ∈ Submodule.span ℝ (A.col '' U)) :
    y ∈ Submodule.span ℝ (A.col '' (P ∩ U : Finset (Fin m))) := by
  classical
  rw [mem_span_col_iff] at *
  obtain ⟨u, hu, hu'⟩ := hP
  obtain ⟨v, hv, hv'⟩ := hU
  have h := hA.eq_zero (w := u - v) (P ∪ U) hPU (fun i hi ↦ by
    simp only [Finset.mem_union, not_or] at hi
    simp [hu i hi.1, hv i hi.2]) (by rw [Matrix.mulVec_sub, hu', hv', sub_self])
  have h' : u = v := sub_eq_zero.1 h
  refine ⟨u, fun i hi ↦ ?_, hu'⟩
  by_cases hiP : i ∈ P
  · exact h' ▸ hv i fun hiU ↦ hi (Finset.mem_inter.2 ⟨hiP, hiU⟩)
  · exact hu i hiP

/-- The special codes when the code on the interval starting at `i` is left out. -/
def special (i : Fin m) : Fin m ⊕ Fin m → Fin m → ℝ :=
  Sum.elim (fun j ↦ Pi.single j 1) fun j ↦ Pi.single j 1 + if j = i then 0 else Pi.single i 1

/-- The first-order data at the special point determine the columns up to scale. -/
theorem mem_span_singleton (hk : 1 ≤ k) (hm : 2 * k ≤ m) {A A' : Matrix (Fin n) (Fin m) ℝ}
    (hA : SparkCondition k A) (i : Fin m)
    (h : ∀ h ≠ Sum.inl i, ∑ t ∈ interval k h, special i h t • A'.col t ∈
      Submodule.span ℝ (A.col '' interval k h)) (j : Fin m) :
    A'.col j ∈ Submodule.span ℝ (A.col '' ({j} : Finset (Fin m))) := by
  classical
  have : NeZero m := ⟨fun h ↦ (h ▸ i).elim0⟩
  have hself : ∀ j : Fin m, j ∈ startingAt k j ∧ j ∈ endingAt k j := fun j ↦
    ⟨mem_startingAt.2 (by simp; omega), mem_endingAt.2 (by simp; omega)⟩
  have hmono : ∀ {P Q : Finset (Fin m)}, P ⊆ Q →
      Submodule.span ℝ (A.col '' P) ≤ Submodule.span ℝ (A.col '' Q) := fun hPQ ↦
    Submodule.span_mono (Set.image_mono (Finset.coe_subset.2 hPQ))
  have h1 : ∀ j ≠ i, A'.col j ∈ Submodule.span ℝ (A.col '' startingAt k j) := fun j hj ↦ by
    have := h (Sum.inl j) (by simpa using hj)
    simpa [special, interval, Pi.single_apply, ite_smul, (hself j).1] using this
  have h2 : ∀ j ≠ i, A'.col j + (if i ∈ endingAt k j then A'.col i else 0) ∈
      Submodule.span ℝ (A.col '' endingAt k j) := fun j hj ↦ by
    have := h (Sum.inr j) (by simp)
    simpa [special, interval, Pi.single_apply, ite_smul, (hself j).2, hj, add_smul,
      Finset.sum_add_distrib] using this
  have h3 : A'.col i ∈ Submodule.span ℝ (A.col '' endingAt k i) := by
    have := h (Sum.inr i) (by simp)
    simpa [special, interval, Pi.single_apply, ite_smul, (hself i).2] using this
  have hcard : ∀ j : Fin m, (startingAt k j ∪ endingAt k j).card + 1 ≤ 2 * k := fun j ↦ by
    have h := Finset.card_union_add_card_inter (startingAt k j) (endingAt k j)
    rw [card_startingAt (by omega), card_endingAt (by omega)] at h
    have := Finset.card_pos.2 ⟨j, Finset.mem_inter.2 (hself j)⟩
    omega
  -- the column `i`
  have h4 : ∀ s < k, A'.col i ∈ Submodule.span ℝ (A.col '' endingAt (k - s) i) := by
    intro s
    induction s with
    | zero => exact fun _ ↦ h3
    | succ s ih =>
      intro hs
      set j : Fin m := i + ⟨s + 1, by omega⟩ with hj
      have hji : j - i = ⟨s + 1, by omega⟩ := by rw [hj]; abel
      have hjv : (j - i).val = s + 1 := by rw [hji]
      have hjne : j ≠ i := fun h ↦ by simp [h] at hjv
      have hi : i ∈ endingAt k j := mem_endingAt.2 (by omega)
      have h5 : A'.col i ∈ Submodule.span ℝ (A.col '' (startingAt k j ∪ endingAt k j)) := by
        have h6 := h2 j hjne
        rw [ite_eq_left hi] at h6
        have h7 := Submodule.sub_mem _ (hmono Finset.subset_union_right h6)
          (hmono Finset.subset_union_left (h1 j hjne))
        rw [← Finset.coe_union]
        simpa using h7
      rw [← Finset.coe_union] at h5
      have hsub : ∀ t ∈ endingAt (k - s) i, t ∈ endingAt (k - (s + 1)) i ∨ (j - t).val = k := by
        intro t ht
        rw [mem_endingAt] at ht ⊢
        have a1 := val_sub_add i t
        have a2 := val_sub_add j t
        have a3 := val_sub_add j i
        have := i.2
        have := j.2
        have := t.2
        have := (j - t).2
        omega
      refine hmono ?_ (hA.mem_span_inter ?_ (ih (by omega)) h5)
      · intro t ht
        rw [Finset.mem_inter, Finset.mem_union, mem_startingAt, mem_endingAt (i := j)] at ht
        refine (hsub t ht.1).resolve_right fun h8 ↦ ?_
        have a1 := val_sub_add j t
        have a2 := val_sub_add t j
        have := j.2
        have := t.2
        omega
      · refine (Finset.card_le_card (t := insert (j - ⟨k, by omega⟩)
          (startingAt k j ∪ endingAt k j)) ?_).trans ((Finset.card_insert_le _ _).trans (hcard j))
        refine Finset.union_subset (fun t ht ↦ ?_) (Finset.subset_insert _ _)
        rcases hsub t ht with h8 | h8
        · refine Finset.mem_insert_of_mem (Finset.mem_union_right _ (mem_endingAt.2 ?_))
          rw [mem_endingAt] at h8
          have a1 := val_sub_add i t
          have a2 := val_sub_add j t
          have a3 := val_sub_add j i
          have := i.2
          have := j.2
          have := t.2
          have := (j - t).2
          omega
        · refine Finset.mem_insert.2 (Or.inl ?_)
          rw [← sub_sub_cancel j t]
          congr 1
          exact Fin.ext h8
  have h5 : A'.col i ∈ Submodule.span ℝ (A.col '' ({i} : Finset (Fin m))) := by
    refine hmono (fun t ht ↦ ?_) (h4 (k - 1) (by omega))
    rw [mem_endingAt] at ht
    have : i - t = 0 := Fin.val_eq_zero_iff.1 (by omega)
    simp [(sub_eq_zero.1 this).symm]
  rcases eq_or_ne j i with rfl | hj
  · exact h5
  have h6 : A'.col j ∈ Submodule.span ℝ (A.col '' endingAt k j) := by
    have h7 := h2 j hj
    split_ifs at h7 with h8
    · have := Submodule.sub_mem _ h7 (hmono (Finset.singleton_subset_iff.2 h8) h5)
      simpa using this
    · simpa using h7
  refine hmono (fun t ht ↦ ?_) (hA.mem_span_inter (by have := hcard j; omega) (h1 j hj) h6)
  rw [Finset.mem_inter, mem_startingAt, mem_endingAt] at ht
  have a1 := val_sub_add j t
  have a2 := val_sub_add t j
  have := j.2
  have := t.2
  exact Finset.mem_singleton.2 (Fin.ext (by omega))

/-- If the first-order data at the special point are zero, and one entry of each column is fixed,
then nothing changes. -/
theorem eq_zero_of_special (hk : 1 ≤ k) (hm : 2 * k ≤ m) {A : Matrix (Fin n) (Fin m) ℝ}
    (hA : SparkCondition k A) {p : Fin m → Fin n} (hp : ∀ t, A (p t) t ≠ 0) (i : Fin m)
    (A' : Matrix (Fin n) (Fin m) ℝ) (x' : Fin m ⊕ Fin m → Fin m → ℝ)
    (h : ∀ h ≠ Sum.inl i, ∀ r,
      ∑ t ∈ interval k h, (special i h t * A' r t + A r t * x' h t) = 0)
    (h0 : ∀ t, A' (p t) t = 0) :
    A' = 0 ∧ ∀ h ≠ Sum.inl i, ∀ t ∈ interval k h, x' h t = 0 := by
  classical
  have h1 : ∀ h ≠ Sum.inl i, ∑ t ∈ interval k h, special i h t • A'.col t =
      - ∑ t ∈ interval k h, x' h t • A.col t := fun h' hh ↦ by
    funext r
    have := h h' hh r
    rw [Finset.sum_add_distrib] at this
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Matrix.col_apply]
    simp_rw [mul_comm (x' _ _)]
    linarith
  have hA' : A' = 0 := by
    ext r j
    have h2 := mem_span_singleton hk hm hA i (fun h' hh ↦ by
      rw [h1 h' hh]
      exact neg_mem (sum_mem fun t ht ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨t, ht, rfl⟩))) j
    rw [Finset.coe_singleton, Set.image_singleton, Submodule.mem_span_singleton] at h2
    obtain ⟨c, hc⟩ := h2
    have h3 := congrFun hc (p j)
    simp only [Pi.smul_apply, Matrix.col_apply, smul_eq_mul, h0 j] at h3
    have h4 := (mul_eq_zero.1 h3).resolve_right (hp j)
    have h5 := congrFun hc r
    simpa [h4] using h5.symm
  refine ⟨hA', fun h' hh t ht ↦ ?_⟩
  have h2 := h1 h' hh
  have h3 := hA.eq_zero (w := fun t ↦ if t ∈ interval k h' then x' h' t else 0) (interval k h')
    (by rw [card_interval (by omega)]; omega) (by simp +contextual) (by
      rw [mulVec_eq_sum_smul_col]
      simp only [ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter]
      rw [← neg_eq_zero, ← h2, hA']
      exact Finset.sum_eq_zero fun t _ ↦ by ext; simp)
  simpa [ht] using congrFun h3 t

end SparseDictionary
