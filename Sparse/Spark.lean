module

public import Sparse.Defs

/-!
# The spark condition

A dictionary has the spark condition if and only if no nonzero vector with at most `2 k` nonzero
entries is in its kernel.
-/

@[expose] public section

namespace SparseDictionary

open scoped Matrix

variable {n m k : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}

theorem isSparse_of_subset {u : Fin m → ℝ} (S : Finset (Fin m)) (hS : S.card ≤ k)
    (h : ∀ i ∉ S, u i = 0) : IsSparse k u := by
  refine le_trans ?_ hS
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun i hi ↦ ?_) (Finset.finite_toSet _)
  by_contra hiS
  exact hi (h i hiS)

theorem IsSparse.exists_finset {u : Fin m → ℝ} (h : IsSparse k u) :
    ∃ S : Finset (Fin m), S.card ≤ k ∧ ∀ i, i ∈ S ↔ u i ≠ 0 := by
  classical
  refine ⟨Finset.univ.filter (u · ≠ 0), ?_, by simp⟩
  rw [← Set.ncard_coe_finset]
  rw [Finset.coe_filter_univ]
  exact h

theorem SparkCondition.eq_zero (hA : SparkCondition k A) {w : Fin m → ℝ} (S : Finset (Fin m))
    (hS : S.card ≤ 2 * k) (hw : ∀ i ∉ S, w i = 0) (h : A *ᵥ w = 0) : w = 0 := by
  classical
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq (s := S) (n := min k S.card) (min_le_right _ _)
  have h1 : (fun i ↦ if i ∈ T then w i else 0) = fun i ↦ if i ∈ T then 0 else - w i := by
    refine hA _ _ (isSparse_of_subset T (by omega) (by simp +contextual))
      (isSparse_of_subset (S \ T) ?_ ?_) ?_
    · rw [Finset.card_sdiff_of_subset hTS]; omega
    · intro i hi
      by_cases hiT : i ∈ T
      · simp [hiT]
      · simp [hiT, hw i (fun h ↦ hi (Finset.mem_sdiff.2 ⟨h, hiT⟩))]
    · rw [← sub_eq_zero, ← Matrix.mulVec_sub, ← h]
      congr 1; ext i; by_cases hiT : i ∈ T <;> simp [hiT]
  ext i
  have := congrFun h1 i
  by_cases hiT : i ∈ T
  · simpa [hiT] using this
  · simpa [hiT] using this.symm

theorem sparkCondition_of_eq_zero
    (h : ∀ w : Fin m → ℝ, ∀ S : Finset (Fin m), S.card ≤ 2 * k → (∀ i ∉ S, w i = 0) →
      A *ᵥ w = 0 → w = 0) : SparkCondition k A := by
  classical
  intro u v hu hv huv
  obtain ⟨S, hS, hS'⟩ := hu.exists_finset
  obtain ⟨T, hT, hT'⟩ := hv.exists_finset
  refine sub_eq_zero.1 (h _ (S ∪ T) ((Finset.card_union_le _ _).trans (by omega)) ?_ ?_)
  · intro i hi
    simp only [Finset.mem_union, not_or, hS', hT', not_not] at hi
    simp [hi.1, hi.2]
  · rw [Matrix.mulVec_sub, huv, sub_self]

theorem mulVec_eq_sum_smul_col (w : Fin m → ℝ) : A *ᵥ w = ∑ i, w i • A.col i := by
  ext r
  simp [Matrix.mulVec, dotProduct, Matrix.col, mul_comm]

/-- A column is not a multiple of another one. -/
theorem SparkCondition.eq_of_smul_col (hA : SparkCondition k A) (hk : 1 ≤ k) {i j : Fin m}
    {c d : ℝ} (hc : c ≠ 0) (h : c • A.col i = d • A.col j) : i = j := by
  classical
  by_contra hij
  have := hA.eq_zero (w := Pi.single i c - Pi.single j d) {i, j}
    ((Finset.card_le_two).trans (by omega))
    (fun l hl ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      simp [hl.1, hl.2])
    (by
      rw [mulVec_eq_sum_smul_col]
      simp [sub_smul, Finset.sum_sub_distrib, Pi.single_apply, ite_smul, h])
  have := congrFun this i
  simp [hij] at this
  exact hc this

theorem SparkCondition.col_ne_zero (hA : SparkCondition k A) (hk : 1 ≤ k) (i : Fin m) :
    A.col i ≠ 0 := by
  classical
  intro h
  have := hA.eq_zero (w := Pi.single i 1) {i} (by simp; omega)
    (fun l hl ↦ by simp at hl; simp [hl])
    (by rw [mulVec_eq_sum_smul_col]; simp [Pi.single_apply, ite_smul, h])
  simpa using congrFun this i

/-- The columns of `A` in a set `S` span the vectors `A u` with `u` supported on `S`. -/
theorem mem_span_col_iff {S : Finset (Fin m)} {y : Fin n → ℝ} :
    y ∈ Submodule.span ℝ (A.col '' S) ↔ ∃ u : Fin m → ℝ, (∀ i ∉ S, u i = 0) ∧ A *ᵥ u = y := by
  classical
  rw [Submodule.mem_span_image_finset_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨fun i ↦ if h : i ∈ S then c ⟨i, h⟩ else 0, by simp +contextual, ?_⟩
    rw [mulVec_eq_sum_smul_col, ← Finset.sum_subset (Finset.subset_univ S)
      (fun i _ hi ↦ by simp [hi]), ← Finset.sum_coe_sort S]
    simp
  · rintro ⟨u, hu, rfl⟩
    refine ⟨fun i ↦ u i, ?_⟩
    rw [mulVec_eq_sum_smul_col, ← Finset.sum_subset (Finset.subset_univ S)
      (fun i _ hi ↦ by simp [hu i hi]), ← Finset.sum_coe_sort S]

/-- At most `2 k` columns of `A` are linearly independent. -/
theorem SparkCondition.linearIndepOn (hA : SparkCondition k A) {S : Finset (Fin m)}
    (hS : S.card ≤ 2 * k) : LinearIndepOn ℝ A.col (S : Set (Fin m)) := by
  classical
  rw [linearIndepOn_finset_iff]
  intro g hg i hi
  have := hA.eq_zero (w := fun i ↦ if i ∈ S then g i else 0) S hS (by simp +contextual)
    (by rw [mulVec_eq_sum_smul_col]; simpa [ite_smul, Finset.sum_ite_mem] using hg)
  simpa [hi] using congrFun this i

end SparseDictionary
