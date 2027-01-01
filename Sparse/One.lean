module

public import Sparse.Columns

/-!
# Sparsity one
-/

@[expose] public section

namespace SparseDictionary

open scoped Matrix

/-- For sparsity one, the `m` basis vectors work for every dictionary with the spark condition. -/
theorem one_sparse_upper_bound (n m : ℕ)
    (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ∃ x : Fin m → Code m 1, WorksForEverySpark n x := by
  classical
  have hs (i : Fin m) : IsSparse 1 (Pi.single i (1 : ℝ)) := by
    refine (Set.ncard_le_ncard (t := {i}) (fun j hj ↦ ?_) (Set.finite_singleton i)).trans
      (Set.ncard_singleton i).le
    by_contra h
    exact hj (Pi.single_eq_of_ne h _)
  refine ⟨fun i ↦ ⟨Pi.single i 1, hs i⟩, fun A hA B z hz ↦ ?_⟩
  refine conclusion_of_matches hA le_rfl (fun i ↦ ?_) _ z hz
  have h1 : B *ᵥ (z i).val = A.col i := by rw [hz i]; exact Matrix.mulVec_single_one A i
  have h0 : A.col i ≠ 0 := fun h ↦ by
    have h2 := hA (Pi.single i 1) 0 (hs i) (by simp [IsSparse]) (by
      rw [Matrix.mulVec_single_one, h, Matrix.mulVec_zero])
    simpa using congrFun h2 i
  obtain ⟨t, ht⟩ : ∃ t, (z i).val t ≠ 0 := by
    by_contra! h
    rw [show (z i).val = 0 from funext h, Matrix.mulVec_zero] at h1
    exact h0 h1.symm
  have h2 : (z i).val = Pi.single t ((z i).val t) := by
    funext s
    by_cases hs : s = t
    · subst hs; simp
    · rw [Pi.single_eq_of_ne hs]
      by_contra hne
      exact hs ((Set.ncard_le_one (Set.toFinite _)).1 (z i).2 s hne t ht)
  rw [h2, Matrix.mulVec_single] at h1
  refine ⟨t, ((z i).val t)⁻¹, inv_ne_zero ht, ?_⟩
  rw [← h1]
  funext r
  simp [Matrix.col, ht]

end SparseDictionary
