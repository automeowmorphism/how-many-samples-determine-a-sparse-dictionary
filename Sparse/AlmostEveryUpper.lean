module

public import Sparse.AlmostEvery
public import Sparse.Determined

/-!
# The upper bound for almost every dictionary
-/

@[expose] public section

namespace SparseDictionary

open scoped Matrix

/-- Some list of at most `2 m` codes works for almost every dictionary. -/
theorem ae_upper_bound (n m k : ℕ)
    (hk : 1 ≤ k) (hm : 2 * k ≤ m) (hn : 2 * k ≤ n) :
    ∃ N : ℕ, N ≤ 2 * m ∧
      ∃ x : Fin N → Code m k, WorksAlmostEverywhere n x := by
  classical
  obtain ⟨c, hc⟩ := exists_algebraicIndependent_rat ((Fin m ⊕ Fin m) × Fin m)
  let e : Fin m ⊕ Fin m ≃ Fin (m + m) := finSumFinEquiv
  refine ⟨m + m, by omega, code (fun j ↦ interval k (e.symm j))
    (fun j ↦ (card_interval (by omega) _).le) fun q ↦ c (e.symm q.1, q.2), ?_⟩
  filter_upwards [ae_algebraicIndependent (n := n) (m := m) hc, ae_spark n m k hn]
    with a ha hA B z hz
  choose T hT hT' using fun j ↦ (z j).2.exists_finset
  have h := spannedBy_of_generic (A := Matrix.of a) (B := B) hk hm hn ha
    (z := fun h ↦ (z (e h)).val) (T := fun h ↦ T (e h)) (fun h ↦ hT _)
    (fun h t ht ↦ by simpa [hT'] using ht) (fun h ↦ by
      rw [hz, mulVec_code]
      simp only [Equiv.symm_apply_apply])
  refine conclusion_of_matches hA hk (exists_matches hA hk
    (fun i ↦ card_startingAt (by omega) i) Finset.univ (fun i _ ↦ ⟨hT _, h i⟩) (k - 1)
    (fun i i' hi ↦ ?_) (fun i ↦ ?_)) _ z hz
  · have := card_pair_lt hk hm hi
    omega
  · have h1 : (Finset.univ.filter fun j ↦ i ∈ startingAt k j) = endingAt k i := by
      ext j; simp [mem_startingAt, mem_endingAt]
    rw [h1, card_endingAt (by omega)]
    omega

end SparseDictionary
