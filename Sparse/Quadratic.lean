module

public import Sparse.Codes
public import Sparse.Design
public import Sparse.Project

/-!
# A list of `16 m² + m` codes
-/

@[expose] public section

namespace SparseDictionary

open scoped Matrix

variable {n m k N : ℕ}

/-- Generic codes determine every dictionary with `2 k` rows if every index lies in more than
`4 k m + L` supports and every two indices lie together in at most `L` supports. -/
theorem worksForEverySpark_code (hk : 1 ≤ k) {S : Fin N → Finset (Fin m)}
    (hS : ∀ j, (S j).card = k) {c : Fin N × Fin m → ℝ} (hc : AlgebraicIndependent ℚ c) (L : ℕ)
    (hL : ∀ i i', i ≠ i' → (Finset.univ.filter fun j ↦ i ∈ S j ∧ i' ∈ S j).card ≤ L)
    (hdeg : ∀ i, 4 * k * m + L < (Finset.univ.filter fun j ↦ i ∈ S j).card) :
    WorksForEverySpark n (code S (fun j ↦ (hS j).le) c) := by
  classical
  refine WorksForEverySpark.of_two_mul (fun h ↦ eq_zero_of_dotProduct_code hk hc
    (fun i ↦ ?_) h) fun A hA B z hz ↦ ?_
  · have := hdeg i
    have : k * 1 ≤ k * m := Nat.mul_le_mul_left _ i.pos
    nlinarith
  choose T hTk hT using fun j ↦ (z j).2.exists_finset
  set bad : Finset (Fin N) := Finset.univ.filter fun j ↦ ¬ SpannedBy A B (S j) (T j) with hbad
  have hb := card_not_spannedBy_le hc (T := T) (fun j i hi ↦ by simpa [hT] using hi) hz bad
    (by simp [hbad])
  refine conclusion_of_matches hA hk (exists_matches hA hk hS badᶜ
    (fun j hj ↦ ⟨hTk j, by simpa [hbad] using hj⟩) L (fun i i' h ↦ ?_) fun i ↦ ?_) _ z hz
  · exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans
      (hL i i' h)
  · have h1 : (Finset.univ.filter fun j ↦ i ∈ S j).card ≤
        (badᶜ.filter fun j ↦ i ∈ S j).card + bad.card := by
      refine (Finset.card_le_card fun j hj ↦ ?_).trans (Finset.card_union_le _ _)
      by_cases h : j ∈ bad <;> simp_all
    have := hdeg i
    have : 2 * (2 * k * m) = 4 * k * m := by ring
    omega

/-- For `k ≥ 2`, some list of at most `16 m² + m` codes works for every dictionary with the
spark condition. -/
theorem quadratic_upper_bound (n m k : ℕ)
    (hk : 2 ≤ k) (hm : 2 * k ≤ m) (hn : 2 * k ≤ n) :
    ∃ N : ℕ, (N : ℝ) ≤ 16 * (m : ℝ) ^ 2 + m ∧
      ∃ x : Fin N → Code m k, WorksForEverySpark n x := by
  classical
  have : NeZero m := ⟨by omega⟩
  obtain ⟨S, hS, hdeg, hpair⟩ := exists_supports (t := 16 * m + 1) hk hm (by omega)
  set e := finProdFinEquiv (m := 16 * m + 1) (n := m)
  obtain ⟨c, hc⟩ := exists_algebraicIndependent_rat (Fin ((16 * m + 1) * m) × Fin m)
  have hcard : ∀ (p : Fin (16 * m + 1) × Fin m → Prop) [DecidablePred p],
      (Finset.univ.filter fun j ↦ p (e.symm j)).card = (Finset.univ.filter p).card := fun p _ ↦
    Finset.card_equiv e.symm (by simp)
  refine ⟨(16 * m + 1) * m, by push_cast; nlinarith, _,
    worksForEverySpark_code (by omega) (S := fun j ↦ S (e.symm j)) (fun j ↦ hS _)
      hc (3 * ((16 * m + 1) * k) / 4)
      (fun i i' h ↦ ?_) fun i ↦ ?_⟩
  · refine (hcard fun j ↦ i ∈ S j ∧ i' ∈ S j).trans_le ?_
    have := hpair i i' h
    omega
  · refine lt_of_lt_of_eq ?_ ((hcard fun j ↦ i ∈ S j).trans (hdeg i)).symm
    have : (16 * m + 1) * k = 4 * (4 * k * m) + k := by ring
    omega

end SparseDictionary
