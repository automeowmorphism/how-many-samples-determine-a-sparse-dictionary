module

public import Sparse.LowerSmall

/-!
# The lower bound for `k ≥ 3`
-/

@[expose] public section

namespace SparseDictionary

open scoped Matrix

variable {n m k N : ℕ}

/-- It is enough to find a competitor for one code out of every class of proportional codes. -/
theorem HasCompetitor.of_forall (x : Fin N → Code m k)
    (h : ∀ (ι : Type) [Fintype ι] (y : ι → Code m k), Fintype.card ι ≤ N →
      (∀ i j, i ≠ j → ∀ c : ℝ, c ≠ 0 → (y i).val ≠ c • (y j).val) → HasCompetitor n y) :
    HasCompetitor n x := by
  classical
  let s : Setoid (Fin N) :=
    { r := fun i j ↦ ∃ c : ℝ, c ≠ 0 ∧ (x i).val = c • (x j).val
      iseqv := ⟨fun i ↦ ⟨1, one_ne_zero, (one_smul _ _).symm⟩,
        fun {i j} ⟨c, hc, h⟩ ↦ ⟨c⁻¹, inv_ne_zero hc, by rw [h, inv_smul_smul₀ hc]⟩,
        fun {i j l} ⟨c, hc, h⟩ ⟨d, hd, h'⟩ ↦ ⟨c * d, mul_ne_zero hc hd, by rw [h, h', smul_smul]⟩⟩ }
  obtain ⟨A, B, hA, hB, h'⟩ := h (Quotient s) (fun q ↦ x q.out)
    ((Fintype.card_quotient_le s).trans (by simp)) fun p q hpq c hc hx ↦ hpq (by
      rw [← p.out_eq, ← q.out_eq]; exact Quotient.sound ⟨c, hc, hx⟩)
  refine ⟨A, B, hA, fun j ↦ ?_, h'⟩
  obtain ⟨z, hz⟩ := hB (Quotient.mk s j)
  obtain ⟨c, -, hc⟩ : ∃ c : ℝ, c ≠ 0 ∧ (x j).val = c • (x (Quotient.mk s j).out).val :=
    s.symm (Quotient.mk_out j)
  obtain ⟨S, hS, hS'⟩ := z.2.exists_finset
  refine ⟨⟨c • z.val, isSparse_of_subset S hS fun i hi ↦ ?_⟩, ?_⟩
  · simp [not_not.1 (mt (hS' i).2 hi)]
  · rw [Matrix.mulVec_smul, hz, hc, Matrix.mulVec_smul]

/-- For `k ≥ 3`, no list of at most `m² / (128 k)` codes works for every dictionary with the
spark condition. -/
theorem lower_bound (n m k : ℕ)
    (hk : 3 ≤ k) (hm : 2 * k ≤ m) (hn : 2 * k ≤ n) :
    ∀ N : ℕ, (N : ℝ) ≤ (m : ℝ) ^ 2 / (128 * (k : ℝ)) →
      ¬ ∃ x : Fin N → Code m k, WorksForEverySpark n x := by
  rintro N hN ⟨x, hx⟩
  have hk0 : (0 : ℝ) < 128 * k := by positivity
  have hN' : 128 * k * N ≤ m ^ 2 := by
    rw [le_div_iff₀ hk0] at hN
    have : (128 : ℝ) * k * N ≤ m ^ 2 := by linarith
    exact_mod_cast this
  by_cases hm' : 128 * k ≤ m
  · obtain ⟨A, B, hA, hB, a, ha⟩ : HasCompetitor n x := HasCompetitor.of_forall x
      fun ι _ y hy hprop ↦ by
        have hc : 128 * k * Fintype.card ι ≤ m ^ 2 := (Nat.mul_le_mul_left _ hy).trans hN'
        by_cases hk7 : 7 ≤ k
        · exact hasCompetitor_of_seven_le hk7 hm' hn y hc
        · exact hasCompetitor_of_le_six hk (by omega) hm' hn y hprop hc
    exact not_determines hB a ha (hx A hA)
  · obtain ⟨A, hA⟩ := exists_sparkCondition (m := m) (n := n) (k := k) (by omega) hn
    refine single_dictionary_lower_bound n m k (by omega) hm hn N ?_ ⟨x, A, hA, hx A hA⟩
    have h1 : m * N < m * m := by nlinarith
    exact Nat.lt_of_mul_lt_mul_left h1

end SparseDictionary
