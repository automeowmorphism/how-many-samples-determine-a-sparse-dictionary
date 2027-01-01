module

public import Sparse.Project

/-!
# Competing dictionaries

To show that a list doesn't work we need a dictionary `A` with the spark condition and a competitor
`B` with one column that is not a multiple of a column of `A`. Both come from a linear map on a
larger space that vanishes on a subspace `W` of relations.
-/

@[expose] public section

namespace SparseDictionary

open scoped Matrix

variable {n m k N : ℕ}

/-- A competitor with a new column shows that the data don't determine the dictionary. -/
theorem not_determines {A B : Matrix (Fin n) (Fin m) ℝ} {x : Fin N → Code m k}
    (h : ∀ j, ∃ z : Code m k, B *ᵥ z.val = A *ᵥ (x j).val) (a : Fin m)
    (ha : ∀ i, ∀ c : ℝ, B.col a ≠ c • A.col i) : ¬ Determines A x := by
  intro hA
  choose z hz using h
  obtain ⟨σ, d, -, hB, -⟩ := hA B z hz
  exact ha (σ a) (d a) (funext fun r ↦ by simp [hB, mul_comm])

/-- If every nonzero relation has many nonzero entries, a generic linear map that vanishes on the
relations gives a dictionary with the spark condition and new columns. -/
theorem exists_linearMap {F : Type} [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    (hk : 1 ≤ k) (hn : 2 * k ≤ n) (W : Submodule ℝ ((Fin m → ℝ) × F))
    (h0 : ∀ u : Fin m → ℝ, (u, (0 : F)) ∈ W → IsSparse (2 * k) u → u = 0)
    (h1 : ∀ u : Fin m → ℝ, ∀ f : F, (u, f) ∈ W → IsSparse 1 u → f = 0) (f : F)
    (hf : f ≠ 0) :
    ∃ (L : (Fin m → ℝ) × F →ₗ[ℝ] (Fin n → ℝ)) (A : Matrix (Fin n) (Fin m) ℝ),
      (∀ w ∈ W, L w = 0) ∧ (∀ u, A *ᵥ u = L (u, 0)) ∧ SparkCondition k A ∧
      ∀ i, ∀ c : ℝ, L (0, f) ≠ c • A.col i := by
  classical
  set q := W.mkQ
  set E : Finset (Fin m) → Submodule ℝ ((Fin m → ℝ) × F) := fun S ↦
    Submodule.span ℝ ((fun i ↦ (Pi.single i 1, 0)) '' (S : Set (Fin m))) with hE
  set E' : Fin m → Submodule ℝ ((Fin m → ℝ) × F) := fun i ↦
    Submodule.span ℝ (({(0, f), (Pi.single i 1, 0)} : Finset ((Fin m → ℝ) × F)) : Set _) with hE'
  obtain ⟨g, hg⟩ := exists_linearMap_injOn n
    (ι := {S : Finset (Fin m) // S.card ≤ 2 * k} ⊕ Fin m) _ (((Fin m → ℝ) × F) ⧸ W) rfl
    (Sum.elim (fun S ↦ (E S.1).map q) fun i ↦ (E' i).map q) (by
      rintro (S | i)
      · refine (Submodule.finrank_map_le _ _).trans ?_
        rw [show E S.1 = Submodule.span ℝ ((S.1.image fun i ↦ ((Pi.single i 1, 0) :
          (Fin m → ℝ) × F) : Finset _) : Set _) by simp [hE]]
        exact (finrank_span_finset_le_card _).trans (Finset.card_image_le.trans (S.2.trans hn))
      · refine (Submodule.finrank_map_le _ _).trans ((finrank_span_finset_le_card _).trans ?_)
        exact Finset.card_le_two.trans (by omega))
  have hLA : ∀ u, LinearMap.toMatrix' (g ∘ₗ q ∘ₗ LinearMap.inl ℝ (Fin m → ℝ) F) *ᵥ u =
      g (q (u, 0)) := fun u ↦ by rw [LinearMap.toMatrix'_mulVec]; rfl
  refine ⟨g ∘ₗ q, _, fun w hw ↦ ?_, hLA, sparkCondition_of_eq_zero fun w S hS hw h ↦ ?_,
    fun i c h ↦ hf ?_⟩
  · rw [LinearMap.comp_apply, show q w = 0 from (Submodule.Quotient.mk_eq_zero W).2 hw, map_zero]
  · rw [hLA] at h
    refine h0 w ((Submodule.Quotient.mk_eq_zero W).1 (hg (Sum.inl ⟨S, hS⟩) _
      (Submodule.mem_map_of_mem ?_) h)) (isSparse_of_subset S hS hw)
    have : (w, (0 : F)) = ∑ i ∈ S, w i • (Pi.single i 1, (0 : F)) := by
      rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
      constructor
      · ext l
        by_cases hl : l ∈ S <;> simp [Finset.sum_apply, Pi.single_apply, hl, hw]
      · simp
    rw [this]
    exact sum_mem fun i hi ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  · have h2 : g (q (0, f) - c • q (Pi.single i 1, 0)) = 0 := by
      rw [map_sub, map_smul, ← hLA, sub_eq_zero, Matrix.mulVec_single_one]
      exact h
    rw [← map_smul, ← map_sub] at h2
    have h3 := hg (Sum.inr i) _ (Submodule.mem_map_of_mem (sub_mem
      (Submodule.subset_span (by simp))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))) h2
    have h4 := (Submodule.Quotient.mk_eq_zero W).1 h3
    refine h1 (- c • Pi.single i 1) f (by simpa using h4)
      (isSparse_of_subset {i} (by simp) fun l hl ↦ ?_)
    simp at hl
    simp [hl]

/-- Some dictionary has the spark condition. -/
theorem exists_sparkCondition (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    ∃ A : Matrix (Fin n) (Fin m) ℝ, SparkCondition k A := by
  obtain ⟨-, A, -, -, hA, -⟩ := exists_linearMap (F := ℝ) (m := m) hk hn ⊥
    (by simp +contextual) (by simp +contextual) 1 one_ne_zero
  exact ⟨A, hA⟩

/-- Fewer than `m` codes don't determine any dictionary with the spark condition. -/
theorem single_dictionary_lower_bound (n m k : ℕ)
    (hk : 1 ≤ k) (hm : 2 * k ≤ m) (hn : 2 * k ≤ n) :
    ∀ N : ℕ, N < m →
      ¬ ∃ (x : Fin N → Code m k) (A : Matrix (Fin n) (Fin m) ℝ),
        SparkCondition k A ∧ Determines A x := by
  rintro N hN ⟨x, A, hA, hx⟩
  obtain ⟨h, hh, h0⟩ : ∃ h : Fin m → ℝ, (∀ j, (x j).val ⬝ᵥ h = 0) ∧ h ≠ 0 := by
    have := LinearMap.ker_ne_bot_of_finrank_lt
      (f := (Matrix.of fun j ↦ (x j).val).mulVecLin) (by simpa using hN)
    obtain ⟨h, hh, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
    exact ⟨h, fun j ↦ congrFun (LinearMap.mem_ker.1 hh) j, h0⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
  obtain ⟨σ, d, hd, hB, -⟩ := hx (Matrix.of fun r l ↦ A r l - A r i / h i * h l) x fun j ↦ by
    ext r
    have : ∑ l, A r i / h i * h l * (x j).val l = A r i / h i * ((x j).val ⬝ᵥ h) := by
      rw [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib]
    rw [this, hh j, mul_zero, sub_zero]
  refine hA.col_ne_zero hk (σ i) (funext fun r ↦ ?_)
  have := hB i r
  simp only [Matrix.of_apply, div_mul_cancel₀ _ (show h i ≠ 0 from hi), sub_self] at this
  simpa [hd i] using this.symm

/-- Some dictionary with the spark condition has a competitor with the same data for the codes `x`
and a new column. -/
def HasCompetitor {ι : Type} (n : ℕ) (x : ι → Code m k) : Prop :=
  ∃ A B : Matrix (Fin n) (Fin m) ℝ, SparkCondition k A ∧
    (∀ j, ∃ z : Code m k, B *ᵥ z.val = A *ᵥ (x j).val) ∧ ∃ a, ∀ i, ∀ c : ℝ, B.col a ≠ c • A.col i

/-- On average an index lies in few supports. -/
theorem sum_card_support_le {ι : Type} [Fintype ι] (x : ι → Code m k) :
    ∑ i, (Finset.univ.filter fun j ↦ (x j).val i ≠ 0).card ≤ k * Fintype.card ι := by
  classical
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  simp_rw [← Finset.card_filter]
  rw [mul_comm]
  refine Finset.sum_le_card_nsmul _ _ _ fun j _ ↦ ?_
  obtain ⟨S, hS, hS'⟩ := (x j).2.exists_finset
  refine le_trans (Finset.card_le_card fun i hi ↦ ?_) hS
  exact (hS' i).2 (by simpa using hi)

end SparseDictionary
