module

public import Sparse.Columns
public import Sparse.Loss

/-!
# Codes with generic entries

The codes have given supports and algebraically independent entries.
-/

@[expose] public section

namespace SparseDictionary

open scoped Matrix

variable {n m k N : ℕ}

/-- The code with support `S j` and entries `c (j, i)`. -/
def code (S : Fin N → Finset (Fin m)) (hS : ∀ j, (S j).card ≤ k) (c : Fin N × Fin m → ℝ)
    (j : Fin N) : Code m k :=
  ⟨fun i ↦ if i ∈ S j then c (j, i) else 0,
    isSparse_of_subset (S j) (hS j) fun i hi ↦ by simp [hi]⟩

variable {S : Fin N → Finset (Fin m)} {hS : ∀ j, (S j).card ≤ k} {c : Fin N × Fin m → ℝ}

theorem mulVec_code (A : Matrix (Fin n) (Fin m) ℝ) (j : Fin N) :
    A *ᵥ (code S hS c j).val = ∑ i ∈ S j, c (j, i) • A.col i := by
  rw [mulVec_eq_sum_smul_col]
  simp [code, ite_smul, Finset.sum_ite_mem]

/-- The entries of two matrices. -/
noncomputable def entries (A B : Matrix (Fin n) (Fin m) ℝ) : Finset ℝ := by
  classical
  exact (Finset.univ.image fun p : Fin n × Fin m ↦ A p.1 p.2) ∪
    Finset.univ.image fun p : Fin n × Fin m ↦ B p.1 p.2

theorem card_entries_le (A B : Matrix (Fin n) (Fin m) ℝ) : (entries A B).card ≤ 2 * (n * m) := by
  classical
  refine (Finset.card_union_le _ _).trans ?_
  have h1 := Finset.card_image_le (s := (Finset.univ : Finset (Fin n × Fin m)))
    (f := fun p ↦ A p.1 p.2)
  have h2 := Finset.card_image_le (s := (Finset.univ : Finset (Fin n × Fin m)))
    (f := fun p ↦ B p.1 p.2)
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h1 h2
  omega

theorem left_mem_entries (A B : Matrix (Fin n) (Fin m) ℝ) (r : Fin n) (i : Fin m) :
    A r i ∈ entries A B := by
  classical
  exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨(r, i), by simp, rfl⟩)

theorem right_mem_entries (A B : Matrix (Fin n) (Fin m) ℝ) (r : Fin n) (i : Fin m) :
    B r i ∈ entries A B := by
  classical
  exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨(r, i), by simp, rfl⟩)

/-- For all but `2 n m` codes, `B` spans the columns of `A` in the support. -/
theorem card_not_spannedBy_le (hc : AlgebraicIndependent ℚ c) {A B : Matrix (Fin n) (Fin m) ℝ}
    {z : Fin N → Fin m → ℝ} {T : Fin N → Finset (Fin m)} (hT : ∀ j, ∀ i ∉ T j, z j i = 0)
    (hz : ∀ j, B *ᵥ z j = A *ᵥ (code S hS c j).val) (bad : Finset (Fin N))
    (hbad : ∀ j ∈ bad, ¬ SpannedBy A B (S j) (T j)) : bad.card ≤ 2 * (n * m) := by
  classical
  exact (card_le_of_notMem_span hc (entries A B) (fun i ↦ A.col i)
    (fun i r ↦ IntermediateField.subset_adjoin _ _ (left_mem_entries A B r i)) S
    (fun j ↦ B.col '' T j)
    (by
      rintro j _ ⟨i, -, rfl⟩ r
      exact IntermediateField.subset_adjoin _ _ (right_mem_entries A B r i))
    bad (fun j _ ↦ by
      rw [← mulVec_code (hS := hS), ← hz j]
      exact mem_span_col_iff.2 ⟨z j, hT j, rfl⟩)
    (fun j hj ↦ by simpa [SpannedBy] using hbad j hj)).trans (card_entries_le A B)

/-- If every index lies in at least `k` supports, the codes are not in a hyperplane. -/
theorem eq_zero_of_dotProduct_code (hk : 1 ≤ k) (hc : AlgebraicIndependent ℚ c)
    (hdeg : ∀ i, k ≤ (Finset.univ.filter fun j ↦ i ∈ S j).card) (h : Fin m → ℝ)
    (h0 : ∀ j, h ⬝ᵥ (code S hS c j).val = 0) : h = 0 := by
  classical
  by_contra hne
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hne
  set H : Finset (Fin m) := Finset.univ.filter (h · ≠ 0) with hH
  have hi₀H : i₀ ∈ H := by simpa [hH] using hi₀
  set V : Finset (Fin N) := Finset.univ.filter fun j ↦ (S j ∩ H).Nonempty with hV
  have hVH : H.card ≤ V.card := by
    have h1 : ∑ j ∈ V, (S j ∩ H).card = ∑ i ∈ H, (Finset.univ.filter fun j ↦ i ∈ S j).card := by
      have : ∑ j ∈ V, (S j ∩ H).card = ∑ j, (S j ∩ H).card :=
        Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by simpa [hV] using hj
      rw [this]
      simp_rw [Finset.card_filter, Finset.sum_comm (s := H), ← Finset.card_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1; ext t; simp [and_comm]
    have h2 : ∑ i ∈ H, k ≤ ∑ i ∈ H, (Finset.univ.filter fun j ↦ i ∈ S j).card :=
      Finset.sum_le_sum fun i _ ↦ hdeg i
    have h3 : ∑ j ∈ V, (S j ∩ H).card ≤ ∑ j ∈ V, k :=
      Finset.sum_le_sum fun j _ ↦ (Finset.card_le_card Finset.inter_subset_left).trans (hS j)
    simp only [Finset.sum_const, smul_eq_mul] at h2 h3
    exact Nat.le_of_mul_le_mul_right (h2.trans (h1 ▸ h3)) (by omega)
  have hex : ∀ j ∈ V, ∃ i ∈ S j, h i ≠ 0 := fun j hj ↦ by
    obtain ⟨i, hi⟩ := (Finset.mem_filter.1 hj).2
    exact ⟨i, (Finset.mem_inter.1 hi).1, by simpa [hH] using (Finset.mem_inter.1 hi).2⟩
  set G : Finset ℝ := (H.erase i₀).image fun i ↦ h i / h i₀ with hG
  have hGmem : ∀ i, h i / h i₀ ∈ IntermediateField.adjoin ℚ (G : Set ℝ) := by
    intro i
    rcases eq_or_ne i i₀ with rfl | hi
    · rw [div_self hi₀]; exact one_mem _
    by_cases hi0 : h i = 0
    · rw [hi0, zero_div]; exact zero_mem _
    · refine IntermediateField.subset_adjoin _ _ (Finset.mem_image.2 ⟨i, ?_, rfl⟩)
      simp [hH, hi, hi0]
  have := card_le_of_notMem_span hc G (fun i (_ : Unit) ↦ h i / h i₀) (fun i _ ↦ hGmem i) S
    (fun _ ↦ ∅) (by simp) V
    (fun j _ ↦ by
      rw [Submodule.span_empty, Submodule.mem_bot]
      ext
      have := h0 j
      simp only [code, dotProduct, mul_ite, mul_zero, Finset.sum_ite_mem, Finset.univ_inter] at this
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_div_assoc']
      rw [← Finset.sum_div]
      simp_rw [mul_comm (c _), this, zero_div])
    (fun j hj ↦ by
      obtain ⟨i, hi, hi'⟩ := hex j hj
      exact ⟨i, hi, by simpa [funext_iff, hi₀] using ⟨hi', hi₀⟩⟩)
  have h4 : G.card ≤ (H.erase i₀).card := Finset.card_image_le
  rw [Finset.card_erase_of_mem hi₀H] at h4
  have := Finset.card_pos.2 ⟨i₀, hi₀H⟩
  omega

end SparseDictionary
