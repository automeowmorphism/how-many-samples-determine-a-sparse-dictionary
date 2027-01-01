module

public import Sparse.Relations

/-!
# Codes with short relations and codes with a large loss are rare
-/

@[expose] public section

namespace SparseDictionary

open scoped Matrix

variable {n m k N : ℕ} {A B : Matrix (Fin n) (Fin m) ℝ} {S : Fin N → Finset (Fin m)}
  {hS : ∀ j, (S j).card ≤ k} {c : Fin N × Fin m → ℝ}

/-- The part of the relation on the side of `A`: the code minus the common part of the
competing code. -/
def left (M : Finset (Fin m)) (x z : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ x i - if i ∈ M then 0 else z i

/-- The part of the relation on the side of `B`. -/
def right (M : Finset (Fin m)) (z : Fin m → ℝ) : Fin m → ℝ := fun i ↦ if i ∈ M then z i else 0

theorem mulVec_left {M : Finset (Fin m)} (hM : ∀ i ∉ M, B.col i = A.col i) {x z : Fin m → ℝ}
    (h : B *ᵥ z = A *ᵥ x) : A *ᵥ left M x z = B *ᵥ right M z := by
  have h1 : left M x z = x - fun i ↦ if i ∈ M then 0 else z i := rfl
  rw [h1, Matrix.mulVec_sub, ← h, mulVec_eq_sum_smul_col, mulVec_eq_sum_smul_col,
    mulVec_eq_sum_smul_col, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ M
  · simp [right, hi]
  · simp [right, hi, hM i hi]

theorem supp_right_subset (M : Finset (Fin m)) (z : Fin m → ℝ) : supp (right M z) ⊆ M :=
  fun i hi ↦ by
    by_contra h
    exact mem_supp.1 hi (by simp [right, h])

/-- Few codes that are not explained by `B` have a short relation. -/
theorem card_short_le (hA : SparkCondition k A) (hkm : 2 * k ≤ m)
    (hc : AlgebraicIndependent ℚ c) (M : Finset (Fin m)) (hM1 : 1 ≤ M.card)
    (hM : ∀ i ∉ M, B.col i = A.col i) (z : Fin N → Fin m → ℝ)
    (hz : ∀ j, B *ᵥ z j = A *ᵥ (code S hS c j).val) (V : Finset (Fin N))
    (hV : ∀ j ∈ V, ¬ SpannedBy A B (S j) (supp (z j)) ∧
      Short k M.card (left M (code S hS c j).val (z j))) :
    V.card ≤ 16386 * m * M.card := by
  classical
  obtain ⟨T, G, hG, hTr, hTG, hT⟩ := exists_short_basis (B := B) hA hkm M hM1
  refine le_trans ?_ hG
  set a : Fin m → Fin m ⊕ Fin m → ℝ := fun i ↦ Pi.single (Sum.inl i) 1 with ha
  set b : Fin m → Fin m ⊕ Fin m → ℝ := fun i ↦
    if i ∈ M then Pi.single (Sum.inr i) 1 else Pi.single (Sum.inl i) 1 with hb
  have hsingle : ∀ (s r : Fin m ⊕ Fin m), (Pi.single s 1 : Fin m ⊕ Fin m → ℝ) r ∈
      IntermediateField.adjoin ℚ (G : Set ℝ) := fun s r ↦ by
    rw [Pi.single_apply]; split_ifs
    · exact one_mem _
    · exact zero_mem _
  have hbl : ∀ l i, b l (Sum.inl i) = if l ∈ M then 0 else if l = i then 1 else 0 := fun l i ↦ by
    simp only [hb]; split_ifs <;> simp_all [Pi.single_apply, eq_comm]
  have hbr : ∀ l i, b l (Sum.inr i) = if l ∈ M then if l = i then 1 else 0 else 0 := fun l i ↦ by
    simp only [hb]; split_ifs <;> simp_all [Pi.single_apply, eq_comm]
  refine card_le_of_notMem_span hc G a (fun i r ↦ hsingle _ _) S
    (fun j ↦ T ∪ b '' (supp (z j) : Set (Fin m))) ?_ V (fun j hj ↦ ?_) fun j hj ↦ ?_
  · rintro j _ (hw | ⟨i, -, rfl⟩) r
    · exact hTG _ hw r
    · simp only [hb]; split_ifs <;> exact hsingle _ _
  · have h1 : ∑ i ∈ S j, c (j, i) • a i = Sum.elim (left M (code S hS c j).val (z j))
        (right M (z j)) + ∑ i ∈ supp (z j), (if i ∈ M then - z j i else z j i) • b i := by
      have h2 : ∑ i ∈ supp (z j), (if i ∈ M then - z j i else z j i) • b i =
          ∑ i, (if i ∈ M then - z j i else z j i) • b i :=
        Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
          have : z j i = 0 := not_not.1 (mt mem_supp.2 hi)
          simp [this]
      rw [h2]
      ext r
      rcases r with i | i
      · have : ∀ l, (if l ∈ M then - z j l else z j l) * b l (Sum.inl i) =
            if l = i then (if l ∈ M then 0 else z j l) else 0 := fun l ↦ by
          rw [hbl]; split_ifs <;> simp
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, this, Sum.elim_inl]
        simp [ha, Pi.single_apply, left, code]
      · have : ∀ l, (if l ∈ M then - z j l else z j l) * b l (Sum.inr i) =
            if l = i then (if l ∈ M then - z j l else 0) else 0 := fun l ↦ by
          rw [hbr]; split_ifs <;> simp
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, this, Sum.elim_inr]
        by_cases hi : i ∈ M <;> simp [ha, right, hi]
    rw [h1]
    refine add_mem (Submodule.span_mono Set.subset_union_left (hT _ ?_ ?_ ?_))
      (sum_mem fun i hi ↦ Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨i, hi, rfl⟩)))
    · simpa using mulVec_left hM (hz j)
    · simpa using supp_right_subset M (z j)
    · simpa using (hV j hj).2
  · by_contra hcon
    push Not at hcon
    refine (hV j hj).1 fun i hi ↦ ?_
    set Ψ : (Fin m ⊕ Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
      A.mulVecLin ∘ₗ LinearMap.funLeft ℝ ℝ Sum.inl - B.mulVecLin ∘ₗ LinearMap.funLeft ℝ ℝ Sum.inr
      with hΨ
    have hΨp : ∀ p, Ψ p = A *ᵥ (p ∘ Sum.inl) - B *ᵥ (p ∘ Sum.inr) := fun p ↦ rfl
    have hΨl : ∀ i, Ψ (Pi.single (Sum.inl i) 1) = A.col i := fun i ↦ by
      have h1 : (Pi.single (Sum.inl i) 1 : Fin m ⊕ Fin m → ℝ) ∘ Sum.inl = Pi.single i 1 := by
        ext l; simp [Pi.single_apply]
      have h2 : (Pi.single (Sum.inl i) 1 : Fin m ⊕ Fin m → ℝ) ∘ Sum.inr = 0 := by
        ext l; simp
      rw [hΨp, h1, h2, Matrix.mulVec_zero, sub_zero, Matrix.mulVec_single_one]
    have hΨr : ∀ i, Ψ (Pi.single (Sum.inr i) 1) = - B.col i := fun i ↦ by
      have h1 : (Pi.single (Sum.inr i) 1 : Fin m ⊕ Fin m → ℝ) ∘ Sum.inr = Pi.single i 1 := by
        ext l; simp [Pi.single_apply]
      have h2 : (Pi.single (Sum.inr i) 1 : Fin m ⊕ Fin m → ℝ) ∘ Sum.inl = 0 := by
        ext l; simp
      rw [hΨp, h1, h2, Matrix.mulVec_zero, zero_sub, Matrix.mulVec_single_one]
    have h1 : Submodule.span ℝ (T ∪ b '' (supp (z j) : Set (Fin m))) ≤
        (Submodule.span ℝ (B.col '' supp (z j))).comap Ψ := by
      rw [Submodule.span_le]
      rintro _ (hw | ⟨l, hl, rfl⟩)
      · refine Submodule.mem_comap.2 ?_
        rw [hΨp, hTr _ hw, sub_self]; exact zero_mem _
      · refine Submodule.mem_comap.2 ?_
        have hBl : B.col l ∈ Submodule.span ℝ (B.col '' supp (z j)) :=
          Submodule.subset_span ⟨l, hl, rfl⟩
        by_cases hlM : l ∈ M
        · simp only [hb, hlM, ite_true]; rw [hΨr]; exact neg_mem hBl
        · simp only [hb, hlM, ite_false]; rw [hΨl, ← hM l hlM]; exact hBl
    have := h1 (hcon i hi)
    rwa [Submodule.mem_comap, hΨl] at this

/-- Every code has a loss. The sum of the losses is bounded, unexplained codes have a positive loss,
and the loss bounds the number of common columns that are used outside the support. -/
theorem exists_loss (hA : SparkCondition k A) (hc : AlgebraicIndependent ℚ c)
    (hSk : ∀ j, (S j).card = k) (M : Finset (Fin m)) (hM : ∀ i ∉ M, B.col i = A.col i)
    (z : Fin N → Code m k) (hz : ∀ j, B *ᵥ (z j).val = A *ᵥ (code S hS c j).val) :
    ∃ loss : Fin N → ℕ, ∑ j, loss j ≤ 2 * (n * m) ∧
      (∀ j, ¬ SpannedBy A B (S j) (supp (z j).val) → 1 ≤ loss j) ∧
      ∀ j, ((supp (z j).val \ M) \ S j).card ≤ loss j := by
  classical
  have hex := fun j ↦ exists_independent_part (fun i ↦ A.col i)
    (B.col '' (supp (z j).val : Set (Fin m))) (S j)
  choose I hIS hI hspan using hex
  refine ⟨fun j ↦ (I j).card, ?_, fun j hj ↦ ?_, fun j ↦ ?_⟩
  · refine (sum_card_le hc (entries A B) (fun i ↦ A.col i)
      (fun i r ↦ IntermediateField.subset_adjoin _ _ (left_mem_entries A B r i)) S I hIS _ ?_
      (fun j _ ↦ ?_) hI).trans (card_entries_le A B)
    · rintro j _ ⟨i, -, rfl⟩ r
      exact IntermediateField.subset_adjoin _ _ (right_mem_entries A B r i)
    · rw [← mulVec_code (hS := hS), ← hz j]
      exact mem_span_col_iff.2 ⟨(z j).val, fun i hi ↦ not_not.1 (mt mem_supp.2 hi), rfl⟩
  · by_contra h
    refine hj fun i hi ↦ ?_
    have := hspan j i hi
    rw [Finset.card_eq_zero.1 (Nat.lt_one_iff.1 (not_le.1 h))] at this
    simpa using this
  · obtain ⟨T, hT, hT'⟩ := (z j).2.exists_finset
    have hTz : supp (z j).val = T := by ext i; rw [mem_supp, hT']
    have hspan := hspan j
    rw [hTz] at hspan
    change ((supp (z j).val \ M) \ S j).card ≤ (I j).card
    rw [hTz]
    set P := T \ M with hP
    have hPT : P ⊆ T := Finset.sdiff_subset
    have h1 : ((S j ∪ P).card) ≤ T.card + (I j).card := by
      have hcard : (S j ∪ P).card ≤ 2 * k := (Finset.card_union_le _ _).trans (by
        have := hSk j
        have := Finset.card_le_card hPT
        omega)
      have hli := hA.linearIndepOn hcard
      have h2 := finrank_span_eq_card hli
      rw [← Set.image_eq_range] at h2
      simp only [Finset.coe_sort_coe, Fintype.card_coe] at h2
      have h3 : Submodule.span ℝ (A.col '' (S j ∪ P : Finset (Fin m))) ≤
          Submodule.span ℝ ((T.image B.col ∪ (I j).image A.col : Finset (Fin n → ℝ)) :
            Set (Fin n → ℝ)) := by
        rw [Submodule.span_le]
        rintro _ ⟨i, hi, rfl⟩
        rw [Finset.coe_union, Finset.coe_image, Finset.coe_image]
        rcases Finset.mem_union.1 hi with hi | hi
        · exact hspan i hi
        · refine Submodule.subset_span (Or.inl ⟨i, hPT hi, ?_⟩)
          exact hM i (Finset.mem_sdiff.1 hi).2
      have h4 := Submodule.finrank_mono h3
      have h5 := finrank_span_finset_le_card (R := ℝ)
        (T.image B.col ∪ (I j).image A.col : Finset (Fin n → ℝ))
      rw [Set.finrank] at h5
      have h6 := Finset.card_union_le (T.image B.col) ((I j).image A.col)
      have h7 := Finset.card_image_le (s := T) (f := B.col)
      have h8 := Finset.card_image_le (s := I j) (f := A.col)
      omega
    have h9 := Finset.card_sdiff_add_card P (S j)
    rw [Finset.union_comm] at h9
    have := hSk j
    omega

end SparseDictionary
