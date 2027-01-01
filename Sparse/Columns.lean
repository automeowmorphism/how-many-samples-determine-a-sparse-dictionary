module

public import Sparse.Spark

/-!
# Recovering the columns

If a competing dictionary `B` spans enough of the same subspaces as `A`, then every column of `A`
occurs in `B`, up to a nonzero factor. Then `B` is `A` up to order and scale of the columns.
-/

@[expose] public section

namespace SparseDictionary

open scoped Matrix

variable {n m k N : ℕ} {A B : Matrix (Fin n) (Fin m) ℝ}

/-- Column `t` of `B` is a nonzero multiple of column `i` of `A`. -/
def Matches (A B : Matrix (Fin n) (Fin m) ℝ) (t i : Fin m) : Prop :=
  ∃ c : ℝ, c ≠ 0 ∧ B.col t = c • A.col i

/-- The columns of `A` in `S` are spanned by the columns of `B` in `T`. -/
def SpannedBy (A B : Matrix (Fin n) (Fin m) ℝ) (S T : Finset (Fin m)) : Prop :=
  ∀ i ∈ S, A.col i ∈ Submodule.span ℝ (B.col '' T)

theorem Matches.unique (hA : SparkCondition k A) (hk : 1 ≤ k) {t i j : Fin m}
    (hi : Matches A B t i) (hj : Matches A B t j) : i = j := by
  obtain ⟨c, hc, h⟩ := hi
  obtain ⟨d, -, h'⟩ := hj
  exact hA.eq_of_smul_col hk hc (h.symm.trans h')

theorem SpannedBy.span_eq (hA : SparkCondition k A) {S T : Finset (Fin m)} (hS : S.card = k)
    (hT : T.card ≤ k) (h : SpannedBy A B S T) :
    T.card = k ∧ LinearIndepOn ℝ B.col (T : Set (Fin m)) ∧
      ∀ t ∈ T, B.col t ∈ Submodule.span ℝ (A.col '' S) := by
  have hle : Submodule.span ℝ (A.col '' S) ≤ Submodule.span ℝ (B.col '' T) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    exact h i hi
  have hSi := hA.linearIndepOn (S := S) (by omega)
  have h1 : Module.finrank ℝ (Submodule.span ℝ (A.col '' S)) = k := by
    have := finrank_span_eq_card hSi
    rw [← Set.image_eq_range] at this
    simpa [hS] using this
  have h2 : Module.finrank ℝ (Submodule.span ℝ (B.col '' T)) ≤ T.card := by
    classical
    rw [← Finset.coe_image]
    exact (finrank_span_finset_le_card _).trans Finset.card_image_le
  have h3 := Submodule.finrank_mono hle
  have h4 : T.card = k := by omega
  have h5 := Submodule.eq_of_le_of_finrank_eq hle (by omega)
  refine ⟨h4, ?_, fun t ht ↦ h5 ▸ Submodule.subset_span ⟨t, ht, rfl⟩⟩
  rw [LinearIndepOn, linearIndependent_iff_card_le_finrank_span, ← Set.image_eq_range]
  simp only [Finset.coe_sort_coe, Fintype.card_coe, Set.finrank]
  omega

/-- At most as many columns of `B` match nothing as columns of `A` are missing. -/
theorem card_unmatched_le (hA : SparkCondition k A) (hk : 1 ≤ k) (M U : Finset (Fin m))
    (hM : ∀ i, i ∈ M ↔ ∀ t, ¬ Matches A B t i) (hU : ∀ t, t ∈ U ↔ ∀ i, ¬ Matches A B t i) :
    U.card ≤ M.card := by
  classical
  have h : Mᶜ.card ≤ Uᶜ.card := by
    have hex : ∀ i ∈ Mᶜ, ∃ t, Matches A B t i := fun i hi ↦ by
      simpa [hM] using hi
    choose! f hf using hex
    refine Finset.card_le_card_of_injOn f (fun i hi ↦ ?_) (fun i hi j hj hij ↦ ?_)
    · simpa [hU] using ⟨i, hf i hi⟩
    · exact (hf i hi).unique hA hk (hij ▸ hf j hj)
  rw [Finset.card_compl, Finset.card_compl] at h
  have := Finset.card_le_univ U
  have := Finset.card_le_univ M
  omega

/-- The codes whose span is matched meet the missing columns at most `L` times per column. -/
theorem sum_card_missing_le (hA : SparkCondition k A) (hk : 1 ≤ k) {S T : Fin N → Finset (Fin m)}
    (hS : ∀ j, (S j).card = k) (good : Finset (Fin N))
    (hT : ∀ j ∈ good, (T j).card ≤ k ∧ SpannedBy A B (S j) (T j)) (L : ℕ)
    (hL : ∀ i i', i ≠ i' → (good.filter fun j ↦ i ∈ S j ∧ i' ∈ S j).card ≤ L)
    (M : Finset (Fin m)) (hM : ∀ i, i ∈ M ↔ ∀ t, ¬ Matches A B t i) :
    ∑ j ∈ good, (S j ∩ M).card ≤ M.card * L := by
  classical
  set U : Finset (Fin m) := Finset.univ.filter fun t ↦ ∀ i, ¬ Matches A B t i with hU
  have hUM : U.card ≤ M.card := card_unmatched_le (B := B) hA hk M U hM (by simp [hU])
  have h1 : ∀ j ∈ good, (S j ∩ M).card ≤ (T j ∩ U).card := by
    intro j hj
    obtain ⟨hTc, hind, hspan⟩ := (hT j hj).2.span_eq hA (hS j) (hT j hj).1
    have h : (T j \ U).card ≤ (S j \ M).card := by
      have hex : ∀ t ∈ T j \ U, ∃ i, Matches A B t i := fun t ht ↦ by
        simpa [hU] using (Finset.mem_sdiff.1 ht).2
      choose! f hf using hex
      refine Finset.card_le_card_of_injOn f (fun t ht ↦ ?_) (fun t ht t' ht' htt ↦ ?_)
      · have ht0 := Finset.mem_sdiff.1 ht
        refine Finset.mem_sdiff.2 ⟨?_, fun h ↦ (hM _).1 h t (hf t ht)⟩
        obtain ⟨c, hc, hct⟩ := hf t ht
        obtain ⟨u, hu, hut⟩ := mem_span_col_iff.1 (hspan t ht0.1)
        by_contra hfS
        have hz := hA.eq_zero (w := u - Pi.single (f t) c) (insert (f t) (S j))
          ((Finset.card_insert_le _ _).trans (by rw [hS j]; omega))
          (fun i hi ↦ by
            simp only [Finset.mem_insert, not_or] at hi
            simp [hu i hi.2, hi.1])
          (by
            rw [Matrix.mulVec_sub, hut, hct, mulVec_eq_sum_smul_col]
            simp [Pi.single_apply, ite_smul])
        have := congrFun hz (f t)
        simp [hu _ hfS] at this
        exact hc this
      · obtain ⟨c, hc, hct⟩ := hf t ht
        obtain ⟨d, hd, hdt⟩ := hf t' ht'
        by_contra hne
        have hsub : ({t, t'} : Set (Fin m)) ⊆ (T j : Set (Fin m)) := by
          rintro a (rfl | rfl)
          · exact (Finset.mem_sdiff.1 ht).1
          · exact (Finset.mem_sdiff.1 ht').1
        have hpair := hind.mono hsub
        rw [LinearIndepOn.pair_iff _ hne] at hpair
        have := (hpair d (-c) (by
          rw [hct, hdt, ← htt, smul_smul, smul_smul, mul_comm, neg_mul, neg_smul, add_neg_cancel])).1
        exact hd this
    have e1 := Finset.card_sdiff_add_card_inter (T j) U
    have e2 := Finset.card_sdiff_add_card_inter (S j) M
    have := hS j
    omega
  have h2 : ∑ j ∈ good, (T j ∩ U).card = ∑ t ∈ U, (good.filter fun j ↦ t ∈ T j).card := by
    simp_rw [Finset.card_filter, Finset.sum_comm (s := U), ← Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1; ext t; simp [and_comm]
  have h3 : ∀ t ∈ U, (good.filter fun j ↦ t ∈ T j).card ≤ L := by
    intro t ht
    rcases (good.filter fun j ↦ t ∈ T j).eq_empty_or_nonempty with h0 | ⟨j₀, hj₀⟩
    · simp [h0]
    obtain ⟨hj₀g, hj₀t⟩ := Finset.mem_filter.1 hj₀
    obtain ⟨-, hind, hspan⟩ := (hT j₀ hj₀g).2.span_eq hA (hS j₀) (hT j₀ hj₀g).1
    obtain ⟨u, hu, hut⟩ := mem_span_col_iff.1 (hspan t hj₀t)
    have hBt : B.col t ≠ 0 := hind.ne_zero hj₀t
    have hu0 : ∃ i, u i ≠ 0 := by
      by_contra h
      push Not at h
      exact hBt (by rw [← hut, show u = 0 from funext h, Matrix.mulVec_zero])
    obtain ⟨i, hi⟩ := hu0
    have hu1 : ∃ i', i' ≠ i ∧ u i' ≠ 0 := by
      by_contra h
      push Not at h
      refine (Finset.mem_filter.1 ht).2 i ⟨u i, hi, ?_⟩
      rw [← hut, mulVec_eq_sum_smul_col]
      exact Finset.sum_eq_single i (fun b _ hb ↦ by rw [h b hb, zero_smul]) (by simp)
    obtain ⟨i', hne, hi'⟩ := hu1
    refine (Finset.card_le_card fun j hj ↦ ?_).trans (hL i i' hne.symm)
    obtain ⟨hjg, hjt⟩ := Finset.mem_filter.1 hj
    obtain ⟨-, -, hspan'⟩ := (hT j hjg).2.span_eq hA (hS j) (hT j hjg).1
    obtain ⟨v, hv, hvt⟩ := mem_span_col_iff.1 (hspan' t hjt)
    have huv : u = v := hA u v (isSparse_of_subset _ (hS j₀).le hu)
      (isSparse_of_subset _ (hS j).le hv) (hut.trans hvt.symm)
    refine Finset.mem_filter.2 ⟨hjg, ?_, ?_⟩
    · by_contra h; exact hi (huv ▸ hv i h)
    · by_contra h; exact hi' (huv ▸ hv i' h)
  calc ∑ j ∈ good, (S j ∩ M).card ≤ ∑ j ∈ good, (T j ∩ U).card := Finset.sum_le_sum h1
    _ = ∑ t ∈ U, (good.filter fun j ↦ t ∈ T j).card := h2
    _ ≤ U.card * L := by simpa using Finset.sum_le_card_nsmul U _ L h3
    _ ≤ M.card * L := Nat.mul_le_mul_right _ hUM

/-- If every index lies in more than `L` matched supports, every column of `A` occurs in `B`. -/
theorem exists_matches (hA : SparkCondition k A) (hk : 1 ≤ k) {S T : Fin N → Finset (Fin m)}
    (hS : ∀ j, (S j).card = k) (good : Finset (Fin N))
    (hT : ∀ j ∈ good, (T j).card ≤ k ∧ SpannedBy A B (S j) (T j)) (L : ℕ)
    (hL : ∀ i i', i ≠ i' → (good.filter fun j ↦ i ∈ S j ∧ i' ∈ S j).card ≤ L)
    (hdeg : ∀ i, L < (good.filter fun j ↦ i ∈ S j).card) (i : Fin m) :
    ∃ t, Matches A B t i := by
  classical
  by_contra hi
  push Not at hi
  set M : Finset (Fin m) := Finset.univ.filter fun i ↦ ∀ t, ¬ Matches A B t i with hM
  have h1 := sum_card_missing_le hA hk hS good hT L hL M (by simp [hM])
  have h2 : ∑ j ∈ good, (S j ∩ M).card = ∑ i ∈ M, (good.filter fun j ↦ i ∈ S j).card := by
    simp_rw [Finset.card_filter, Finset.sum_comm (s := M), ← Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1; ext t; simp [and_comm]
  have h3 : ∑ i ∈ M, L < ∑ i ∈ M, (good.filter fun j ↦ i ∈ S j).card :=
    Finset.sum_lt_sum_of_nonempty ⟨i, by simpa [hM] using hi⟩ fun i _ ↦ hdeg i
  rw [Finset.sum_const, smul_eq_mul] at h3
  omega

/-- If every column of `A` occurs in `B`, the dictionaries and codes agree up to order and
scale. -/
theorem conclusion_of_matches (hA : SparkCondition k A) (hk : 1 ≤ k)
    (h : ∀ i, ∃ t, Matches A B t i) (x z : Fin N → Code m k)
    (hz : ∀ j, B *ᵥ (z j).val = A *ᵥ (x j).val) :
    ∃ (σ : Equiv.Perm (Fin m)) (d : Fin m → ℝ),
      (∀ i, d i ≠ 0) ∧
      (∀ i r, B r i = A r (σ i) * d i) ∧
      (∀ j i, (z j).val i = (d i)⁻¹ * (x j).val (σ i)) := by
  classical
  choose f hf using h
  have hfi : Function.Injective f := fun i j hij ↦ (hf i).unique hA hk (hij ▸ hf j)
  set τ : Equiv.Perm (Fin m) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfi)
  have hτ : ∀ t, Matches A B t (τ.symm t) := fun t ↦ by
    have := hf (τ.symm t)
    rwa [show f (τ.symm t) = t from τ.apply_symm_apply t] at this
  choose d hd hdB using hτ
  refine ⟨τ.symm, d, hd, fun i r ↦ ?_, fun j i ↦ ?_⟩
  · simpa [mul_comm] using congrFun (hdB i) r
  · set v : Fin m → ℝ := fun l ↦ d (τ l) * (z j).val (τ l) with hv
    have hvs : IsSparse k v := by
      obtain ⟨S, hS, hS'⟩ := (z j).2.exists_finset
      refine isSparse_of_subset (S.map τ.symm.toEmbedding) (by simpa using hS) fun l hl ↦ ?_
      have : (z j).val (τ l) = 0 := by
        by_contra h0
        exact hl (Finset.mem_map.2 ⟨τ l, (hS' _).2 h0, by simp⟩)
      simp [hv, this]
    have hAv : A *ᵥ v = A *ᵥ (x j).val := by
      rw [← hz j, mulVec_eq_sum_smul_col, mulVec_eq_sum_smul_col,
        ← Equiv.sum_comp τ (fun i ↦ (z j).val i • B.col i)]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hdB (τ l), Equiv.symm_apply_apply, smul_smul, mul_comm]
    have := congrFun (hA _ _ hvs (x j).2 hAv) (τ.symm i)
    simp only [hv, Equiv.apply_symm_apply] at this
    rw [← this, inv_mul_cancel_left₀ (hd i)]

end SparseDictionary
