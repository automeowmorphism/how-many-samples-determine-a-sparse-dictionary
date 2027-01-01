module

public import Sparse.Block
public import Sparse.Codes

/-!
# Relations between two dictionaries

Let `B` be a competitor of `A`, and let `M` be the set of columns of `A` that don't occur in `B`.
We may assume that `A` and `B` agree outside `M`. Every code gives a relation `A u = B v` where `v`
is supported on `M`. We bound the number of codes for which `u` has few nonzero entries.
-/

@[expose] public section

namespace SparseDictionary

open scoped Matrix

variable {n m k N : ℕ} {A B : Matrix (Fin n) (Fin m) ℝ}

/-- We may assume that the common columns of `A` and `B` have the same place and scale. -/
theorem exists_normalized (hA : SparkCondition k A) (hk : 1 ≤ k) (z : Fin N → Code m k) :
    ∃ (B' : Matrix (Fin n) (Fin m) ℝ) (z' : Fin N → Code m k),
      (∀ j, B' *ᵥ (z' j).val = B *ᵥ (z j).val) ∧
      (∀ i, (∃ t, Matches A B t i) → B'.col i = A.col i) ∧
      ∀ t i, Matches A B' t i → ∃ t', Matches A B t' i := by
  classical
  have hex : ∀ i : {i // ∃ t, Matches A B t i}, ∃ t, ∃ c : ℝ, c ≠ 0 ∧ B.col t = c • A.col i :=
    fun i ↦ i.2
  choose f c hc hf using hex
  have hfi : Function.Injective f := fun i j hij ↦ Subtype.ext
    (Matches.unique (B := B) (t := f i) hA hk ⟨c i, hc i, hf i⟩ ⟨c j, hc j, by rw [hij, hf j]⟩)
  set σ : Equiv.Perm (Fin m) := (Equiv.ofInjective f hfi).extendSubtype with hσ
  have hσf : ∀ i (hi : ∃ t, Matches A B t i), σ i = f ⟨i, hi⟩ := fun i hi ↦
    Equiv.extendSubtype_apply_of_mem _ i hi
  set d : Fin m → ℝ := fun i ↦ if hi : ∃ t, Matches A B t i then (c ⟨i, hi⟩)⁻¹ else 1 with hd
  have hd0 : ∀ i, d i ≠ 0 := fun i ↦ by
    by_cases hi : ∃ t, Matches A B t i
    · simp only [hd, hi, dite_true]; exact inv_ne_zero (hc _)
    · simp [hd, hi]
  set B' : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun r i ↦ d i * B r (σ i) with hB'
  have hcol : ∀ i, B'.col i = d i • B.col (σ i) := fun i ↦ rfl
  refine ⟨B', fun j ↦ ⟨fun i ↦ (d i)⁻¹ * (z j).val (σ i), ?_⟩, fun j ↦ ?_, fun i hi ↦ ?_,
    fun t i ⟨e, he, h⟩ ↦ ⟨σ t, (d t)⁻¹ * e, mul_ne_zero (inv_ne_zero (hd0 t)) he, ?_⟩⟩
  · obtain ⟨S, hS, hS'⟩ := (z j).2.exists_finset
    refine isSparse_of_subset (S.map σ.symm.toEmbedding) (by simpa using hS) fun i hi ↦ ?_
    have : (z j).val (σ i) = 0 := by
      by_contra h0
      exact hi (Finset.mem_map.2 ⟨σ i, (hS' _).2 h0, by simp⟩)
    rw [this, mul_zero]
  · rw [mulVec_eq_sum_smul_col, mulVec_eq_sum_smul_col,
      ← Equiv.sum_comp σ fun i ↦ (z j).val i • B.col i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hcol, smul_smul, mul_right_comm, inv_mul_cancel₀ (hd0 i), one_mul]
  · rw [hcol, hσf i hi, hf ⟨i, hi⟩, smul_smul]
    simp only [hd, hi, dite_true]
    rw [inv_mul_cancel₀ (hc _), one_smul]
  · rw [hcol] at h
    rw [mul_smul, ← h, inv_smul_smul₀ (hd0 t)]

/-- A set of vectors contains a part that is independent modulo `W` and spans the same. -/
theorem exists_independent_part {V : Type} [AddCommGroup V] [Module ℝ V] (a : Fin m → V)
    (W : Set V) (S : Finset (Fin m)) : ∃ I ⊆ S,
      (∀ i ∈ I, a i ∉ Submodule.span ℝ (W ∪ a '' (I \ {i} : Set (Fin m)))) ∧
      ∀ i ∈ S, a i ∈ Submodule.span ℝ (W ∪ a '' I) := by
  classical
  set F : Finset (Finset (Fin m)) := S.powerset.filter fun I : Finset (Fin m) ↦ ∀ i ∈ S, a i ∈ Submodule.span ℝ (W ∪ a '' I) with hF
  have hS : S ∈ F := Finset.mem_filter.2 ⟨Finset.mem_powerset_self S, fun i hi ↦
    Submodule.subset_span (Or.inr ⟨i, hi, rfl⟩)⟩
  obtain ⟨I, hI, hmin⟩ := F.exists_min_image Finset.card ⟨S, hS⟩
  obtain ⟨hIS, hspan⟩ := Finset.mem_filter.1 hI
  refine ⟨I, Finset.mem_powerset.1 hIS, fun i hi h ↦ ?_, hspan⟩
  have h1 : I.erase i ∈ F := by
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2
      ((Finset.erase_subset _ _).trans (Finset.mem_powerset.1 hIS)), fun i' hi' ↦ ?_⟩
    refine Submodule.span_le.2 ?_ (hspan i' hi')
    rintro _ (hw | ⟨l, hl, rfl⟩)
    · exact Submodule.subset_span (Or.inl hw)
    · by_cases hli : l = i
      · rw [hli]; simpa using h
      · exact Submodule.subset_span (Or.inr ⟨l, by simpa [hli] using hl, rfl⟩)
  have := hmin _ h1
  rw [Finset.card_erase_of_mem hi] at this
  have := Finset.card_pos.2 ⟨i, hi⟩
  omega

/-- More than `|M|` relations with few entries have a common linear relation. -/
theorem exists_common_relation (hA : SparkCondition k A) {ι : Type} (J : Finset ι)
    (M : Finset (Fin m)) (hJ : M.card < J.card) (u v : ι → Fin m → ℝ)
    (huv : ∀ j ∈ J, A *ᵥ u j = B *ᵥ v j) (hv : ∀ j ∈ J, supp (v j) ⊆ M) (X : Finset (Fin m))
    (hX : X.card ≤ 2 * k) (hu : ∀ j ∈ J, supp (u j) ⊆ X) :
    ∃ c : ι → ℝ, (∃ j ∈ J, c j ≠ 0) ∧ ∑ j ∈ J, c j • u j = 0 ∧ ∑ j ∈ J, c j • v j = 0 := by
  classical
  obtain ⟨c, hc, hc0⟩ : ∃ c : J → ℝ, (∀ i : M, ∑ j, c j * v j i = 0) ∧ c ≠ 0 := by
    have := LinearMap.ker_ne_bot_of_finrank_lt
      (f := (Matrix.of fun (i : M) (j : J) ↦ v j i).mulVecLin) (by simpa using hJ)
    obtain ⟨c, hc, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
    refine ⟨c, fun i ↦ ?_, h0⟩
    have := congrFun (LinearMap.mem_ker.1 hc) i
    simpa [Matrix.mulVec, dotProduct, mul_comm] using this
  set c' : ι → ℝ := fun j ↦ if h : j ∈ J then c ⟨j, h⟩ else 0 with hc'
  have hcc : ∀ j : J, c' j = c j := fun j ↦ by simp [hc']
  have h1 : ∑ j ∈ J, c' j • v j = 0 := by
    ext i
    by_cases hi : i ∈ M
    · refine Eq.trans ?_ (hc ⟨i, hi⟩)
      rw [Finset.sum_apply, ← Finset.sum_coe_sort J]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Pi.smul_apply, hcc, smul_eq_mul]
    · rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have : v j i = 0 := by
        by_contra h; exact hi (hv j hj (mem_supp.2 h))
      rw [Pi.smul_apply, this, smul_zero]
  refine ⟨c', ?_, ?_, h1⟩
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 hc0
    exact ⟨j, j.2, by rw [hcc]; exact hj⟩
  · refine hA.eq_zero X hX (fun i hi ↦ ?_) ?_
    · rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have : u j i = 0 := by
        by_contra h; exact hi (hu j hj (mem_supp.2 h))
      rw [Pi.smul_apply, this, smul_zero]
    · rw [Matrix.mulVec_sum]
      calc _ = ∑ j ∈ J, B *ᵥ (c' j • v j) := Finset.sum_congr rfl fun j hj ↦ by
            rw [Matrix.mulVec_smul, Matrix.mulVec_smul, huv j hj]
        _ = 0 := by rw [← Matrix.mulVec_sum, h1, Matrix.mulVec_zero]

/-- A vector is short if it has few nonzero entries, measured with the size `r` of `M`. -/
def Short (k r : ℕ) (u : Fin m → ℝ) : Prop :=
  (supp u).card ≤ 8192 * r ∨ 2 * r * (supp u).card ≤ k

/-- The span of all short relations is defined by few numbers. -/
theorem exists_short_basis (hA : SparkCondition k A) (hkm : 2 * k ≤ m) (M : Finset (Fin m))
    (hM : 1 ≤ M.card) :
    ∃ (T : Set (Fin m ⊕ Fin m → ℝ)) (G : Finset ℝ), G.card ≤ 16386 * m * M.card ∧
      (∀ p ∈ T, A *ᵥ (p ∘ Sum.inl) = B *ᵥ (p ∘ Sum.inr)) ∧
      (∀ p ∈ T, ∀ i, p i ∈ IntermediateField.adjoin ℚ (G : Set ℝ)) ∧
      ∀ p : Fin m ⊕ Fin m → ℝ, A *ᵥ (p ∘ Sum.inl) = B *ᵥ (p ∘ Sum.inr) →
        supp (p ∘ Sum.inr) ⊆ M → Short k M.card (p ∘ Sum.inl) → p ∈ Submodule.span ℝ T := by
  classical
  set r := M.card with hr
  set R : Set (Fin m ⊕ Fin m → ℝ) := {p | A *ᵥ (p ∘ Sum.inl) = B *ᵥ (p ∘ Sum.inr) ∧
    supp (p ∘ Sum.inr) ⊆ M ∧ Short k r (p ∘ Sum.inl)} with hR
  obtain ⟨T, hTR, hTc, hTs, hTi⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℝ R
  have hrm : r ≤ m := by simpa using Finset.card_le_univ M
  set G : Finset ℝ := T.biUnion fun p ↦ (Finset.univ.filter (p · ≠ 0)).image p with hG
  have hent : ∀ p ∈ T, ((Finset.univ.filter (p · ≠ 0)).image p).card ≤
      (supp (p ∘ Sum.inl)).card + r := by
    intro p hp
    refine Finset.card_image_le.trans ?_
    have : Finset.univ.filter (p · ≠ 0) =
        (supp (p ∘ Sum.inl)).disjSum (supp (p ∘ Sum.inr)) := by
      ext i; rcases i with i | i <;> simp
    rw [this, Finset.card_disjSum]
    exact Nat.add_le_add_left (Finset.card_le_card (hTR hp).2.1) _
  refine ⟨T, G, ?_, fun p hp ↦ (hTR hp).1, fun p hp i ↦ ?_, fun p h1 h2 h3 ↦ ?_⟩
  · by_cases hkr : k ≤ 16384 * r ^ 2
    · -- every short vector has at most `8192 r` entries
      have h1 : T.card ≤ 2 * m := by
        rw [hTc]
        refine (Submodule.finrank_le _).trans ?_
        simp [two_mul]
      have h2 : G.card ≤ T.card * (8192 * r + r) := Finset.card_biUnion_le_card_mul _ _ _
        fun p hp ↦ (hent p hp).trans (Nat.add_le_add_right (by
          rcases (hTR hp).2.2 with h | h
          · exact h
          · have h3 : 2 * r * (supp (p ∘ Sum.inl)).card ≤ 2 * r * (8192 * r) := by
              refine h.trans (hkr.trans (le_of_eq (by ring)))
            exact Nat.le_of_mul_le_mul_left h3 (by omega)) _)
      calc G.card ≤ T.card * (8192 * r + r) := h2
        _ ≤ 2 * m * (8192 * r + r) := Nat.mul_le_mul_right _ h1
        _ = 16386 * m * r := by ring
    · -- there are at most `r` independent short relations
      push Not at hkr
      have hs : ∀ p ∈ T, 2 * r * (supp (p ∘ Sum.inl)).card ≤ k := fun p hp ↦ by
        rcases (hTR hp).2.2 with h | h
        · calc 2 * r * (supp (p ∘ Sum.inl)).card ≤ 2 * r * (8192 * r) := Nat.mul_le_mul_left _ h
            _ = 16384 * r ^ 2 := by ring
            _ ≤ k := hkr.le
        · exact h
      have h1 : T.card ≤ r := by
        by_contra h
        push Not at h
        obtain ⟨J, hJT, hJ⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt h)
        obtain ⟨c, ⟨p, hp, hcp⟩, hcu, hcv⟩ := exists_common_relation (B := B) hA J M (by omega)
          (fun p ↦ p ∘ Sum.inl) (fun p ↦ p ∘ Sum.inr) (fun p hp ↦ (hTR (hJT hp)).1)
          (fun p hp ↦ (hTR (hJT hp)).2.1) (J.biUnion fun p ↦ supp (p ∘ Sum.inl))
          (by
            have h2 : 2 * r * ∑ p ∈ J, (supp (p ∘ Sum.inl)).card ≤ J.card * k := by
              rw [Finset.mul_sum]
              exact Finset.sum_le_card_nsmul _ _ _ fun p hp ↦ hs p (hJT hp)
            have h3 : J.card * k ≤ 2 * r * (2 * k) := by
              rw [hJ]; nlinarith
            exact Finset.card_biUnion_le.trans
              (Nat.le_of_mul_le_mul_left (h2.trans h3) (by omega)))
          fun p hp ↦ Finset.subset_biUnion_of_mem (fun p : Fin m ⊕ Fin m → ℝ ↦
            supp (p ∘ Sum.inl)) hp
        refine hcp ((linearIndepOn_finset_iff.1 (hTi.mono (Finset.coe_subset.2 hJT))) c ?_ p hp)
        ext i
        rcases i with i | i
        · have := congrFun hcu i
          simpa [Finset.sum_apply] using this
        · have := congrFun hcv i
          simpa [Finset.sum_apply] using this
      have h2 : 2 * r * G.card ≤ 2 * r * (16386 * m * r) := by
        have h3 : G.card ≤ ∑ p ∈ T, ((supp (p ∘ Sum.inl)).card + r) :=
          Finset.card_biUnion_le.trans (Finset.sum_le_sum hent)
        have h4 : ∑ p ∈ T, 2 * r * ((supp (p ∘ Sum.inl)).card + r) ≤ T.card * (k + 2 * r * r) :=
          Finset.sum_le_card_nsmul _ _ _ fun p hp ↦ by
            rw [mul_add]; exact Nat.add_le_add_right (hs p hp) _
        rw [← Finset.mul_sum] at h4
        calc 2 * r * G.card ≤ T.card * (k + 2 * r * r) := (Nat.mul_le_mul_left _ h3).trans h4
          _ ≤ r * (k + 2 * r * r) := Nat.mul_le_mul_right _ h1
          _ ≤ r * (m * r + 2 * m * r) := by
            gcongr
            nlinarith
          _ ≤ _ := by nlinarith [Nat.zero_le (r * m * r)]
      exact Nat.le_of_mul_le_mul_left h2 (by omega)
  · by_cases h : p i = 0
    · rw [h]; exact zero_mem _
    · exact IntermediateField.subset_adjoin _ _ (Finset.mem_biUnion.2
        ⟨p, hp, Finset.mem_image.2 ⟨i, by simpa using h, rfl⟩⟩)
  · rw [hTs]
    exact Submodule.subset_span ⟨h1, h2, h3⟩

end SparseDictionary
