module

public import Sparse.Quadratic

/-!
# A list of `m ⌈16 √m⌉` codes for `k = 2`

The supports are the edges of a cycle, and every edge is used by many codes.
-/

@[expose] public section

namespace SparseDictionary

open scoped Matrix

variable {m N : ℕ}

/-- Two generic pairs of numbers are not proportional. -/
theorem mul_ne_mul_of_generic {U : Type} [Fintype U] [DecidableEq U] {c : U → ℝ}
    (hc : AlgebraicIndependent ℚ c) {p q p' q' : U} (h1 : q ≠ p) (h2 : p' ≠ p) (h3 : q' ≠ p) :
    c p * c q' ≠ c p' * c q := by
  intro h
  have h5 : c p = c p' * c q / c q' := by
    rw [eq_div_iff (hc.linearIndependent.ne_zero q')]; exact h
  have h6 := card_le_of_mem_adjoin hc ∅ {p} fun i hi ↦ by
    obtain rfl := Finset.mem_singleton.1 hi
    have hm : ∀ j, j ≠ i → c j ∈ IntermediateField.adjoin ℚ
        (((∅ : Finset ℝ) : Set ℝ) ∪ c '' {j | j ∉ ({i} : Finset U)}) := fun j hj ↦
      IntermediateField.subset_adjoin _ _ (Or.inr ⟨j, by simpa using hj, rfl⟩)
    rw [h5]
    exact div_mem (mul_mem (hm _ h2) (hm _ h1)) (hm _ h3)
  simp at h6

variable {A B : Matrix (Fin 4) (Fin m) ℝ} {S : Fin N → Finset (Fin m)} {hS : ∀ j, (S j).card ≤ 2}
  {c : Fin N × Fin m → ℝ}

/-- Few codes with the support `{p, q}` can be explained without the plane of columns `p`, `q`. -/
theorem card_bad_codes_le (hA : SparkCondition 2 A) (hc : AlgebraicIndependent ℚ c)
    (z : Fin N → Fin m → ℝ) (T : Fin N → Finset (Fin m)) (hT : ∀ j i, i ∈ T j ↔ z j i ≠ 0)
    (hTc : ∀ j, (T j).card ≤ 2) (hz : ∀ j, B *ᵥ z j = A *ᵥ (code S hS c j).val)
    (U : Finset (Fin m)) (hU : ∀ t, t ∈ U ↔ ∀ i, ¬ Matches A B t i) {p q : Fin m} (hpq : p ≠ q)
    (V : Finset (Fin N)) (hV : ∀ j ∈ V, S j = {p, q})
    (hbad : ∀ j ∈ V, ¬ SpannedBy A B {p, q} (T j)) : V.card ≤ 5 * U.card + 8 := by
  classical
  have hcz : ∀ e, c e ≠ 0 := fun e ↦ hc.linearIndependent.ne_zero e
  have hzB : ∀ j ∈ V, ∑ l ∈ T j, z j l • B.col l = c (j, p) • A.col p + c (j, q) • A.col q := by
    intro j hj
    have := hz j
    rw [mulVec_code, hV j hj, Finset.sum_pair hpq, mulVec_eq_sum_smul_col] at this
    rw [← this]
    exact Finset.sum_subset (Finset.subset_univ _) fun l _ hl ↦ by
      rw [not_not.1 (mt (hT j l).2 hl), zero_smul]
  have hspan : ∀ j, A.col p ∈ Submodule.span ℝ (B.col '' T j) →
      A.col q ∈ Submodule.span ℝ (B.col '' T j) → SpannedBy A B {p, q} (T j) := by
    intro j hp hq i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> assumption
  -- some column is unmatched
  have h1 : ∀ j ∈ V, ∃ b ∈ T j, b ∈ U := by
    intro j hj
    by_contra hcon
    push Not at hcon
    have hm : ∀ l ∈ T j, ∃ i, Matches A B l i := fun l hl ↦ by
      simpa [hU] using hcon l hl
    choose! f d hd hf using hm
    have h2 : (∑ l ∈ T j, (z j l * d l) • (Pi.single (f l) 1 : Fin m → ℝ)) =
        (code S hS c j).val := by
      refine hA _ _ (isSparse_of_subset ((T j).image f) (Finset.card_image_le.trans (hTc j))
        fun i hi ↦ ?_) (code S hS c j).2 ?_
      · rw [Finset.sum_apply]
        refine Finset.sum_eq_zero fun l hl ↦ ?_
        rw [Pi.smul_apply, Pi.single_eq_of_ne (fun h ↦ hi (by rw [h]; exact Finset.mem_image_of_mem _ hl)),
          smul_zero]
      · rw [Matrix.mulVec_sum, mulVec_code, hV j hj, Finset.sum_pair hpq, ← hzB j hj]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        rw [Matrix.mulVec_smul, Matrix.mulVec_single_one, hf l hl, smul_smul]
    have h3 : ∀ i, (code S hS c j).val i ≠ 0 → A.col i ∈ Submodule.span ℝ (B.col '' T j) := by
      intro i hi
      rw [← h2, Finset.sum_apply] at hi
      obtain ⟨l, hl, hl0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
      have : i = f l := by
        by_contra h
        exact hl0 (by rw [Pi.smul_apply, Pi.single_eq_of_ne h, smul_zero])
      rw [this, show A.col (f l) = (d l)⁻¹ • B.col l by rw [hf l hl, inv_smul_smul₀ (hd l hl)]]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, hl, rfl⟩)
    exact hbad j hj (hspan j (h3 p (by simp [code, hV j hj, hcz]))
      (h3 q (by simp [code, hV j hj, hcz])))
  -- codes that use only unmatched columns
  set V1 := V.filter fun j ↦ T j ⊆ U with hV1
  set V2 := V.filter fun j ↦ ¬ T j ⊆ U with hV2
  have h2 : V1.card ≤ 4 * U.card + 8 := by
    set G : Finset ℝ := (Finset.univ ×ˢ U).image (fun e : Fin 4 × Fin m ↦ B e.1 e.2) ∪
      (Finset.univ ×ˢ {p, q}).image (fun e : Fin 4 × Fin m ↦ A e.1 e.2) with hG
    have hGc : G.card ≤ 4 * U.card + 8 := by
      refine (Finset.card_union_le _ _).trans (add_le_add ?_ ?_)
      · exact Finset.card_image_le.trans (by simp)
      · exact Finset.card_image_le.trans (by simp [Finset.card_pair hpq])
    refine (card_le_of_notMem_span hc G (fun i ↦ if i ∈ ({p, q} : Finset (Fin m)) then A.col i else 0)
      (fun i r ↦ ?_) S (fun j ↦ B.col '' (T j ∩ U : Finset (Fin m))) ?_ V1 (fun j hj ↦ ?_)
      fun j hj ↦ ?_).trans hGc
    · split_ifs with h
      · refine IntermediateField.subset_adjoin _ _ (Finset.mem_union_right _
          (Finset.mem_image.2 ⟨(r, i), ?_, rfl⟩))
        exact Finset.mem_product.2 ⟨Finset.mem_univ _, h⟩
      · exact zero_mem _
    · rintro j _ ⟨i, hi, rfl⟩ r
      refine IntermediateField.subset_adjoin _ _ (Finset.mem_union_left _
        (Finset.mem_image.2 ⟨(r, i), ?_, rfl⟩))
      exact Finset.mem_product.2 ⟨Finset.mem_univ _, (Finset.mem_inter.1 hi).2⟩
    · obtain ⟨hjV, hjU⟩ := Finset.mem_filter.1 hj
      rw [Finset.inter_eq_left.2 hjU]
      have : ∑ i ∈ S j, c (j, i) • (if i ∈ ({p, q} : Finset (Fin m)) then A.col i else 0) =
          ∑ l ∈ T j, z j l • B.col l := by
        rw [hzB j hjV, hV j hjV, Finset.sum_pair hpq]
        simp
      rw [this]
      exact sum_mem fun l hl ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, hl, rfl⟩)
    · obtain ⟨hjV, hjU⟩ := Finset.mem_filter.1 hj
      rw [Finset.inter_eq_left.2 hjU]
      have := hbad j hjV
      simp only [SpannedBy, not_forall] at this
      obtain ⟨i, hi, h⟩ := this
      exact ⟨i, hV j hjV ▸ hi, by simpa only [hi, ite_true] using h⟩
  -- codes that use one matched column
  have h3 : V2.card ≤ U.card := by
    have hex : ∀ j ∈ V2, ∃ b ∈ U, ∃ i : Fin m, ∃ e y : ℝ, y ≠ 0 ∧ i ≠ p ∧ i ≠ q ∧
        y • B.col b = c (j, p) • A.col p + c (j, q) • A.col q + e • A.col i := by
      intro j hj
      obtain ⟨hjV, hjU⟩ := Finset.mem_filter.1 hj
      obtain ⟨b, hbT, hbU⟩ := h1 j hjV
      obtain ⟨l, hlT, hlU⟩ := Finset.not_subset.1 hjU
      have hbl : b ≠ l := fun h ↦ hlU (h ▸ hbU)
      have hTj : T j = {b, l} := by
        symm
        refine Finset.eq_of_subset_of_card_le (fun i hi ↦ ?_) (by
          rw [Finset.card_pair hbl]; exact hTc j)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> assumption
      obtain ⟨i, d, hd, hdl⟩ : ∃ i, Matches A B l i := by simpa [hU] using hlU
      have h4 := hzB j hjV
      rw [hTj, Finset.sum_pair hbl, hdl, smul_smul] at h4
      have hbm : B.col b ∈ Submodule.span ℝ (B.col '' T j) :=
        Submodule.subset_span ⟨b, hbT, rfl⟩
      have him : A.col i ∈ Submodule.span ℝ (B.col '' T j) := by
        rw [show A.col i = d⁻¹ • B.col l by rw [hdl, inv_smul_smul₀ hd]]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, hlT, rfl⟩)
      have hsum : c (j, p) • A.col p + c (j, q) • A.col q ∈ Submodule.span ℝ (B.col '' T j) := by
        rw [← h4]
        exact add_mem (Submodule.smul_mem _ _ hbm) (Submodule.smul_mem _ _ him)
      refine ⟨b, hbU, i, - (z j l * d), z j b, (hT j b).1 hbT, ?_, ?_, ?_⟩
      · rintro rfl
        refine hbad j hjV (hspan j him ?_)
        rw [← Submodule.smul_mem_iff _ (hcz (j, q))]
        simpa using sub_mem hsum (Submodule.smul_mem _ (c (j, i)) him)
      · rintro rfl
        refine hbad j hjV (hspan j ?_ him)
        rw [← Submodule.smul_mem_iff _ (hcz (j, p))]
        simpa using sub_mem hsum (Submodule.smul_mem _ (c (j, i)) him)
      · rw [← h4, neg_smul, add_neg_cancel_right]
    have : Nonempty (Fin m) := ⟨p⟩
    choose! f hfU i e y hy hip hiq h4 using hex
    refine Finset.card_le_card_of_injOn f hfU fun j hj j' hj' hjj ↦ ?_
    by_contra hne
    have e1 := h4 j hj
    have e2 := h4 j' hj'
    rw [show f j = f j' from hjj] at e1
    have hw := hA.eq_zero (w := y j' • (Pi.single p (c (j, p)) + Pi.single q (c (j, q)) +
        Pi.single (i j) (e j)) - y j • (Pi.single p (c (j', p)) + Pi.single q (c (j', q)) +
        Pi.single (i j') (e j'))) {p, q, i j, i j'} Finset.card_le_four (fun l hl ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      simp [hl]) (by
      have hs : ∀ l (a : ℝ), A *ᵥ Pi.single l a = a • A.col l := fun l a ↦ by
        ext r; simp [mul_comm]
      simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_add, hs]
      rw [← e1, ← e2, smul_smul, smul_smul, mul_comm, sub_self])
    have w1 := congrFun hw p
    have w2 := congrFun hw q
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.single_eq_same, smul_eq_mul,
      Pi.single_eq_of_ne hpq, Pi.single_eq_of_ne hpq.symm, Pi.single_eq_of_ne (hip j hj).symm,
      Pi.single_eq_of_ne (hip j' hj').symm, Pi.single_eq_of_ne (hiq j hj).symm,
      Pi.single_eq_of_ne (hiq j' hj').symm, Pi.zero_apply, add_zero, zero_add] at w1 w2
    refine mul_ne_mul_of_generic hc (p := (j, p)) (q := (j, q)) (p' := (j', p)) (q' := (j', q))
      (by simp [hpq.symm]) (by simp [Ne.symm hne]) (by simp [Ne.symm hne]) ?_
    refine mul_left_cancel₀ (mul_ne_zero (hy j hj) (hy j' hj')) ?_
    linear_combination (y j * c (j', q)) * w1 - (y j * c (j', p)) * w2
  have h4 : V1.card + V2.card = V.card := Finset.card_filter_add_card_filter_not _
  omega

/-- For `k = 2`, some list of at most `m ⌈16 √m⌉` codes works for every dictionary with the
spark condition. -/
theorem two_sparse_upper_bound (n m : ℕ)
    (hm : 4 ≤ m) (hn : 4 ≤ n) :
    ∃ N : ℕ,
      (N : ℝ) ≤ (m : ℝ) * (⌈16 * Real.sqrt m⌉₊ : ℝ) ∧
      ∃ x : Fin N → Code m 2, WorksForEverySpark n x := by
  classical
  have : NeZero m := ⟨by omega⟩
  set H := ⌈16 * Real.sqrt m⌉₊ with hH
  have hH1 : 16 * Real.sqrt m ≤ H := Nat.le_ceil _
  have hH2 : 256 * m ≤ H ^ 2 := by
    have h1 : (16 * Real.sqrt m) ^ 2 ≤ (H : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hH1 2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at h1
    have : (256 : ℝ) * m ≤ (H : ℝ) ^ 2 := by linarith
    exact_mod_cast this
  have hH32 : 32 ≤ H := by nlinarith
  have hsucc : ∀ i : Fin m, i + 1 ≠ i := fun i h ↦ by
    have := congrArg Fin.val (left_eq_add.1 h.symm)
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)] at this
    simp at this
  have hsucc2 : ∀ i : Fin m, i + 1 + 1 ≠ i := fun i h ↦ by
    rw [add_assoc] at h
    have := congrArg Fin.val (left_eq_add.1 h.symm)
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m),
      Nat.mod_eq_of_lt (by omega)] at this
    simp at this
  set e := finProdFinEquiv (m := m) (n := H)
  set F : Fin m → Finset (Fin m) := fun i ↦ {i, i + 1} with hF
  have hFc : ∀ i, (F i).card = 2 := fun i ↦ Finset.card_pair (hsucc i).symm
  have hFi : ∀ i, (Finset.univ.filter fun s ↦ i ∈ F s) = {i, i - 1} := fun i ↦ by
    ext s; simp [hF, eq_sub_iff_add_eq, eq_comm]
  have hne : ∀ i : Fin m, i ≠ i - 1 := fun i h ↦ hsucc (i - 1) (by rw [sub_add_cancel]; exact h)
  set S : Fin (m * H) → Finset (Fin m) := fun j ↦ F (e.symm j).1 with hS
  obtain ⟨c, hc⟩ := exists_algebraicIndependent_rat (Fin (m * H) × Fin m)
  refine ⟨m * H, by push_cast; exact le_rfl, code S (fun j ↦ (hFc _).le) c,
    WorksForEverySpark.of_two_mul (fun h ↦ eq_zero_of_dotProduct_code (by omega) hc
      (fun i ↦ ?_) h) fun A hA B z hz ↦ ?_⟩
  · refine le_trans ?_ (Finset.card_le_card_of_injOn (s := Finset.univ)
      (fun a : Fin H ↦ e (i, a)) (fun a _ ↦ by simp [hS, hF]) fun a _ b _ h ↦ by simpa using h)
    simp; omega
  choose T hTk hT using fun j ↦ (z j).2.exists_finset
  -- the edges that are explained by two columns of `B`
  set good : Finset (Fin m) := Finset.univ.filter fun s ↦
    ∃ T : Finset (Fin m), T.card ≤ 2 ∧ SpannedBy A B (F s) T with hgood
  have hgood' : ∀ s, ∃ T : Finset (Fin m), s ∈ good → T.card ≤ 2 ∧ SpannedBy A B (F s) T :=
    fun s ↦ by
      by_cases h : s ∈ good
      · obtain ⟨T, hT⟩ := (Finset.mem_filter.1 h).2
        exact ⟨T, fun _ ↦ hT⟩
      · exact ⟨∅, fun h' ↦ (h h').elim⟩
  choose T' hT' using hgood'
  have hpair : ∀ i i' : Fin m, i ≠ i' → (good.filter fun s ↦ i ∈ F s ∧ i' ∈ F s).card ≤ 1 := by
    intro i i' hii
    refine Finset.card_le_one.2 fun s hs s' hs' ↦ ?_
    simp only [hF, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hs hs'
    obtain ⟨-, h1, h2⟩ := hs
    obtain ⟨-, h3, h4⟩ := hs'
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with h3 | h3 <;>
      rcases h4 with h4 | h4 <;> simp_all
  by_cases hall : good = Finset.univ
  · refine conclusion_of_matches hA (by omega) (exists_matches hA (by omega) hFc Finset.univ
      (fun s _ ↦ hT' s (hall ▸ Finset.mem_univ s)) 1 (hall ▸ hpair) fun i ↦ ?_) _ z hz
    rw [hFi, Finset.card_pair (hne i)]; omega
  exfalso
  set t := goodᶜ.card with ht
  have ht1 : 1 ≤ t := by
    rw [Nat.one_le_iff_ne_zero, ht, Ne, Finset.card_eq_zero, Finset.compl_eq_empty_iff]
    exact hall
  have hbad : ∀ s ∈ goodᶜ, ∀ a, ¬ SpannedBy A B (F s) (T (e (s, a))) := fun s hs a h ↦ by
    simp only [hgood, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
      not_exists] at hs
    exact hs _ ⟨hTk _, h⟩
  -- there are few bad edges
  have h1 : t * H ≤ 8 * m := by
    have := card_not_spannedBy_le hc (T := T) (fun j i hi ↦ by simpa [hT] using hi) hz
      ((goodᶜ ×ˢ Finset.univ).map e.toEmbedding) fun j hj ↦ by
        obtain ⟨⟨s, a⟩, hs, rfl⟩ := Finset.mem_map.1 hj
        simpa [hS] using hbad s (Finset.mem_product.1 hs).1 a
    rw [Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_fin, ← ht] at this
    omega
  -- so few columns are unmatched
  set M : Finset (Fin m) := Finset.univ.filter fun i ↦ ∀ t, ¬ Matches A B t i with hM
  set U : Finset (Fin m) := Finset.univ.filter fun t ↦ ∀ i, ¬ Matches A B t i with hU
  have h2 : U.card ≤ 2 * t := by
    refine (card_unmatched_le (B := B) hA (by omega) M U (by simp [hM]) (by simp [hU])).trans ?_
    have h3 := sum_card_missing_le hA (by omega) hFc good (fun s hs ↦ hT' s hs) 1 hpair M
      (by simp [hM])
    have h4 : ∑ s, (F s ∩ M).card = 2 * M.card := by
      have : ∑ s, (F s ∩ M).card = ∑ i ∈ M, (Finset.univ.filter fun s ↦ i ∈ F s).card := by
        simp_rw [Finset.card_filter, Finset.sum_comm (s := M), ← Finset.card_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 1; ext t; simp [and_comm]
      rw [this, Finset.sum_congr rfl fun i _ ↦ by rw [hFi, Finset.card_pair (hne i)]]
      simp [mul_comm]
    have h5 : ∑ s ∈ goodᶜ, (F s ∩ M).card ≤ t * 2 := Finset.sum_le_card_nsmul _ _ _ fun s _ ↦
      (Finset.card_le_card Finset.inter_subset_left).trans (hFc s).le
    have h6 := Finset.sum_add_sum_compl good fun s ↦ (F s ∩ M).card
    omega
  -- so a bad edge has few codes
  obtain ⟨s, hs⟩ := Finset.card_pos.1 ht1
  have h3 := card_bad_codes_le hA hc (fun j ↦ (z j).val) T hT hTk hz U (by simp [hU])
    (hsucc s).symm (Finset.univ.map ⟨fun a : Fin H ↦ e (s, a), fun a b h ↦ by simpa using h⟩)
    (fun j hj ↦ by
      obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hj
      change F (e.symm (e (s, a))).1 = _
      rw [Equiv.symm_apply_apply])
    fun j hj ↦ by
      obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hj
      exact hbad s hs a
  rw [Finset.card_map, Finset.card_univ, Fintype.card_fin] at h3
  have h4 : H ≤ 10 * t + 8 := by omega
  nlinarith

end SparseDictionary
