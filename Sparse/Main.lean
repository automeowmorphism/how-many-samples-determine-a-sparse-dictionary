module

public import Sparse.Losses
public import Sparse.Place
public import Sparse.Quadratic

/-!
# The main upper bound
-/

@[expose] public section

namespace SparseDictionary

open scoped Matrix

variable {n m k N : ℕ} {A B : Matrix (Fin n) (Fin m) ℝ}

/-- In one block few codes have a small loss and a long relation. -/
theorem card_long_lt (hA : SparkCondition k A) (M : Finset (Fin m)) (hM : 1 ≤ M.card)
    {S : Fin N → Finset (Fin m)} (X : Finset (Fin m)) (hX : 2 * X.card ≤ 3 * k)
    (C : Finset (Fin N)) (hSX : ∀ j ∈ C, S j ⊆ X)
    (hrank : ∀ r, 1 ≤ r → ∀ D : Submodule ℝ (Fin m → ℝ), Module.finrank ℝ D ≤ r →
      ∀ v : Fin N → Fin m → ℝ, (∀ j, v j ∈ D) → (∀ j, supp (v j) ⊆ X) →
        (C.filter fun j ↦ 4096 * r ≤ (supp (v j)).card ∧
          64 * (supp (v j) \ S j).card ≤ (supp (v j)).card).card < 8 * k)
    (u v : Fin N → Fin m → ℝ) (huv : ∀ j, A *ᵥ u j = B *ᵥ v j) (hv : ∀ j, supp (v j) ⊆ M)
    (loss : Fin N → ℕ) (hu : ∀ j, (supp (u j) \ S j).card ≤ loss j) (V : Finset (Fin N))
    (hVC : V ⊆ C) (hV : ∀ j ∈ V, 256 * M.card * loss j < k ∧ ¬ Short k M.card (u j)) :
    V.card < 8 * k := by
  classical
  set r := M.card with hr
  set w : Fin N → Fin m → ℝ := fun j i ↦ if i ∈ X then u j i else 0 with hw
  have hwX : ∀ j, supp (w j) = supp (u j) ∩ X := fun j ↦ by
    ext i; by_cases hi : i ∈ X <;> simp [hw, hi]
  set D := Submodule.span ℝ (w '' (V : Set (Fin N))) with hD
  have hout : ∀ j ∈ V, (supp (u j) \ X).card ≤ loss j := fun j hj ↦
    (Finset.card_le_card (Finset.sdiff_subset_sdiff subset_rfl (hSX j (hVC hj)))).trans (hu j)
  have hDr : Module.finrank ℝ D ≤ r := by
    by_contra hcon
    push Not at hcon
    obtain ⟨f, hf, -, hfi⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ
      (w '' (V : Set (Fin N)))
    choose g hgV hgf using hf
    obtain ⟨J, -, hJ⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (Fin (Module.finrank ℝ
        (Submodule.span ℝ (w '' (V : Set (Fin N)))))))) (n := r + 1) (by simpa using hcon)
    obtain ⟨c, ⟨q, hq, hcq⟩, hcu, -⟩ := exists_common_relation (B := B) hA J M (by omega)
      (fun q ↦ u (g q)) (fun q ↦ v (g q)) (fun q _ ↦ huv _) (fun q _ ↦ hv _)
      (X ∪ J.biUnion fun q ↦ supp (u (g q)) \ X) (by
        have h1 : (J.biUnion fun q ↦ supp (u (g q)) \ X).card ≤ ∑ q ∈ J, loss (g q) :=
          Finset.card_biUnion_le.trans (Finset.sum_le_sum fun q _ ↦ hout _ (hgV q))
        have h2 : ∑ q ∈ J, 256 * r * loss (g q) ≤ J.card * k :=
          Finset.sum_le_card_nsmul _ _ _ fun q _ ↦ (hV _ (hgV q)).1.le
        rw [← Finset.mul_sum, hJ] at h2
        have h3 : 2 * r * (128 * ∑ q ∈ J, loss (g q)) ≤ 2 * r * k := by nlinarith
        have h4 := Nat.le_of_mul_le_mul_left h3 (by omega)
        have h5 := Finset.card_union_le X (J.biUnion fun q ↦ supp (u (g q)) \ X)
        omega)
      fun q hq i hi ↦ by
        by_cases h : i ∈ X
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨q, hq, by simpa [h] using hi⟩)
    refine hcq (linearIndependent_iff'.1 hfi J c ?_ q hq)
    ext i
    have h1 := congrFun hcu i
    rw [Finset.sum_apply] at h1 ⊢
    by_cases hi : i ∈ X
    · refine Eq.trans (Finset.sum_congr rfl fun q _ ↦ ?_) h1
      rw [Pi.smul_apply, Pi.smul_apply, ← hgf]
      simp [hw, hi]
    · refine Finset.sum_eq_zero fun q _ ↦ ?_
      rw [Pi.smul_apply, ← hgf]
      simp [hw, hi]
  refine lt_of_le_of_lt (Finset.card_le_card fun j hj ↦ ?_) (hrank r hM D hDr
    (fun j ↦ if j ∈ V then w j else 0) (fun j ↦ ?_) fun j ↦ ?_)
  · refine Finset.mem_filter.2 ⟨hVC hj, ?_⟩
    rw [ite_eq_left hj]
    obtain ⟨h1, h2⟩ := hV j hj
    rw [Short, not_or, not_le, not_le] at h2
    have h3 := Finset.card_inter_add_card_sdiff (supp (u j)) X
    have h4 := hout j hj
    have h5 : (supp (w j) \ S j).card ≤ loss j := by
      rw [hwX]
      exact (Finset.card_le_card
        (Finset.sdiff_subset_sdiff Finset.inter_subset_left subset_rfl)).trans (hu j)
    have h6 : 128 * loss j < (supp (u j)).card := by
      refine Nat.lt_of_mul_lt_mul_left (a := 2 * r) ?_
      calc 2 * r * (128 * loss j) = 256 * r * loss j := by ring
        _ < k := h1
        _ < _ := h2.2
    rw [hwX] at h5 ⊢
    omega
  · split_ifs with h
    · exact Submodule.subset_span ⟨j, h, rfl⟩
    · exact zero_mem _
  · split_ifs with h
    · rw [hwX]; exact Finset.inter_subset_right
    · intro i hi; simp at hi

/-- We can choose elements with a small sum. -/
theorem exists_subset_sum_le {ι : Type} (M : Finset ι) (f : ι → ℕ) (L a : ℕ)
    (h : ∑ i ∈ M, f i ≤ M.card * L) (ha : a ≤ M.card) :
    ∃ R ⊆ M, R.card = a ∧ ∑ i ∈ R, f i ≤ a * L := by
  classical
  induction M using Finset.strongInduction with
  | H M ih =>
    by_cases hM : M.card = a
    · exact ⟨M, subset_rfl, hM, hM ▸ h⟩
    · by_cases hf : ∃ i ∈ M, L ≤ f i
      · obtain ⟨i, hi, hLi⟩ := hf
        have h1 := Finset.add_sum_erase M f hi
        have h2 := Finset.card_erase_add_one hi
        obtain ⟨R, hR, hRa, hRs⟩ := ih (M.erase i) (Finset.erase_ssubset hi) (by
          rw [← h2, add_mul, one_mul] at h; omega) (by omega)
        exact ⟨R, hR.trans (Finset.erase_subset _ _), hRa, hRs⟩
      · push Not at hf
        obtain ⟨R, hR, hRa⟩ := Finset.exists_subset_card_eq ha
        refine ⟨R, hR, hRa, ?_⟩
        rw [← hRa]
        exact Finset.sum_le_card_nsmul _ _ _ fun i hi ↦ (hf i (hR hi)).le

/-- Sets of codes that are large in many blocks are large. -/
theorem mul_card_le {g : ℕ} (bl : Fin N → Fin g) (Y : Finset (Fin g)) (C : Finset (Fin N)) (q : ℕ)
    (h : ∀ l ∈ Y, q ≤ (C.filter fun j ↦ bl j = l).card) : Y.card * q ≤ C.card := by
  classical
  calc Y.card * q ≤ ∑ l ∈ Y, (C.filter fun j ↦ bl j = l).card :=
        by simpa using Finset.card_nsmul_le_sum Y _ q h
    _ ≤ ∑ l, (C.filter fun j ↦ bl j = l).card :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = C.card := (Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_univ _).symm

/-- If the supports are placed as above, every column of `A` occurs in `B`. -/
theorem exists_matches_of_blocks (hk : 3 ≤ k) (hkm : 256 * k ≤ m) {g : ℕ}
    (U : Fin g → Finset (Fin m)) (hU : ∀ l, (U l).card = 3 * k / 2)
    {S : Fin N → Finset (Fin m)} (hS : ∀ j, (S j).card = k) (bl : Fin N → Fin g)
    (hSU : ∀ j, S j ⊆ U (bl j)) {lam : ℝ} (hlam : 4096 * ((m : ℝ) / k + k) ≤ lam)
    (hpair : ∀ i i', i ≠ i' →
      ((Finset.univ.filter fun j ↦ i ∈ S j ∧ i' ∈ S j).card : ℝ) ≤ 4 * k * lam)
    (hmeet : ∀ R : Finset (Fin m), R.Nonempty → 32 * (R.card * (3 * k / 2)) ≤ m →
      lam * R.card ≤ 2 * ((Finset.univ.filter fun l ↦ ¬ Disjoint R (U l)).card : ℝ))
    (hhalf : ∀ l, ∀ i ∈ U l, 32 * k ≤ (Finset.univ.filter fun j ↦ bl j = l ∧ i ∈ S j).card)
    (hrank : ∀ l, ∀ r, 1 ≤ r → ∀ D : Submodule ℝ (Fin m → ℝ), Module.finrank ℝ D ≤ r →
      ∀ v : Fin N → Fin m → ℝ, (∀ j, v j ∈ D) → (∀ j, supp (v j) ⊆ U l) →
        ((Finset.univ.filter fun j ↦ bl j = l).filter fun j ↦ 4096 * r ≤ (supp (v j)).card ∧
          64 * (supp (v j) \ S j).card ≤ (supp (v j)).card).card < 8 * k)
    {c : Fin N × Fin m → ℝ} (hc : AlgebraicIndependent ℚ c)
    {A B : Matrix (Fin (2 * k)) (Fin m) ℝ} (hA : SparkCondition k A) (z : Fin N → Code m k)
    (hz : ∀ j, B *ᵥ (z j).val = A *ᵥ (code S (fun j ↦ (hS j).le) c j).val) (i₀ : Fin m) :
    ∃ t, Matches A B t i₀ := by
  classical
  obtain ⟨B', z', hz', hB', hBB⟩ := exists_normalized (B := B) hA (by omega) z
  by_contra hi₀
  have hi₀' : ∀ t, ¬ Matches A B' t i₀ := fun t ht ↦ hi₀ (hBB t i₀ ht)
  replace hz : ∀ j, B' *ᵥ (z' j).val = A *ᵥ (code S (fun j ↦ (hS j).le) c j).val := fun j ↦
    (hz' j).trans (hz j)
  set M : Finset (Fin m) := Finset.univ.filter fun i ↦ ∀ t, ¬ Matches A B' t i with hMdef
  have hMi : i₀ ∈ M := by simpa [hMdef] using hi₀'
  have hM : ∀ i ∉ M, B'.col i = A.col i := fun i hi ↦ by
    have : ∃ t, Matches A B' t i := by simpa [hMdef] using hi
    obtain ⟨t, ht⟩ := this
    exact hB' i (hBB t i ht)
  have hM1 : 1 ≤ M.card := Finset.card_pos.2 ⟨i₀, hMi⟩
  set r := M.card with hr
  obtain ⟨loss, hloss, hbad, hout⟩ := exists_loss hA hc hS M hM z' hz
  -- numbers
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hlam0 : 0 ≤ lam := le_trans (by positivity) hlam
  have hlamk : 4096 * ((m : ℝ) + k ^ 2) ≤ k * lam := by
    calc 4096 * ((m : ℝ) + k ^ 2) = k * (4096 * ((m : ℝ) / k + k)) := by field_simp
      _ ≤ _ := by gcongr
  set L := ⌊4 * k * lam⌋₊ with hL
  have hLle : (L : ℝ) ≤ 4 * k * lam := Nat.floor_le (by positivity)
  -- good codes
  set good : Finset (Fin N) := Finset.univ.filter fun j ↦
    SpannedBy A B' (S j) (supp (z' j).val) with hgood
  have hgoodsum := sum_card_missing_le hA (by omega) hS good (T := fun j ↦ supp (z' j).val)
    (fun j hj ↦ ⟨by
      obtain ⟨T, hT, hT'⟩ := (z' j).2.exists_finset
      rwa [show supp (z' j).val = T by ext i; rw [mem_supp, hT']],
      (Finset.mem_filter.1 hj).2⟩) L (fun i i' h ↦ by
      refine (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans ?_
      exact Nat.le_floor (hpair i i' h)) M (by simp [hMdef])
  have hgoodsum' : ∑ i ∈ M, (good.filter fun j ↦ i ∈ S j).card ≤ M.card * L := by
    refine le_trans (le_of_eq ?_) hgoodsum
    simp_rw [Finset.card_filter, Finset.sum_comm (s := M), ← Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1; ext t; simp [and_comm]
  have hgoodmeet : ∀ R : Finset (Fin m), (good.filter fun j ↦ ¬ Disjoint R (S j)).card ≤
      ∑ i ∈ R, (good.filter fun j ↦ i ∈ S j).card := fun R ↦ by
    refine (Finset.card_le_card fun j hj ↦ ?_).trans Finset.card_biUnion_le
    obtain ⟨hjg, hj⟩ := Finset.mem_filter.1 hj
    obtain ⟨i, hiR, hiS⟩ := Finset.not_disjoint_iff.1 hj
    exact Finset.mem_biUnion.2 ⟨i, hiR, Finset.mem_filter.2 ⟨hjg, hiS⟩⟩
  -- bad codes
  have hbadc : goodᶜ.card ≤ 4 * k * m := by
    calc goodᶜ.card = ∑ j ∈ goodᶜ, 1 := by simp
      _ ≤ ∑ j ∈ goodᶜ, loss j := Finset.sum_le_sum fun j hj ↦ hbad j (by simpa [hgood] using hj)
      _ ≤ ∑ j, loss j := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ ≤ _ := hloss.trans (le_of_eq (by ring))
  -- every block that meets `R` has many codes that meet `R`
  have hmeetc : ∀ (R : Finset (Fin m)) (l : Fin g), ¬ Disjoint R (U l) →
      32 * k ≤ (Finset.univ.filter fun j ↦ bl j = l ∧ ¬ Disjoint R (S j)).card := by
    intro R l hl
    obtain ⟨i, hiR, hiU⟩ := Finset.not_disjoint_iff.1 hl
    refine (hhalf l i hiU).trans (Finset.card_le_card fun j hj ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨hj.1, Finset.not_disjoint_iff.2 ⟨i, hiR, hj.2⟩⟩
  by_cases hcase : 32 * (r * (3 * k / 2)) ≤ m
  · -- few missing columns
    set u : Fin N → Fin m → ℝ := fun j ↦
      left M (code S (fun j ↦ (hS j).le) c j).val (z' j).val with hu
    set high : Finset (Fin N) := Finset.univ.filter fun j ↦ k ≤ 256 * r * loss j with hhigh
    set short : Finset (Fin N) := Finset.univ.filter fun j ↦ Short k r (u j) with hshort
    have hhighc : high.card ≤ 1024 * m * r := by
      have h1 : high.card * k ≤ ∑ j ∈ high, 256 * r * loss j := by
        simpa using Finset.card_nsmul_le_sum high _ k fun j hj ↦ (Finset.mem_filter.1 hj).2
      have h2 : ∑ j ∈ high, 256 * r * loss j ≤ 256 * r * (2 * (2 * k * m)) := by
        rw [← Finset.mul_sum]
        exact Nat.mul_le_mul_left _ ((Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans
          hloss)
      refine Nat.le_of_mul_le_mul_right ((h1.trans h2).trans (le_of_eq ?_)) (by omega : 0 < k)
      ring
    have hshortc : (goodᶜ ∩ short).card ≤ 16386 * m * r :=
      card_short_le (hS := fun j ↦ (hS j).le) hA (by omega) hc M hM1 hM (fun j ↦ (z' j).val) hz _
        fun j hj ↦ by
          obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hj
          exact ⟨by simpa [hgood] using h1, (Finset.mem_filter.1 h2).2⟩
    set E : Finset (Fin N) := (high ∪ short).filter fun j ↦ ¬ Disjoint M (S j) with hE
    have hblock : ∀ l ∈ Finset.univ.filter fun l ↦ ¬ Disjoint M (U l),
        24 * k ≤ (E.filter fun j ↦ bl j = l).card := by
      intro l hl
      have h1 := hmeetc M l (Finset.mem_filter.1 hl).2
      set V : Finset (Fin N) := Finset.univ.filter fun j ↦ bl j = l ∧ j ∉ high ∧ j ∉ short with hV
      have h2 : V.card < 8 * k := by
        refine card_long_lt (B := B') hA M hM1 (U l) (by rw [hU]; omega)
          (Finset.univ.filter fun j ↦ bl j = l) (fun j hj ↦ ?_) (hrank l) u
          (fun j ↦ right M (z' j).val) (fun j ↦ mulVec_left hM (hz j))
          (fun j ↦ supp_right_subset M _) loss (fun j ↦ ?_) V (fun j hj ↦ ?_) fun j hj ↦ ?_
        · rw [← (Finset.mem_filter.1 hj).2]; exact hSU j
        · refine (Finset.card_le_card fun i hi ↦ ?_).trans (hout j)
          obtain ⟨hi1, hi2⟩ := Finset.mem_sdiff.1 hi
          have h3 : (if i ∈ M then 0 else (z' j).val i) ≠ 0 := by
            simpa [hu, left, code, hi2] using hi1
          have h4 : i ∉ M := fun h ↦ h3 (by simp [h])
          refine Finset.mem_sdiff.2 ⟨Finset.mem_sdiff.2 ⟨mem_supp.2 ?_, h4⟩, hi2⟩
          simpa [h4] using h3
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hj).2.1⟩
        · obtain ⟨-, h3, h4⟩ := (Finset.mem_filter.1 hj).2
          exact ⟨not_le.1 fun h ↦ h3 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩),
            fun h ↦ h4 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)⟩
      have h3 : (Finset.univ.filter fun j ↦ bl j = l ∧ ¬ Disjoint M (S j)).card ≤
          (E.filter fun j ↦ bl j = l).card + V.card := by
        refine (Finset.card_le_card fun j hj ↦ ?_).trans (Finset.card_union_le _ _)
        obtain ⟨h4, h5⟩ := (Finset.mem_filter.1 hj).2
        by_cases h6 : j ∈ high ∪ short
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨h6, h5⟩, h4⟩)
        · rw [Finset.mem_union, not_or] at h6
          exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h4, h6⟩)
      omega
    have h1 := mul_card_le bl _ E _ hblock
    have h2 : E.card ≤ high.card + (goodᶜ ∩ short).card +
        (good.filter fun j ↦ ¬ Disjoint M (S j)).card := by
      refine (Finset.card_le_card fun j hj ↦ ?_).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hj
      by_cases h5 : j ∈ good
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h5, h4⟩)
      · refine Finset.mem_union_left _ ?_
        rcases Finset.mem_union.1 h3 with h | h
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨Finset.mem_compl.2 h5, h⟩)
    have h3 : _ ≤ r * L := (hgoodmeet M).trans hgoodsum'
    have h4 := hmeet M ⟨i₀, hMi⟩ hcase
    set Y := (Finset.univ.filter fun l ↦ ¬ Disjoint M (U l)).card
    have h5 : (Y : ℝ) * (24 * k) ≤ 17410 * m * r + r * L := by
      have : Y * (24 * k) ≤ 17410 * m * r + r * L := by
        calc Y * (24 * k) ≤ E.card := h1
          _ ≤ 1024 * m * r + 16386 * m * r + r * L := by omega
          _ = _ := by ring
      exact_mod_cast this
    have hr0 : (1 : ℝ) ≤ r := by exact_mod_cast hM1
    have h6 : lam * r * (12 * k) ≤ 17410 * m * r + r * (4 * k * lam) := by
      calc lam * r * (12 * k) ≤ 2 * Y * (12 * k) := by gcongr
        _ = Y * (24 * k) := by ring
        _ ≤ 17410 * m * r + r * L := h5
        _ ≤ _ := by gcongr
    have h7 : (r : ℝ) * (8 * (k * lam)) ≤ r * (17410 * m) := by linarith
    have h8 := le_of_mul_le_mul_left h7 (by linarith)
    nlinarith
  · -- many missing columns
    push Not at hcase
    set b := 3 * k / 2 with hb
    set a := m / (32 * b) with ha
    have hb0 : 0 < 32 * b := by omega
    have ha1 : a * (32 * b) ≤ m := Nat.div_mul_le_self _ _
    have ha2 : m < a * (32 * b) + 32 * b := by
      have := Nat.lt_div_mul_add (a := m) hb0
      exact this
    have har : a ≤ r := by
      by_contra h
      have : (r + 1) * (32 * b) ≤ a * (32 * b) := Nat.mul_le_mul_right _ (by omega)
      nlinarith
    have ha3 : 1 ≤ a := (Nat.le_div_iff_mul_le hb0).2 (by omega)
    obtain ⟨R, hRM, hRa, hR⟩ := exists_subset_sum_le M _ L a hgoodsum' har
    have h4 := hmeet R (Finset.card_pos.1 (by omega)) (by rw [hRa]; linarith)
    rw [hRa] at h4
    set E : Finset (Fin N) := Finset.univ.filter fun j ↦ ¬ Disjoint R (S j) with hE
    have h1 := mul_card_le bl (Finset.univ.filter fun l ↦ ¬ Disjoint R (U l)) E (32 * k)
      fun l hl ↦ by
        refine (hmeetc R l (Finset.mem_filter.1 hl).2).trans (Finset.card_le_card fun j hj ↦ ?_)
        obtain ⟨h5, h6⟩ := (Finset.mem_filter.1 hj).2
        exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h6⟩, h5⟩
    have h2 : E.card ≤ goodᶜ.card + (good.filter fun j ↦ ¬ Disjoint R (S j)).card := by
      refine (Finset.card_le_card fun j hj ↦ ?_).trans (Finset.card_union_le _ _)
      by_cases h5 : j ∈ good
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h5, (Finset.mem_filter.1 hj).2⟩)
      · exact Finset.mem_union_left _ (Finset.mem_compl.2 h5)
    have h3 := (hgoodmeet R).trans hR
    set Y := (Finset.univ.filter fun l ↦ ¬ Disjoint R (U l)).card
    have h5 : (Y : ℝ) * (32 * k) ≤ 4 * k * m + a * L := by
      have : Y * (32 * k) ≤ 4 * k * m + a * L := by omega
      exact_mod_cast this
    have h6 : lam * a * (16 * k) ≤ 4 * k * m + a * (4 * k * lam) := by
      calc lam * a * (16 * k) ≤ 2 * Y * (16 * k) := by gcongr
        _ = Y * (32 * k) := by ring
        _ ≤ 4 * k * m + a * L := h5
        _ ≤ _ := by gcongr
    have h7 : 3 * (a * (k * lam)) ≤ k * m := by linarith
    have h8 : (m : ℝ) < 96 * (a * k) := by
      have h9 : m < 96 * (a * k) := by
        have h10 : a * (32 * b) + 32 * b ≤ 2 * (a * (32 * b)) := by nlinarith
        have h11 : a * (32 * (2 * b)) ≤ a * (32 * (3 * k)) :=
          Nat.mul_le_mul_left _ (by omega)
        nlinarith
      exact_mod_cast h9
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
    have h9 : 3 * (a * (4096 * ((m : ℝ) + k ^ 2))) ≤ k * m := by
      refine le_trans ?_ h7
      gcongr
    -- `a k ≥ m / 96`, so `12288 a k² ≥ 128 k m`
    have h10 : (k : ℝ) * m < k * (96 * (a * k)) := by gcongr
    have h11 : 0 ≤ (a : ℝ) * m := by positivity
    nlinarith [mul_nonneg ha0 (sq_nonneg (k : ℝ))]

end SparseDictionary
