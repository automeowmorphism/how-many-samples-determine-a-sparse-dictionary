module

public import Sparse.Competitor
public import Sparse.Generic
public import Sparse.Helpers

/-!
# The lower bound for `k ≥ 7`
-/

@[expose] public section

namespace SparseDictionary

open scoped Matrix

/-- A combination of vectors with generic entries has few zeros where these entries are. -/
theorem card_zeros_le {K : Type} [Field K] [Algebra K ℝ] {m : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] {u : ι × Fin m → ℝ} (hu : AlgebraicIndependent K u) (y : ι → Fin m → ℝ)
    (hy : ∀ j l, y j l ∈ (algebraMap K ℝ).range) (T : ι → Finset (Fin m)) (c : ι → ℝ) (d : ℝ)
    (hd : d ≠ 0) (J : Finset ι) (hJ : ∀ j ∈ J, c j ≠ 0) (G : Finset ℝ)
    (hG : ∀ j ∈ J, c j / d ∈ IntermediateField.adjoin K (G : Set ℝ)) :
    ((J.biUnion T).filter fun l ↦
      ∑ j ∈ J, c j * (y j l - if l ∈ T j then u (j, l) else 0) = 0).card ≤ G.card := by
  classical
  set Z := (J.biUnion T).filter fun l ↦
      ∑ j ∈ J, c j * (y j l - if l ∈ T j then u (j, l) else 0) = 0 with hZ
  have hex : ∀ l ∈ Z, ∃ j ∈ J, l ∈ T j := fun l hl ↦ by
    simpa using (Finset.mem_filter.1 hl).1
  choose f hfJ hfT using hex
  set I : Finset (ι × Fin m) := Z.attach.image fun l ↦ (f l.1 l.2, l.1) with hI
  have hIc : I.card = Z.card := by
    rw [hI, Finset.card_image_of_injective _ fun l l' h ↦ Subtype.ext (Prod.ext_iff.1 h).2]
    simp
  rw [← hIc]
  refine card_le_of_mem_adjoin hu G I ?_
  intro p hp
  obtain ⟨⟨l, hl⟩, -, rfl⟩ := Finset.mem_image.1 hp
  set F := IntermediateField.adjoin K ((G : Set ℝ) ∪ u '' {i | i ∉ I}) with hF
  have hc : ∀ j ∈ J, c j / d ∈ F := fun j hj ↦
    IntermediateField.adjoin.mono _ _ _ Set.subset_union_left (hG j hj)
  have hyF : ∀ j, y j l ∈ F := fun j ↦ by
    obtain ⟨r, hr⟩ := hy j l
    exact hr ▸ F.algebraMap_mem r
  have h0 := (Finset.mem_filter.1 hl).2
  have h1 : ∑ j ∈ J, c j / d * (y j l - if l ∈ T j then u (j, l) else 0) = 0 := by
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, h0, zero_div]
  rw [← Finset.add_sum_erase _ _ (hfJ l hl), ite_eq_left (hfT l hl)] at h1
  have h2 : ∑ j ∈ J.erase (f l hl), c j / d * (y j l - if l ∈ T j then u (j, l) else 0) ∈ F := by
    refine sum_mem fun j hj ↦ mul_mem (hc j (Finset.mem_of_mem_erase hj)) (sub_mem (hyF j) ?_)
    split_ifs
    · refine IntermediateField.subset_adjoin _ _ (Or.inr ⟨(j, l), fun h ↦ ?_, rfl⟩)
      obtain ⟨⟨l', hl'⟩, -, h'⟩ := Finset.mem_image.1 h
      obtain ⟨h1, rfl⟩ := Prod.ext_iff.1 h'
      exact Finset.ne_of_mem_erase hj h1.symm
    · exact zero_mem _
  have h3 : u (f l hl, l) = y (f l hl) l +
      (∑ j ∈ J.erase (f l hl), c j / d * (y j l - if l ∈ T j then u (j, l) else 0)) /
        (c (f l hl) / d) := by
    have := div_ne_zero (hJ _ (hfJ l hl)) hd
    rw [← sub_eq_iff_eq_add', eq_div_iff this]
    linarith
  change u (f l hl, l) ∈ F
  rw [h3]
  exact add_mem (hyF _) (div_mem h2 (hc _ (hfJ l hl)))

/-- Two linear equations determine two more coefficients, up to scale. -/
theorem exists_generators (K : Type) [Field K] [Algebra K ℝ] {ι : Type} [DecidableEq ι]
    {lam : ι → ℝ} (hlam : Function.Injective lam) (hK : ∀ j, lam j ∈ (algebraMap K ℝ).range)
    {c : ι → ℝ} {J : Finset ι} (hJ : ∀ j ∈ J, c j ≠ 0) (hne : J.Nonempty)
    (h1 : ∑ j ∈ J, c j = 0) (h2 : ∑ j ∈ J, lam j * c j = 0) :
    ∃ d : ℝ, d ≠ 0 ∧ ∃ G : Finset ℝ, G.card + 3 ≤ J.card ∧
      ∀ j ∈ J, c j / d ∈ IntermediateField.adjoin K (G : Set ℝ) := by
  obtain ⟨a, ha⟩ := hne
  have hca := hJ a ha
  rw [← Finset.add_sum_erase _ _ ha] at h1 h2
  obtain ⟨b, hb⟩ : (J.erase a).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro h
    rw [h, Finset.sum_empty, add_zero] at h1
    exact hca h1
  rw [← Finset.add_sum_erase _ _ hb] at h1 h2
  have hab : lam a - lam b ≠ 0 := sub_ne_zero.2 fun h ↦ Finset.ne_of_mem_erase hb (hlam h).symm
  obtain ⟨e, he⟩ : ((J.erase a).erase b).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro h
    rw [h, Finset.sum_empty, add_zero] at h1 h2
    have : (lam a - lam b) * c a = 0 := by linear_combination h2 - lam b * h1
    exact (mul_ne_zero hab hca) this
  rw [← Finset.add_sum_erase _ _ he] at h1 h2
  have hbe : lam b - lam e ≠ 0 := sub_ne_zero.2 fun h ↦ Finset.ne_of_mem_erase he (hlam h).symm
  set R := ((J.erase a).erase b).erase e with hR
  set G := R.image (c · / c a) with hG
  set F := IntermediateField.adjoin K (G : Set ℝ) with hF
  have hlF : ∀ j, lam j ∈ F := fun j ↦ by
    obtain ⟨r, hr⟩ := hK j
    exact hr ▸ F.algebraMap_mem r
  have hRF : ∀ j ∈ R, c j / c a ∈ F := fun j hj ↦
    IntermediateField.subset_adjoin _ _ (Finset.mem_image.2 ⟨j, hj, rfl⟩)
  set s := ∑ j ∈ R, c j / c a with hs
  set s' := ∑ j ∈ R, lam j * (c j / c a) with hs'
  have hsF : s ∈ F := sum_mem hRF
  have hsF' : s' ∈ F := sum_mem fun j hj ↦ mul_mem (hlF j) (hRF j hj)
  have h1' : 1 + (c b / c a + (c e / c a + s)) = 0 := by
    rw [hs, ← Finset.sum_div]; field_simp; linear_combination h1
  have h2' : lam a + (lam b * (c b / c a) + (lam e * (c e / c a) + s')) = 0 := by
    have : s' = (∑ j ∈ R, lam j * c j) / c a := by
      rw [hs', Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [this]; field_simp; linear_combination h2
  have hbF : c b / c a ∈ F := by
    have : c b / c a = (lam e * (1 + s) - lam a - s') / (lam b - lam e) := by
      rw [eq_div_iff hbe]; linear_combination h2' - lam e * h1'
    rw [this]
    exact div_mem (sub_mem (sub_mem (mul_mem (hlF e) (add_mem (one_mem _) hsF)) (hlF a)) hsF')
      (sub_mem (hlF b) (hlF e))
  have heF : c e / c a ∈ F := by
    have : c e / c a = -1 - c b / c a - s := by linear_combination h1'
    rw [this]
    exact sub_mem (sub_mem (neg_mem (one_mem _)) hbF) hsF
  refine ⟨c a, hca, G, ?_, fun j hj ↦ ?_⟩
  · have h3 : G.card ≤ R.card := Finset.card_image_le
    have h4 := Finset.card_erase_add_one ha
    have h5 := Finset.card_erase_add_one hb
    have h6 := Finset.card_erase_add_one he
    rw [← hR] at h6
    omega
  · by_cases hja : j = a
    · rw [hja, div_self hca]; exact one_mem _
    by_cases hjb : j = b
    · rwa [hjb]
    by_cases hje : j = e
    · rwa [hje]
    exact hRF j (by simp [hR, hja, hjb, hje, hj])

variable {n m k : ℕ}

/-- Two indices that lie in few supports together. -/
theorem exists_pair [NeZero m] (hm : 2 ≤ m) {ι : Type} [Fintype ι] (x : ι → Code m k)
    (hcard : 128 * k * Fintype.card ι ≤ m ^ 2) : ∃ a b : Fin m, a ≠ b ∧
      64 * (Finset.univ.filter fun j ↦ (x j).val a ≠ 0 ∨ (x j).val b ≠ 0).card ≤ m := by
  classical
  have h1 := sum_card_support_le x
  set D : Fin m → ℕ := fun i ↦ (Finset.univ.filter fun j ↦ (x j).val i ≠ 0).card
  obtain ⟨a, -, ha⟩ : ∃ a ∈ (Finset.univ : Finset (Fin m)), 64 * (D a + D (a + 1)) ≤ m := by
    refine Finset.exists_le_of_sum_le ⟨0, Finset.mem_univ _⟩ ?_
    have h2 : ∑ i, D (i + 1) = ∑ i, D i := Equiv.sum_comp (Equiv.addRight (1 : Fin m)) D
    rw [← Finset.mul_sum, Finset.sum_add_distrib, h2]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    nlinarith
  refine ⟨a, a + 1, fun h ↦ ?_, le_trans (Nat.mul_le_mul_left _ ?_) ha⟩
  · have := left_eq_add.1 h
    have := congrArg Fin.val this
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)] at this
    simp at this
  · rw [Finset.filter_or]; exact Finset.card_union_le _ _

/-- For `k ≥ 7` every list of at most `m² / (128 k)` codes has a competitor. -/
theorem hasCompetitor_of_seven_le (hk : 7 ≤ k) (hm : 128 * k ≤ m) (hn : 2 * k ≤ n) {ι : Type}
    [Fintype ι] (x : ι → Code m k) (hcard : 128 * k * Fintype.card ι ≤ m ^ 2) :
    HasCompetitor n x := by
  classical
  have : NeZero m := ⟨by omega⟩
  obtain ⟨a, b, hab, hV⟩ := exists_pair (by omega) x hcard
  set V := Finset.univ.filter fun j ↦ (x j).val a ≠ 0 ∨ (x j).val b ≠ 0 with hVdef
  obtain ⟨T, hTc, hTab, hT1, hT3⟩ := exists_helpers hk hm (ι := V) (by simpa using hV) a b
  set K := IntermediateField.adjoin ℚ (Set.range fun p : ι × Fin m ↦ (x p.1).val p.2) with hK
  have hKc : Countable K := by
    rw [← Cardinal.mk_le_aleph0_iff]
    exact (IntermediateField.cardinalMk_adjoin_le ℚ _).trans
      (max_le (max_le (Cardinal.mk_le_aleph0_iff.2 inferInstance)
        (Cardinal.mk_le_aleph0_iff.2 (Set.countable_range _).to_subtype)) le_rfl)
  obtain ⟨u, hu⟩ := exists_algebraicIndependent K hKc (V × Fin m)
  have hxK : ∀ (j : V) l, (x j).val l ∈ (algebraMap K ℝ).range := fun j l ↦
    ⟨⟨_, IntermediateField.subset_adjoin _ _ ⟨(j.1, l), rfl⟩⟩, rfl⟩
  set lam : V → ℝ := fun j ↦ (Fintype.equivFin V j : ℕ) with hlam
  have hlami : Function.Injective lam := fun i j h ↦ by
    simpa [hlam, Fin.val_inj] using h
  set y : V → Fin m → ℝ := fun j l ↦ if l ∈ T j then u (j, l) else 0 with hy
  set w : V → (Fin m → ℝ) × (ℝ × ℝ) := fun j ↦ ((x j).val - y j, (-1, -lam j)) with hw
  -- the zeros of a relation
  have key : ∀ (c : V → ℝ) (d : ℝ), d ≠ 0 → ∀ G : Finset ℝ,
      (∀ j ∈ Finset.univ.filter (c · ≠ 0), c j / d ∈ IntermediateField.adjoin K (G : Set ℝ)) →
      ∀ s, IsSparse s (∑ j, c j • w j).1 →
        ((Finset.univ.filter (c · ≠ 0)).biUnion T).card ≤ s + G.card := by
    intro c d hd G hG s hs
    obtain ⟨S, hS, hS'⟩ := hs.exists_finset
    have h1 := card_zeros_le hu (fun j ↦ (x j).val) hxK T c d hd (Finset.univ.filter (c · ≠ 0))
      (by simp) G hG
    refine le_trans (Finset.card_le_card fun l hl ↦ ?_) ((Finset.card_union_le S _).trans
      (add_le_add hS h1))
    by_cases hlS : l ∈ S
    · exact Finset.mem_union_left _ hlS
    · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hl, ?_⟩)
      have := not_not.1 (mt (hS' l).2 hlS)
      refine Eq.trans ?_ this
      rw [Prod.fst_sum, Finset.sum_apply]
      rw [Finset.sum_filter_of_ne (fun j _ h ↦ left_ne_zero_of_mul h)]
      simp [hw, hy]
  have hsum : ∀ (c : V → ℝ) (f : V → ℝ),
      ∑ j ∈ Finset.univ.filter (c · ≠ 0), f j * c j = ∑ j, f j * c j := fun c f ↦
    Finset.sum_filter_of_ne fun j _ h ↦ right_ne_zero_of_mul h
  have h0 : ∀ v : Fin m → ℝ, (v, (0 : ℝ × ℝ)) ∈ Submodule.span ℝ (Set.range w) →
      IsSparse (2 * k) v → v = 0 := by
    intro v hv hs
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hv
    have h1 : ∑ j, c j = 0 := by
      have := congrArg (fun p ↦ p.2.1) hc
      simpa [Prod.snd_sum, Prod.fst_sum, hw] using this
    have h2 : ∑ j, lam j * c j = 0 := by
      have := congrArg (fun p ↦ p.2.2) hc
      simpa [Prod.snd_sum, hw, mul_comm] using this
    by_contra hv0
    have hne : (Finset.univ.filter (c · ≠ 0)).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
      refine hv0 (congrArg Prod.fst (hc.symm.trans (Finset.sum_eq_zero fun j hj ↦ ?_)))
      rw [not_not.1 (h hj), zero_smul]
    obtain ⟨d, hd, G, hG, hGF⟩ := exists_generators K hlami
      (fun j ↦ ⟨(Fintype.equivFin V j : ℕ), by simp [hlam]⟩) (by simp) hne
      (by simpa using (hsum c 1).trans (by simpa using h1)) ((hsum c lam).trans h2)
    have h3 := key c d hd G hGF (2 * k) (by rw [hc]; exact hs)
    have h4 := hT3 _ (by omega : 3 ≤ (Finset.univ.filter (c · ≠ 0)).card)
    omega
  have h1 : ∀ v : Fin m → ℝ, ∀ f : ℝ × ℝ, (v, f) ∈ Submodule.span ℝ (Set.range w) →
      IsSparse 1 v → f = 0 := by
    intro v f hv hs
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hv
    by_contra hf0
    have hne : (Finset.univ.filter (c · ≠ 0)).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
      refine hf0 (congrArg Prod.snd (hc.symm.trans (Finset.sum_eq_zero fun j hj ↦ ?_)))
      rw [not_not.1 (h hj), zero_smul]
    obtain ⟨j₀, hj₀⟩ := hne
    have hc0 : c j₀ ≠ 0 := by simpa using hj₀
    have h3 := key c (c j₀) hc0
      (((Finset.univ.filter (c · ≠ 0)).erase j₀).image (c · / c j₀)) (fun j hj ↦ by
        by_cases h : j = j₀
        · rw [h, div_self hc0]; exact one_mem _
        · exact IntermediateField.subset_adjoin _ _
            (Finset.mem_image.2 ⟨j, Finset.mem_erase.2 ⟨h, hj⟩, rfl⟩)) 1 (by rw [hc]; exact hs)
    have h4 := hT1 _ ⟨j₀, hj₀⟩
    have h5 := Finset.card_image_le (s := (Finset.univ.filter (c · ≠ 0)).erase j₀)
      (f := (c · / c j₀))
    have h6 := Finset.card_erase_add_one hj₀
    omega
  obtain ⟨L, A, hL, hLA, hA, hf⟩ := exists_linearMap (n := n) (by omega) hn _ h0 h1 (1, 0)
    (by simp)
  set P : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) × (ℝ × ℝ) :=
    { toFun := fun z ↦ (fun i ↦ if i = a ∨ i = b then 0 else z i, (z a, z b))
      map_add' := fun z z' ↦ by
        ext i <;> simp
        split_ifs <;> simp
      map_smul' := fun r z ↦ by ext i <;> simp } with hP
  have hB : ∀ z, LinearMap.toMatrix' (L ∘ₗ P) *ᵥ z = L (P z) := fun z ↦ by
    rw [LinearMap.toMatrix'_mulVec]; rfl
  refine ⟨A, LinearMap.toMatrix' (L ∘ₗ P), hA, fun j ↦ ?_, a, fun i c ↦ ?_⟩
  · by_cases hj : j ∈ V
    · set j' : V := ⟨j, hj⟩
      refine ⟨⟨fun i ↦ if i = a then 1 else if i = b then lam j' else y j' i,
        isSparse_of_subset (insert a (insert b (T j'))) ?_ ?_⟩, ?_⟩
      · refine (Finset.card_insert_le _ _).trans ?_
        have := Finset.card_insert_le b (T j')
        have := hTc j'
        omega
      · intro i hi
        simp only [Finset.mem_insert, not_or] at hi
        simp [hi, hy]
      · rw [hB, hLA, ← sub_eq_zero, ← map_sub, ← neg_eq_zero, ← map_neg]
        convert hL _ (Submodule.subset_span ⟨j', rfl⟩) using 2
        ext i
        · by_cases hia : i = a
          · subst hia; simp [hP, hw, hy, hTab j', j']
          by_cases hib : i = b
          · subst hib; simp [hP, hw, hy, hTab j', j']
          simp [hP, hw, hia, hib, j']
        · simp [hP, hw]
        · simp [hP, hw, hab.symm]
    · refine ⟨x j, ?_⟩
      have h0 : (x j).val a = 0 ∧ (x j).val b = 0 := by simpa [hVdef] using hj
      rw [hB, hLA]
      congr 1
      ext i
      · by_cases hia : i = a
        · subst hia; simp [hP, h0]
        by_cases hib : i = b
        · subst hib; simp [hP, h0]
        simp [hP, hia, hib]
      · simp [hP, h0]
      · simp [hP, h0]
  · have : P (Pi.single a 1) = (0, (1, 0)) := by
      ext i
      · by_cases hia : i = a <;> simp [hP, hia]
      · simp [hP]
      · simp [hP, hab.symm]
    rw [← Matrix.mulVec_single_one, hB, this]
    exact hf i c

end SparseDictionary
