module

public import Sparse.LowerLarge

/-!
# The lower bound for `3 ≤ k ≤ 6`
-/

@[expose] public section

namespace SparseDictionary

open scoped Matrix

variable {n m k : ℕ} {ι : Type} [Fintype ι]

/-- Indices that lie in at most `d` supports, and never two of them in the same support. -/
theorem exists_indices (x : ι → Code m k) (d : ℕ) (hd : 2 * (k * Fintype.card ι) < (d + 1) * m)
    (r : ℕ) (hr : 2 * ((r - 1) * (1 + d * k)) ≤ m) :
    ∃ i : Fin r → Fin m,
      (∀ s, (Finset.univ.filter fun j ↦ (x j).val (i s) ≠ 0).card ≤ d) ∧
      Function.Injective i ∧
      ∀ j s s', (x j).val (i s) ≠ 0 → (x j).val (i s') ≠ 0 → s = s' := by
  classical
  set D : Fin m → Finset ι := fun i ↦ Finset.univ.filter fun j ↦ (x j).val i ≠ 0 with hD
  have hsum : ∑ i, (D i).card ≤ k * Fintype.card ι := sum_card_support_le x
  set Z : Finset (Fin m) := Finset.univ.filter fun i ↦ ¬ (D i).card ≤ d with hZ
  have hZc : 2 * Z.card < m := by
    have h1 : ∑ i ∈ Z, (d + 1) ≤ ∑ i ∈ Z, (D i).card :=
      Finset.sum_le_sum fun i hi ↦ by have := (Finset.mem_filter.1 hi).2; omega
    have h2 : ∑ i ∈ Z, (D i).card ≤ ∑ i, (D i).card :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    simp only [Finset.sum_const, smul_eq_mul] at h1
    refine Nat.lt_of_mul_lt_mul_left (a := d + 1) ?_
    calc (d + 1) * (2 * Z.card) = 2 * (Z.card * (d + 1)) := by ring
      _ ≤ 2 * (k * Fintype.card ι) := by omega
      _ < _ := hd
  choose S hS hS' using fun j ↦ (x j).2.exists_finset
  induction r with
  | zero => exact ⟨fun s ↦ s.elim0, fun s ↦ s.elim0, fun s ↦ s.elim0, fun _ s ↦ s.elim0⟩
  | succ r ih =>
    rw [Nat.add_sub_cancel] at hr
    obtain ⟨i, hi, hinj, htwo⟩ := ih ((Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Nat.sub_le r 1))).trans hr)
    set X : Finset (Fin m) := Finset.univ.image i ∪
      Finset.univ.biUnion fun s ↦ (D (i s)).biUnion S with hX
    have hXc : X.card ≤ r * (1 + d * k) := by
      have h1 : (Finset.univ.image i).card ≤ r := Finset.card_image_le.trans (by simp)
      have h2 : (Finset.univ.biUnion fun s ↦ (D (i s)).biUnion S).card ≤ r * (d * k) :=
        (Finset.card_biUnion_le_card_mul _ _ (d * k) fun s _ ↦
          (Finset.card_biUnion_le_card_mul _ _ _ fun j _ ↦ hS j).trans
            (Nat.mul_le_mul_right _ (hi s))).trans (by simp)
      exact (Finset.card_union_le _ _).trans (by rw [mul_add, mul_one]; omega)
    obtain ⟨a, ha⟩ : ∃ a, a ∉ Z ∪ X := by
      by_contra h
      push Not at h
      have h1 := Finset.card_le_card (fun a _ ↦ h a : (Finset.univ : Finset (Fin m)) ⊆ Z ∪ X)
      have h2 := Finset.card_union_le Z X
      simp only [Finset.card_univ, Fintype.card_fin] at h1
      omega
    simp only [hZ, hX, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_not,
      Finset.mem_image, Finset.mem_biUnion, not_or, not_exists, not_and, hS'] at ha
    obtain ⟨ha1, ha2, ha3⟩ := ha
    refine ⟨Fin.snoc i a, fun s ↦ ?_, fun s s' ↦ ?_, fun j s s' ↦ ?_⟩
    · refine Fin.lastCases ?_ (fun s ↦ ?_) s
      · simpa using ha1
      · simpa using hi s
    · refine Fin.lastCases ?_ (fun s ↦ ?_) s <;> refine Fin.lastCases ?_ (fun s' ↦ ?_) s'
      · simp
      · intro h; exact (ha2 s' (by simpa using h.symm)).elim
      · intro h; exact (ha2 s (by simpa using h)).elim
      · intro h; rw [hinj (a₁ := s) (a₂ := s') (by simpa using h)]
    · refine Fin.lastCases ?_ (fun s ↦ ?_) s <;> refine Fin.lastCases ?_ (fun s' ↦ ?_) s'
      · simp
      · intro h h'; exact (h (by simpa using ha3 s' j (by simpa [hD] using h'))).elim
      · intro h h'; exact (h' (by simpa using ha3 s j (by simpa [hD] using h))).elim
      · intro h h'; rw [htwo j s s' (by simpa using h) (by simpa using h')]

theorem coeff_eq_zero {K : IntermediateField ℚ ℝ} {κ : Type} {g : κ → ℝ}
    (hg : LinearIndependent K g) (s : Finset κ) (f : κ → ℝ) (hf : ∀ j, f j ∈ K)
    (h : ∑ j ∈ s, f j * g j = 0) (j : κ) (hj : j ∈ s) : f j = 0 :=
  congrArg Subtype.val (linearIndependent_iff'.1 hg s (fun j ↦ ⟨f j, hf j⟩) h j hj)

/-- Three codes, no two proportional, and three generic numbers satisfy no common relation. -/
theorem false_of_relation (K : IntermediateField ℚ ℝ) {κ : Type} {g : κ → ℝ}
    (hg : LinearIndependent K g) {y : κ → Fin m → ℝ} (hy : ∀ j l, y j l ∈ K) {a b e : κ}
    (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e) (hb : y b ≠ 0) (he : y e ≠ 0)
    (hprop : ∀ c : ℝ, c ≠ 0 → y e ≠ c • y b) {c : κ → ℝ} (hca : c a ≠ 0)
    (h1 : ∀ l, c a * y a l + (c b * y b l + c e * y e l) = 0)
    (h2 : c a * g a + (c b * g b + c e * g e) = 0) : False := by
  classical
  obtain ⟨l, l', hD⟩ : ∃ l l', y b l * y e l' - y b l' * y e l ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hb
    have hl : y b l ≠ 0 := hl
    have h' : y e = (y e l / y b l) • y b := by
      ext l'
      have := h l l'
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
      linarith
    refine hprop _ (fun h0 ↦ he ?_) h'
    rw [h', h0, zero_smul]
  have h3 : c a * ((y b l * y e l' - y b l' * y e l) * g a -
      (y a l * y e l' - y a l' * y e l) * g b + (y a l * y b l' - y a l' * y b l) * g e) = 0 := by
    linear_combination (y b l * y e l' - y b l' * y e l) * h2 -
      (y e l' * g b - y b l' * g e) * h1 l + (y e l * g b - y b l * g e) * h1 l'
  have h4 := (mul_eq_zero.1 h3).resolve_left hca
  refine hD ?_
  have := coeff_eq_zero hg {a, b, e} (fun j ↦ if j = a then y b l * y e l' - y b l' * y e l else
    if j = b then - (y a l * y e l' - y a l' * y e l) else y a l * y b l' - y a l' * y b l)
    (fun j ↦ by
      have hy2 : ∀ i j : κ, y i l * y j l' - y i l' * y j l ∈ K := fun i j ↦
        sub_mem (mul_mem (hy _ _) (hy _ _)) (mul_mem (hy _ _) (hy _ _))
      split_ifs
      · exact hy2 _ _
      · exact neg_mem (hy2 _ _)
      · exact hy2 _ _)
    (by
      rw [Finset.sum_insert (by simp [hab, hae]), Finset.sum_insert (by simp [hbe])]
      simp only [Finset.sum_singleton, ite_true, hab.symm, hae.symm, hbe.symm, ite_false]
      linear_combination h4) a (by simp)
  simpa using this

/-- For `3 ≤ k ≤ 6` every list of at most `m² / (128 k)` codes has a competitor. -/
theorem hasCompetitor_of_le_six (hk : 3 ≤ k) (hk' : k ≤ 6) (hm : 128 * k ≤ m) (hn : 2 * k ≤ n)
    (x : ι → Code m k) (hprop : ∀ i j, i ≠ j → ∀ c : ℝ, c ≠ 0 → (x i).val ≠ c • (x j).val)
    (hcard : 128 * k * Fintype.card ι ≤ m ^ 2) : HasCompetitor n x := by
  classical
  obtain ⟨i, hi, hinj, htwo⟩ := exists_indices x (m / 64)
    (by
      have h1 : m < 64 * (m / 64 + 1) := by omega
      have h2 : m * m < 64 * (m / 64 + 1) * m := Nat.mul_lt_mul_of_pos_right h1 (by omega)
      nlinarith) 5
    (by
      have : m / 64 * k ≤ m / 64 * 6 := Nat.mul_le_mul_left _ hk'
      omega)
  choose S hS hS' using fun j ↦ (x j).2.exists_finset
  -- the codes that use one of the five indices, and the long ones among them
  set V : Finset ι := Finset.univ.filter fun j ↦ ∃ r, (x j).val (i r) ≠ 0 with hV
  have hVc : 64 * V.card ≤ 5 * m := by
    have h1 : V ⊆ Finset.univ.biUnion fun r ↦
        Finset.univ.filter fun j ↦ (x j).val (i r) ≠ 0 := fun j hj ↦ by simpa [hV] using hj
    have h2 := (Finset.card_le_card h1).trans Finset.card_biUnion_le
    have h3 : ∑ r, 64 * (Finset.univ.filter fun j ↦ (x j).val (i r) ≠ 0).card ≤ ∑ _r : Fin 5, m :=
      Finset.sum_le_sum fun r _ ↦ by have := hi r; omega
    rw [← Finset.mul_sum] at h3
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h3
    omega
  set U : Finset ι := V.filter fun j ↦ 3 ≤ (S j).card with hU
  have hUV : ∀ j : U, j.1 ∈ V := fun j ↦ (Finset.mem_filter.1 j.2).1
  set X : Finset (Fin m) := Finset.univ.image i ∪ V.biUnion S with hX
  have hiX : ∀ r, i r ∈ X := fun r ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by simp))
  have hSX : ∀ j ∈ V, ∀ l, (x j).val l ≠ 0 → l ∈ X := fun j hj l hl ↦
    Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, hj, (hS' j l).2 hl⟩)
  -- private indices
  obtain ⟨φ⟩ : Nonempty ((Fin 2 × Fin (k - 2)) ⊕ (U × Fin (k - 1)) ↪ ((Xᶜ : Finset _) : Type)) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe,
      Finset.card_compl]
    have h1 : X.card ≤ 5 + V.card * k := (Finset.card_union_le _ _).trans
      (add_le_add (Finset.card_image_le.trans (by simp))
        (Finset.card_biUnion_le_card_mul _ _ _ fun j _ ↦ hS j))
    have h2 : U.card ≤ V.card := Finset.card_filter_le _ _
    have h3 : V.card * k ≤ V.card * 6 := Nat.mul_le_mul_left _ hk'
    have h4 : U.card * (k - 1) ≤ V.card * 5 := Nat.mul_le_mul h2 (by omega)
    omega
  set ψ : (Fin 2 × Fin (k - 2)) ⊕ (U × Fin (k - 1)) → Fin m := fun p ↦ φ p with hψ
  have hψi : Function.Injective ψ := Subtype.val_injective.comp φ.injective
  have hψX : ∀ p, ψ p ∉ X := fun p ↦ Finset.mem_compl.1 (φ p).2
  set R : Fin 2 → Fin m → ℝ := fun q l ↦ if ∃ e, ψ (Sum.inl (q, e)) = l then 1 else 0 with hR
  set T : U → Fin m → ℝ := fun j l ↦ if ∃ e, ψ (Sum.inr (j, e)) = l then 1 else 0 with hT
  have hRX : ∀ q, ∀ l ∈ X, R q l = 0 := fun q l hl ↦ by
    simp only [hR, ite_eq_right_iff]
    rintro ⟨e, rfl⟩; exact (hψX _ hl).elim
  have hTX : ∀ j, ∀ l ∈ X, T j l = 0 := fun j l hl ↦ by
    simp only [hT, ite_eq_right_iff]
    rintro ⟨e, rfl⟩; exact (hψX _ hl).elim
  -- generic numbers
  set K := IntermediateField.adjoin ℚ (Set.range fun p : ι × Fin m ↦ (x p.1).val p.2) with hK
  have hKc : Countable K := by
    rw [← Cardinal.mk_le_aleph0_iff]
    exact (IntermediateField.cardinalMk_adjoin_le ℚ _).trans
      (max_le (max_le (Cardinal.mk_le_aleph0_iff.2 inferInstance)
        (Cardinal.mk_le_aleph0_iff.2 (Set.countable_range _).to_subtype)) le_rfl)
  obtain ⟨g, hg⟩ := exists_algebraicIndependent K hKc U
  have hgl := hg.linearIndependent
  have hxK : ∀ (j : U) l, (x j).val l ∈ K := fun j l ↦
    IntermediateField.subset_adjoin _ _ ⟨(j.1, l), rfl⟩
  -- the relations
  set w0 : Fin m → ℝ := (∑ r, Pi.single (i r) 1) + R 0 + R 1 with hw0
  set w : Option U → (Fin m → ℝ) × ℝ :=
    fun o ↦ o.elim (w0, 0) fun j ↦ ((x j).val - T j, - g j) with hw
  have hw0i : ∀ r, w0 (i r) = 1 := fun r ↦ by
    simp [hw0, hRX _ _ (hiX r), Finset.sum_apply, Pi.single_apply, hinj.eq_iff]
  have hsingle : ∀ p r, (Pi.single (i r) 1 : Fin m → ℝ) (ψ p) = 0 := fun p r ↦
    Pi.single_eq_of_ne (fun h ↦ hψX p (by rw [h]; exact hiX r)) _
  have hw0l : ∀ p, w0 (ψ (Sum.inl p)) = 1 := by
    rintro ⟨q, e⟩
    simp only [hw0, Pi.add_apply, Finset.sum_apply, hsingle, hR, hψi.eq_iff]
    fin_cases q <;> simp
  have hw0r : ∀ p, w0 (ψ (Sum.inr p)) = 0 := by
    intro p
    simp [hw0, Pi.add_apply, Finset.sum_apply, hsingle, hR, hψi.eq_iff]
  have hTl : ∀ j p, T j (ψ (Sum.inl p)) = 0 := fun j p ↦ by simp [hT, hψi.eq_iff]
  have hTr : ∀ j j' e, T j (ψ (Sum.inr (j', e))) = if j = j' then 1 else 0 := fun j j' e ↦ by
    simp [hT, hψi.eq_iff, eq_comm]
  have hxψ : ∀ (j : U) p, (x j).val (ψ p) = 0 := fun j p ↦ by
    by_contra h; exact hψX p (hSX j (hUV j) _ h)
  have hv : ∀ (c : Option U → ℝ) l, (∑ o, c o • w o).1 l =
      c none * w0 l + ∑ j, c (some j) * ((x j).val l - T j l) := fun c l ↦ by
    simp [Fintype.sum_option, hw, Prod.fst_sum, Finset.sum_apply]
  have hv2 : ∀ c : Option U → ℝ, (∑ o, c o • w o).2 = - ∑ j, c (some j) * g j := fun c ↦ by
    simp [Fintype.sum_option, hw, Prod.snd_sum]
  -- the private entries of a relation
  set J : (Option U → ℝ) → Finset U := fun c ↦ Finset.univ.filter fun j ↦ c (some j) ≠ 0 with hJ
  set N1 : (Option U → ℝ) → Finset (Fin m) := fun c ↦
    (J c ×ˢ (Finset.univ : Finset (Fin (k - 1)))).image fun p ↦ ψ (Sum.inr p) with hN1
  have hN1c : ∀ c, (N1 c).card = (J c).card * (k - 1) := fun c ↦ by
    refine (Finset.card_image_of_injective _ (hψi.comp Sum.inr_injective)).trans ?_
    simp
  have hN1v : ∀ c, ∀ l ∈ N1 c, (∑ o, c o • w o).1 l ≠ 0 := by
    intro c l hl
    obtain ⟨⟨j, e⟩, hp, rfl⟩ := Finset.mem_image.1 hl
    have hj : c (some j) ≠ 0 := by simpa [hJ] using hp
    rw [hv, hw0r]
    simpa [hxψ, hTr] using hj
  have hsumJ : ∀ (c : Option U → ℝ) (f : U → ℝ),
      ∑ j, c (some j) * f j = ∑ j ∈ J c, c (some j) * f j := fun c f ↦
    (Finset.sum_filter_of_ne fun j _ h ↦ left_ne_zero_of_mul h).symm
  have h0 : ∀ v : Fin m → ℝ, (v, (0 : ℝ)) ∈ Submodule.span ℝ (Set.range w) →
      IsSparse (2 * k) v → v = 0 := by
    intro v hvf hs
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hvf
    obtain ⟨S0, hS0, hS0'⟩ := hs.exists_finset
    have hsub : N1 c ⊆ S0 := fun l hl ↦ (hS0' l).2 (by simpa [hc] using hN1v c l hl)
    have hvl : ∀ l, v l = c none * w0 l + ∑ j ∈ J c, c (some j) * ((x j).val l - T j l) :=
      fun l ↦ by rw [← hsumJ c fun j ↦ (x j).val l - T j l, ← hv, hc]
    have hg0 : ∑ j ∈ J c, c (some j) * g j = 0 := by
      have := hv2 c
      rw [hsumJ, hc] at this
      simpa using this
    have hJc : ∀ j ∈ J c, c (some j) ≠ 0 := fun j hj ↦ by simpa [hJ] using hj
    by_cases hβ : c none = 0
    · -- without `w0`
      have hvX : ∀ l ∈ X, v l = ∑ j ∈ J c, c (some j) * (x j).val l := fun l hl ↦ by
        rw [hvl, hβ, zero_mul, zero_add]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hTX j l hl, sub_zero]
      have hN1X : ∀ l ∈ X, l ∉ N1 c := fun l hl h ↦ by
        obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 h
        exact hψX _ hl
      have hg1 : ∀ j, g j ≠ 0 := fun j ↦ hgl.ne_zero j
      have hN1S : (N1 c).card ≤ 2 * k := (Finset.card_le_card hsub).trans hS0
      rw [hN1c] at hN1S
      have hJ3 : (J c).card ≤ 3 := by
        by_contra h
        have : 4 * (k - 1) ≤ (J c).card * (k - 1) := Nat.mul_le_mul_right _ (by omega)
        omega
      obtain h | h | h | h : (J c).card = 0 ∨ (J c).card = 1 ∨ (J c).card = 2 ∨ (J c).card = 3 := by
        omega
      · rw [Finset.card_eq_zero] at h
        ext l
        rw [hvl, hβ, h]
        simp
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h
        rw [ha, Finset.sum_singleton] at hg0
        exact (mul_ne_zero (hJc a (by simp [ha])) (hg1 a) hg0).elim
      · obtain ⟨a, b, hab, hJab⟩ := Finset.card_eq_two.1 h
        have hSa : S a.1 ⊆ S0 := fun l hl ↦ by
          have hl' := (hS' _ _).1 hl
          refine (hS0' l).2 fun h0 ↦ hl' ?_
          rw [hvX l (hSX _ (hUV a) l hl'), hJab, Finset.sum_pair hab] at h0
          rw [hJab, Finset.sum_pair hab] at hg0
          have h3 : c (some a) * (- (x b).val l * g a + (x a).val l * g b) = 0 := by
            linear_combination g b * h0 - (x b).val l * hg0
          have h4 := (mul_eq_zero.1 h3).resolve_left (hJc a (by simp [hJab]))
          have := coeff_eq_zero hgl {a, b} (fun j ↦ if j = a then - (x b).val l else (x a).val l)
            (fun j ↦ by split_ifs <;> simp [hxK]) (by
              rw [Finset.sum_pair hab]; simpa [hab.symm] using h4) b (by simp)
          simpa [hab.symm] using this
        have h3 := (Finset.card_le_card (Finset.union_subset hsub hSa)).trans hS0
        rw [Finset.card_union_of_disjoint (Finset.disjoint_right.2 fun l hl ↦
          hN1X l (hSX _ (hUV a) l ((hS' _ _).1 hl))), hN1c, h] at h3
        have := (Finset.mem_filter.1 a.2).2
        omega
      · obtain ⟨a, b, e, hab, hae, hbe, hJabe⟩ := Finset.card_eq_three.1 h
        have hz : ∀ l, ∑ j ∈ J c, c (some j) * (x j).val l = 0 := by
          intro l
          by_contra h0
          obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
          have hlX := hSX _ (hUV j) l (right_ne_zero_of_mul hj)
          have h3 := (Finset.card_le_card (Finset.insert_subset
            ((hS0' l).2 (by rwa [hvX l hlX])) hsub)).trans hS0
          rw [Finset.card_insert_of_notMem (hN1X l hlX), hN1c, h] at h3
          omega
        have hx0 : ∀ j : U, (x j).val ≠ 0 := fun j h0 ↦ by
          obtain ⟨r, hr⟩ := (Finset.mem_filter.1 (hUV j)).2
          exact hr (by rw [h0]; rfl)
        rw [hJabe] at hg0 hz
        rw [Finset.sum_insert (by simp [hab, hae]), Finset.sum_pair hbe] at hg0
        exact (false_of_relation K hgl (y := fun j : U ↦ (x j).val) hxK hab hae hbe (hx0 b) (hx0 e)
          (hprop _ _ fun h ↦ hbe (Subtype.ext h.symm)) (c := fun j ↦ c (some j))
          (hJc a (by simp [hJabe])) (fun l ↦ by
            rw [← hz l, Finset.sum_insert (by simp [hab, hae]), Finset.sum_pair hbe]) hg0).elim
    · -- with `w0`
      exfalso
      set N2 : Finset (Fin m) := Finset.univ.image fun p ↦ ψ (Sum.inl p) with hN2
      have hN2c : N2.card = 2 * (k - 2) := by
        refine (Finset.card_image_of_injective _ (hψi.comp Sum.inl_injective)).trans ?_
        simp
      set M : Finset (Fin 5) := Finset.univ.filter fun r ↦ ∃ j ∈ J c, (x j).val (i r) ≠ 0 with hM
      have hMc : M.card ≤ (J c).card := by
        have hex : ∀ r ∈ M, ∃ j ∈ J c, (x j).val (i r) ≠ 0 := fun r hr ↦ by simpa [hM] using hr
        choose f hf hf' using hex
        rw [← Finset.card_attach]
        exact Finset.card_le_card_of_injOn (fun r ↦ f r.1 r.2) (fun r _ ↦ hf r.1 r.2)
          fun r _ r' _ h ↦ Subtype.ext (htwo _ _ _ (hf' r.1 r.2) (by
            have : f r.1 r.2 = f r'.1 r'.2 := h
            rw [this]; exact hf' r'.1 r'.2))
      have hMc' : Mᶜ.card + M.card = 5 := by
        simp
      have h3 : N1 c ∪ N2 ∪ Mᶜ.image i ⊆ S0 := by
        refine Finset.union_subset (Finset.union_subset hsub ?_) ?_
        · intro l hl
          obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hl
          refine (hS0' _).2 ?_
          rw [hvl, hw0l]
          simpa [hxψ, hTl] using hβ
        · intro l hl
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hl
          refine (hS0' _).2 ?_
          have hr' : ∀ j ∈ J c, (x j).val (i r) = 0 := by
            simpa only [hM, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
              not_exists, not_and, not_not] using hr
          rw [hvl, hw0i, Finset.sum_eq_zero fun j hj ↦ by
            rw [hr' j hj, hTX _ _ (hiX r), sub_zero, mul_zero]]
          simpa using hβ
      have h4 := (Finset.card_le_card h3).trans hS0
      rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
        Finset.card_image_of_injective _ hinj, hN1c, hN2c] at h4
      · have : (J c).card * 2 ≤ (J c).card * (k - 1) := Nat.mul_le_mul_left _ (by omega)
        omega
      · rw [Finset.disjoint_left]
        intro l hl hl'
        obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hl
        obtain ⟨p', -, h⟩ := Finset.mem_image.1 hl'
        exact Sum.inl_ne_inr (hψi h)
      · rw [Finset.disjoint_right]
        intro l hl hl'
        obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hl
        rcases Finset.mem_union.1 hl' with h | h
        · obtain ⟨p, -, h⟩ := Finset.mem_image.1 h
          exact hψX _ (by rw [h]; exact hiX r)
        · obtain ⟨p, -, h⟩ := Finset.mem_image.1 h
          exact hψX _ (by rw [h]; exact hiX r)
  have h1 : ∀ v : Fin m → ℝ, ∀ f : ℝ, (v, f) ∈ Submodule.span ℝ (Set.range w) →
      IsSparse 1 v → f = 0 := by
    intro v f hvf hs
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hvf
    obtain ⟨S0, hS0, hS0'⟩ := hs.exists_finset
    have hsub : N1 c ⊆ S0 := fun l hl ↦ (hS0' l).2 (by simpa [hc] using hN1v c l hl)
    have h2 := (Finset.card_le_card hsub).trans hS0
    rw [hN1c] at h2
    have h3 : J c = ∅ := by
      rw [← Finset.card_eq_zero]
      by_contra h
      have : 1 * (k - 1) ≤ (J c).card * (k - 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    have h4 := hv2 c
    rw [hsumJ, h3, hc] at h4
    simpa using h4
  obtain ⟨L, A, hL, hLA, hA, hf⟩ := exists_linearMap (n := n) (by omega) hn _ h0 h1 1 (by simp)
  -- the competitor
  set s : Fin 5 → Fin m → ℝ := fun r ↦ Pi.single (i r) 1 with hs
  set Y : Fin 5 → Fin m → ℝ := ![s 0 + R 0, s 0 + R 0 + s 1, s 0 + R 0 + s 1 + s 2,
    s 0 + R 0 + s 1 + s 2 + s 3, 0] with hY
  set P : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) × ℝ :=
    { toFun := fun z ↦ ((fun l ↦ if ∃ r, i r = l then 0 else z l) + ∑ r, z (i r) • Y r, z (i 4))
      map_add' := fun z z' ↦ by
        ext l
        · simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_mul,
            Finset.sum_add_distrib, Prod.fst_add]
          split_ifs <;> ring
        · simp
      map_smul' := fun a z ↦ by
        ext l
        · simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc,
            ← Finset.mul_sum, Prod.smul_fst, RingHom.id_apply]
          split_ifs <;> ring
        · simp } with hP
  have hB : ∀ z, LinearMap.toMatrix' (L ∘ₗ P) *ᵥ z = L (P z) := fun z ↦ by
    rw [LinearMap.toMatrix'_mulVec]; rfl
  have hPX : ∀ u : Fin m → ℝ, (∀ r, u (i r) = 0) → P u = (u, 0) := fun u hu ↦ by
    ext l
    · simp only [hP, LinearMap.coe_mk, AddHom.coe_mk, hu, zero_smul, Finset.sum_const_zero,
        add_zero]
      split_ifs with h
      · obtain ⟨r, rfl⟩ := h; exact (hu r).symm
      · rfl
    · simp [hP, hu]
  have hPs : ∀ r, P (s r) = (Y r, if r = 4 then 1 else 0) := fun r ↦ by
    have h2 : ∀ r', s r (i r') = if r' = r then 1 else 0 := fun r' ↦ by
      simp [hs, Pi.single_apply, hinj.eq_iff]
    ext l
    · simp only [hP, LinearMap.coe_mk, AddHom.coe_mk, h2, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.add_apply]
      split_ifs with h
      · simp
      · have : s r l = 0 := Pi.single_eq_of_ne (fun h' ↦ h ⟨r, h'.symm⟩) _
        simp [this]
    · simp [hP, h2, eq_comm]
  have hPR : ∀ q, P (R q) = (R q, 0) := fun q ↦ hPX _ fun r ↦ hRX q _ (hiX r)
  have hLw : L (w0, 0) = 0 := hL _ (Submodule.subset_span ⟨none, rfl⟩)
  have hsl : ∀ r l, l ≠ i r → s r l = 0 := fun r l h ↦ Pi.single_eq_of_ne h _
  have hRl : ∀ q, ∃ Z : Finset (Fin m), Z.card ≤ k - 2 ∧ ∀ l ∉ Z, R q l = 0 := fun q ↦
    ⟨Finset.univ.image fun e ↦ ψ (Sum.inl (q, e)), Finset.card_image_le.trans (by simp),
      fun l hl ↦ by simpa [hR] using hl⟩
  have hTl' : ∀ j, ∃ Z : Finset (Fin m), Z.card ≤ k - 1 ∧ ∀ l ∉ Z, T j l = 0 := fun j ↦
    ⟨Finset.univ.image fun e ↦ ψ (Sum.inr (j, e)), Finset.card_image_le.trans (by simp),
      fun l hl ↦ by simpa [hT] using hl⟩
  have hy : ∀ r, ∃ y : Fin m → ℝ, ∃ Z : Finset (Fin m), Z.card ≤ k - 1 ∧ (∀ l ∉ Z, y l = 0) ∧
      L (P y) = L (s r, 0) := by
    have hstep : ∀ r r', (Y r - Y r', (if r = 4 then (1 : ℝ) else 0) - if r' = 4 then 1 else 0) =
        (s r, (0 : ℝ)) → ∃ y : Fin m → ℝ, ∃ Z : Finset (Fin m), Z.card ≤ k - 1 ∧
          (∀ l ∉ Z, y l = 0) ∧ L (P y) = L (s r, 0) := fun r r' h ↦
      ⟨s r - s r', {i r, i r'}, Finset.card_le_two.trans (by omega), fun l hl ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
        simp [hsl _ _ hl.1, hsl _ _ hl.2], by rw [map_sub, hPs, hPs, ← h]; rfl⟩
    intro r
    fin_cases r
    · obtain ⟨Z, hZ, hZ'⟩ := hRl 0
      refine ⟨s 0 - R 0, insert (i 0) Z, (Finset.card_insert_le _ _).trans (by omega),
        fun l hl ↦ ?_, ?_⟩
      · simp only [Finset.mem_insert, not_or] at hl
        simp [hsl _ _ hl.1, hZ' _ hl.2]
      · rw [map_sub, hPs, hPR]
        simp [hY]
    · exact hstep 1 0 (by simp [hY])
    · exact hstep 2 1 (by simp [hY])
    · exact hstep 3 2 (by simp [hY])
    · obtain ⟨Z, hZ, hZ'⟩ := hRl 1
      refine ⟨- s 3 - R 1, insert (i 3) Z, (Finset.card_insert_le _ _).trans (by omega),
        fun l hl ↦ ?_, ?_⟩
      · simp only [Finset.mem_insert, not_or] at hl
        simp [hsl _ _ hl.1, hZ' _ hl.2]
      · rw [map_sub, map_neg, hPs, hPR, ← sub_eq_zero, ← map_sub, ← neg_eq_zero, ← map_neg, ← hLw]
        congr 1
        ext l
        · simp [hY, hw0, Fin.sum_univ_five, hs]; ring
        · simp
  refine ⟨A, LinearMap.toMatrix' (L ∘ₗ P), hA, fun j ↦ ?_, i 4, fun l c ↦ ?_⟩
  · by_cases hj : ∃ r, (x j).val (i r) ≠ 0
    · obtain ⟨r, hr⟩ := hj
      have hjV : j ∈ V := by simpa [hV] using ⟨r, hr⟩
      by_cases h3 : 3 ≤ (S j).card
      · -- a long code
        set j' : U := ⟨j, Finset.mem_filter.2 ⟨hjV, h3⟩⟩
        obtain ⟨Z, hZ, hZ'⟩ := hTl' j'
        refine ⟨⟨g j' • s 4 + T j', isSparse_of_subset (insert (i 4) Z)
          ((Finset.card_insert_le _ _).trans (by omega)) fun l hl ↦ ?_⟩, ?_⟩
        · simp only [Finset.mem_insert, not_or] at hl
          simp [hsl _ _ hl.1, hZ' _ hl.2]
        · rw [hB, hLA, map_add, map_smul, hPs, hPX _ fun r ↦ hTX j' _ (hiX r), eq_comm,
            ← sub_eq_zero, ← map_sub]
          convert hL _ (Submodule.subset_span ⟨some j', rfl⟩) using 2
          ext l <;> simp [hw, hY, j']
      · -- a short code
        obtain ⟨y, Z, hZ, hZ', hLy⟩ := hy r
        set a := (x j).val (i r) with ha
        set x' := (x j).val - a • s r with hx'
        have hx'i : ∀ r', x' (i r') = 0 := fun r' ↦ by
          by_cases h : r' = r
          · subst h; simp [hx', hs, ha]
          · have h4 : (x j).val (i r') = 0 := by
              by_contra h5; exact h (htwo j _ _ h5 hr)
            simp [hx', h4, hsl r (i r') fun h5 ↦ h (hinj h5)]
        refine ⟨⟨a • y + x', isSparse_of_subset (Z ∪ (S j).erase (i r)) ?_ fun l hl ↦ ?_⟩, ?_⟩
        · refine (Finset.card_union_le _ _).trans ?_
          rw [Finset.card_erase_of_mem ((hS' _ _).2 hr)]
          omega
        · simp only [Finset.mem_union, Finset.mem_erase, not_or, not_and, hS', not_not] at hl
          by_cases h : l = i r
          · rw [h] at hl ⊢; simp [hZ' _ hl.1, hx'i]
          · simp [hZ' _ hl.1, hx', hsl _ _ h, hl.2 h]
        · rw [hB, hLA, map_add, map_smul, map_add, map_smul, hLy, hPX _ hx'i, ← map_smul, ← map_add]
          congr 1
          ext l <;> simp [hx']
    · push Not at hj
      exact ⟨x j, by rw [hB, hLA, hPX _ hj]⟩
  · have : P (s 4) = (0, 1) := by rw [hPs]; simp [hY]
    rw [← Matrix.mulVec_single_one, hB, this]
    exact hf l c

end SparseDictionary
