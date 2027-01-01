module

public import Sparse.Lower

/-!
# The lower bound for `k = 2`
-/

@[expose] public section

namespace SparseDictionary

open scoped Matrix

/-- Colours that differ on every fibre of `r` and on the elements with `p`. -/
theorem exists_colour {U : Type} [Fintype U] {h : ℕ} (r : U → Fin h) (p : U → Prop)
    (hr : ∀ q, Fintype.card {j // r j = q} ≤ h)
    (hp : ∀ j j', p j → p j' → r j = r j' → j = j') :
    ∃ col : U → Fin h, (∀ j j', r j = r j' → col j = col j' → j = j') ∧
      ∀ j j', p j → p j' → col j = col j' → j = j' := by
  classical
  have hex : ∀ q, ∃ e : {j // r j = q} → Fin h, Function.Injective e ∧
      ∀ j, p j.1 → e j = q := by
    intro q
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (by simpa using hr q :
      Fintype.card {j // r j = q} ≤ Fintype.card (Fin h))
    by_cases hq : ∃ j : {j // r j = q}, p j.1
    · obtain ⟨j₀, hj₀⟩ := hq
      refine ⟨fun j ↦ Equiv.swap (e j₀) q (e j), (Equiv.injective _).comp e.injective,
        fun j hj ↦ ?_⟩
      beta_reduce
      rw [show j = j₀ from Subtype.ext (hp _ _ hj hj₀ (j.2.trans j₀.2.symm)),
        Equiv.swap_apply_left]
    · exact ⟨e, e.injective, fun j hj ↦ (hq ⟨j, hj⟩).elim⟩
  choose e he hep using hex
  have h1 : ∀ q j (hj : r j = q), e (r j) ⟨j, rfl⟩ = e q ⟨j, hj⟩ := by
    rintro q j rfl; rfl
  refine ⟨fun j ↦ e (r j) ⟨j, rfl⟩, fun j j' hjj h ↦ ?_, fun j j' hj hj' h ↦ ?_⟩
  · beta_reduce at h
    rw [h1 (r j') j hjj] at h
    exact congrArg Subtype.val (he _ h)
  · beta_reduce at h
    rw [hep _ ⟨j, rfl⟩ hj, hep _ ⟨j', rfl⟩ hj'] at h
    exact hp _ _ hj hj' h

/-- A relation between four generic numbers on a `2 × 2` grid is impossible. -/
theorem false_of_grid (K : IntermediateField ℚ ℝ) {U : Type} [Fintype U] [DecidableEq U]
    {g : U → ℝ} (hg : AlgebraicIndependent K g) {y c : U → ℝ} (hy : ∀ j, y j ∈ K)
    (hy0 : ∀ j, y j ≠ 0) {a b e d : U} (hab : b ≠ a) (hae : e ≠ a) (had : d ≠ a)
    (hca : c a ≠ 0) (hcb : c b ≠ 0) (hce : c e ≠ 0) (hcd : c d ≠ 0)
    (h1 : c a * g a + c e * g e = 0) (h2 : c b * g b + c d * g d = 0)
    (h3 : c a * y a + c b * y b = 0) (h4 : c e * y e + c d * y d = 0) : False := by
  have hg0 : ∀ j, g j ≠ 0 := fun j ↦ hg.linearIndependent.ne_zero j
  have h5 : g a = y a * y d * (g b * g e) / (y b * y e * g d) := by
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero (hy0 _) (hy0 _)) (hg0 _))]
    refine mul_left_cancel₀ (mul_ne_zero hca (mul_ne_zero hcb (mul_ne_zero hce hcd))) ?_
    have e1 : c a * g a = - (c e * g e) := by linear_combination h1
    have e2 : c d * g d = - (c b * g b) := by linear_combination h2
    have e3 : c b * y b = - (c a * y a) := by linear_combination h3
    have e4 : c e * y e = - (c d * y d) := by linear_combination h4
    calc _ = (c a * g a) * (c d * g d) * (c b * y b) * (c e * y e) := by ring
      _ = _ := by rw [e1, e2, e3, e4]; ring
  have h6 := card_le_of_mem_adjoin hg ∅ {a} fun i hi ↦ by
    obtain rfl := Finset.mem_singleton.1 hi
    have hgm : ∀ j, j ≠ i → g j ∈ IntermediateField.adjoin K
        (((∅ : Finset ℝ) : Set ℝ) ∪ g '' {j | j ∉ ({i} : Finset U)}) := fun j hj ↦
      IntermediateField.subset_adjoin _ _ (Or.inr ⟨j, by simpa using hj, rfl⟩)
    have hym : ∀ j, y j ∈ IntermediateField.adjoin K
        (((∅ : Finset ℝ) : Set ℝ) ∪ g '' {j | j ∉ ({i} : Finset U)}) := fun j ↦
      IntermediateField.algebraMap_mem _ (⟨y j, hy j⟩ : K)
    rw [h5]
    exact div_mem (mul_mem (mul_mem (hym _) (hym _)) (mul_mem (hgm _ hab) (hgm _ hae)))
      (mul_mem (mul_mem (hym _) (hym _)) (hgm _ had))
  simp at h6

/-- A sum without exactly one nonzero term has a second nonzero term. -/
theorem exists_partner {U : Type} [DecidableEq U] {J : Finset U} {f : U → ℝ}
    (hf : ∀ j ∈ J, f j ≠ 0) {κ : Type} [DecidableEq κ] (q : U → κ) {a : U} (ha : a ∈ J)
    (h : ∑ j ∈ J with q j = q a, f j = 0) : ∃ b ∈ J, b ≠ a ∧ q b = q a := by
  by_contra hcon
  push Not at hcon
  refine hf a ha ?_
  rw [← h]
  refine (Finset.sum_eq_single_of_mem a (by simp [ha]) fun b hb hba ↦ ?_).symm
  exact (hcon b (Finset.mem_filter.1 hb).1 hba (Finset.mem_filter.1 hb).2).elim

/-- The combinatorial heart: few relations leave many nonzero entries on the chosen indices. -/
theorem relation_cases (K : IntermediateField ℚ ℝ) {U : Type} [Fintype U] [DecidableEq U]
    {h : ℕ} (r col : U → Fin h) (hrc : ∀ j j', r j = r j' → col j = col j' → j = j')
    {g : U → ℝ} (hg : AlgebraicIndependent K g) {y c : U → ℝ} (hy : ∀ j, y j ∈ K)
    (hy0 : ∀ j, y j ≠ 0) (J : Finset U) (hJ : ∀ j ∈ J, c j ≠ 0) (hne : J.Nonempty)
    (hcol : ∀ q, ∑ j ∈ J with col j = q, c j * g j = 0) (E : Finset (Fin h))
    (hE : ∀ q, ∑ j ∈ J with r j = q, c j * y j ≠ 0 → q ∈ E) :
    5 ≤ J.card + E.card ∨ (4 ≤ J.card + E.card ∧ ∃ a b, a ≠ b ∧ J = {a, b} ∧ col a = col b) := by
  have hg0 : ∀ j, g j ≠ 0 := fun j ↦ hg.linearIndependent.ne_zero j
  have hpc : ∀ a ∈ J, ∃ b ∈ J, b ≠ a ∧ col b = col a := fun a ha ↦
    exists_partner (f := fun j ↦ c j * g j) (fun j hj ↦ mul_ne_zero (hJ j hj) (hg0 j)) col ha
      (hcol _)
  obtain ⟨a, ha⟩ := hne
  obtain ⟨e, he, hea, hcea⟩ := hpc a ha
  by_cases hJ4 : 4 ≤ J.card
  · left
    by_contra hcon
    have hJ4' : J.card = 4 := by omega
    have hE0 : E = ∅ := by rw [← Finset.card_eq_zero]; omega
    have hr0 : ∀ q, ∑ j ∈ J with r j = q, c j * y j = 0 := fun q ↦ by
      by_contra h; simpa [hE0] using hE q h
    have hpr : ∀ a ∈ J, ∃ b ∈ J, b ≠ a ∧ r b = r a := fun a ha ↦
      exists_partner (f := fun j ↦ c j * y j) (fun j hj ↦ mul_ne_zero (hJ j hj) (hy0 j)) r ha
        (hr0 _)
    obtain ⟨b, hb, hba, hrba⟩ := hpr a ha
    obtain ⟨d, hd, hde, hrde⟩ := hpr e he
    have hrea : r e ≠ r a := fun h ↦ hea (hrc _ _ h hcea)
    have hcba : col b ≠ col a := fun h ↦ hba (hrc _ _ hrba h)
    have hbe : b ≠ e := fun h ↦ hrea (h ▸ hrba)
    have hda : d ≠ a := fun h ↦ hrea (hrde.symm.trans (congrArg r h))
    have hdb : d ≠ b := fun h ↦ hrea (hrde.symm.trans ((congrArg r h).trans hrba))
    have hJe : J = {a, b, e, d} := by
      symm
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl | rfl <;> assumption
      · rw [hJ4', Finset.card_insert_of_notMem (by simp [hba.symm, hea.symm, hda.symm]),
          Finset.card_insert_of_notMem (by simp [hbe, hdb.symm]), Finset.card_pair hde.symm]
    have hcdb : col d = col b := by
      obtain ⟨j, hj, hjb, hcj⟩ := hpc b hb
      rw [hJe] at hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl
      · exact (hcba hcj.symm).elim
      · exact (hjb rfl).elim
      · exact (hcba (hcj.symm.trans hcea)).elim
      · exact hcj
    have s1 := hcol (col a)
    have s2 := hcol (col b)
    have s3 := hr0 (r a)
    have s4 := hr0 (r e)
    rw [hJe, show ({a, b, e, d} : Finset U).filter (col · = col a) = {a, e} by
      ext j; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, h⟩
        · simp
        · exact (hcba h).elim
        · simp
        · exact (hcba (hcdb.symm.trans h)).elim
      · rintro (rfl | rfl) <;> simp [hcea], Finset.sum_pair hea.symm] at s1
    rw [hJe, show ({a, b, e, d} : Finset U).filter (col · = col b) = {b, d} by
      ext j; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, h⟩
        · exact (hcba h.symm).elim
        · simp
        · exact (hcba (h.symm.trans hcea)).elim
        · simp
      · rintro (rfl | rfl) <;> simp [hcdb], Finset.sum_pair hdb.symm] at s2
    rw [hJe, show ({a, b, e, d} : Finset U).filter (r · = r a) = {a, b} by
      ext j; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, h⟩
        · simp
        · simp
        · exact (hrea h).elim
        · exact (hrea (hrde.symm.trans h)).elim
      · rintro (rfl | rfl) <;> simp [hrba], Finset.sum_pair hba.symm] at s3
    rw [hJe, show ({a, b, e, d} : Finset U).filter (r · = r e) = {e, d} by
      ext j; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, h⟩
        · exact (hrea h.symm).elim
        · exact (hrea (h.symm.trans hrba)).elim
        · simp
        · simp
      · rintro (rfl | rfl) <;> simp [hrde], Finset.sum_pair hde.symm] at s4
    exact false_of_grid K hg hy hy0 hba hea hda (hJ a ha) (hJ b hb) (hJ e he) (hJ d hd) s1 s2 s3 s4
  · -- all codes have the same colour
    have hall : ∀ j ∈ J, col j = col a := by
      intro j hj
      by_contra hja
      obtain ⟨j', hj', hjj, hcj⟩ := hpc j hj
      refine hJ4 ?_
      have hsub : ({a, e, j, j'} : Finset U) ⊆ J := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl <;> assumption
      refine le_trans (le_of_eq ?_) (Finset.card_le_card hsub)
      have n1 : a ≠ j := fun h ↦ hja (h ▸ rfl)
      have n2 : a ≠ j' := fun h ↦ hja (hcj.symm.trans (h ▸ rfl))
      have n3 : e ≠ j := fun h ↦ hja (h ▸ hcea)
      have n4 : e ≠ j' := fun h ↦ hja (hcj.symm.trans (h ▸ hcea))
      rw [Finset.card_insert_of_notMem (by simp [hea.symm, n1, n2]),
        Finset.card_insert_of_notMem (by simp [n3, n4]), Finset.card_pair hjj.symm]
    have hJE : J.card ≤ E.card := by
      refine Finset.card_le_card_of_injOn r (fun j hj ↦ hE _ ?_) fun j hj j' hj' h ↦
        hrc _ _ h ((hall j hj).trans (hall j' hj').symm)
      rw [Finset.sum_eq_single_of_mem j (by simpa using hj) fun j' hj' hne ↦
        (hne (hrc _ _ (Finset.mem_filter.1 hj').2 ((hall j' (Finset.mem_filter.1 hj').1).trans
          (hall j hj).symm))).elim]
      exact mul_ne_zero (hJ j hj) (hy0 j)
    have hsub : ({a, e} : Finset U) ⊆ J := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> assumption
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_pair hea.symm] at h2
    by_cases h3 : J.card = 2
    · exact Or.inr ⟨by omega, a, e, hea.symm,
        (Finset.eq_of_subset_of_card_le hsub (by rw [h3, Finset.card_pair hea.symm])).symm,
        hcea.symm⟩
    · left; omega

/-- For `k = 2`, a list with few codes has a competitor. -/
theorem hasCompetitor_two {n m h : ℕ} (hh : 1 ≤ h) (hm : 4 * h ^ 2 ≤ m) (hn : 2 * 2 ≤ n)
    {ι : Type} [Fintype ι] (x : ι → Code m 2)
    (hprop : ∀ i j, i ≠ j → ∀ c : ℝ, c ≠ 0 → (x i).val ≠ c • (x j).val)
    (hcard : 4 * Fintype.card ι < (h + 1) * m) : HasCompetitor n x := by
  classical
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
  obtain ⟨i, hi, hinj, htwo⟩ := exists_indices x (h' + 1) (by linarith) (h' + 1)
    (by rw [Nat.add_sub_cancel]; nlinarith)
  choose S hS hS' using fun j ↦ (x j).2.exists_finset
  set V : Finset ι := Finset.univ.filter fun j ↦ ∃ r, (x j).val (i r) ≠ 0 with hV
  have hVc : V.card ≤ (h' + 1) * (h' + 1) := by
    have h1 : V ⊆ Finset.univ.biUnion fun r ↦
        Finset.univ.filter fun j ↦ (x j).val (i r) ≠ 0 := fun j hj ↦ by simpa [hV] using hj
    exact (Finset.card_le_card h1).trans
      ((Finset.card_biUnion_le_card_mul _ _ _ fun r _ ↦ hi r).trans (by simp))
  set X : Finset (Fin m) := Finset.univ.image i ∪ V.biUnion S with hX
  have hiX : ∀ r, i r ∈ X := fun r ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by simp))
  have hSX : ∀ j ∈ V, ∀ l, (x j).val l ≠ 0 → l ∈ X := fun j hj l hl ↦
    Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, hj, (hS' j l).2 hl⟩)
  -- private indices
  obtain ⟨φ⟩ : Nonempty (V ↪ ((Xᶜ : Finset _) : Type)) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    simp only [Fintype.card_fin, Fintype.card_coe, Finset.card_compl]
    have h1 : X.card ≤ (h' + 1) + V.card * 2 := (Finset.card_union_le _ _).trans
      (add_le_add (Finset.card_image_le.trans (by simp))
        (Finset.card_biUnion_le_card_mul _ _ _ fun j _ ↦ hS j))
    have : 4 * (h' + 1) ^ 2 = 4 * ((h' + 1) * (h' + 1)) := by ring
    have : 1 * (h' + 1) ≤ (h' + 1) * (h' + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  set p : V → Fin m := fun j ↦ φ j with hp
  have hpi : Function.Injective p := Subtype.val_injective.comp φ.injective
  have hpX : ∀ j, p j ∉ X := fun j ↦ Finset.mem_compl.1 (φ j).2
  -- colours
  have hrex : ∀ j : V, ∃ r, (x j).val (i r) ≠ 0 := fun j ↦ (Finset.mem_filter.1 j.2).2
  choose r hr using hrex
  have hrq : ∀ (j : V) q, q ≠ r j → (x j).val (i q) = 0 := fun j q hq ↦ by
    by_contra h; exact hq (htwo _ _ _ h (hr j))
  obtain ⟨col, hrc, hsc⟩ := exists_colour r (fun j ↦ ∀ l, l ≠ i (r j) → (x j).val l = 0)
    (fun q ↦ by
      rw [Fintype.card_subtype]
      refine (Finset.card_le_card_of_injOn (fun j : V ↦ j.1) (fun j hj ↦ ?_)
        Subtype.val_injective.injOn).trans (hi q)
      have : r j = q := by simpa using hj
      simpa [← this] using hr j)
    (fun j j' hj hj' hjj ↦ by
      by_contra hne
      refine hprop j.1 j'.1 (fun h ↦ hne (Subtype.ext h))
        ((x j).val (i (r j)) / (x j').val (i (r j'))) (div_ne_zero (hr j) (hr j')) ?_
      ext l
      by_cases hl : l = i (r j)
      · rw [hl, Pi.smul_apply, smul_eq_mul, hjj, div_mul_cancel₀ _ (hr j')]
      · rw [Pi.smul_apply, hj l hl, hj' l (hjj ▸ hl), smul_zero])
  -- generic numbers
  set K := IntermediateField.adjoin ℚ (Set.range fun p : ι × Fin m ↦ (x p.1).val p.2) with hK
  have hKc : Countable K := by
    rw [← Cardinal.mk_le_aleph0_iff]
    exact (IntermediateField.cardinalMk_adjoin_le ℚ _).trans
      (max_le (max_le (Cardinal.mk_le_aleph0_iff.2 inferInstance)
        (Cardinal.mk_le_aleph0_iff.2 (Set.countable_range _).to_subtype)) le_rfl)
  obtain ⟨g, hg⟩ := exists_algebraicIndependent K hKc V
  have hxK : ∀ (j : V) l, (x j).val l ∈ K := fun j l ↦
    IntermediateField.subset_adjoin _ _ ⟨(j.1, l), rfl⟩
  -- the relations
  set w : V → (Fin m → ℝ) × (Fin (h' + 1) → ℝ) :=
    fun j ↦ ((x j).val - Pi.single (p j) 1, - Pi.single (col j) (g j)) with hw
  have hpx : ∀ j j' : V, (x j).val (p j') = 0 := fun j j' ↦ by
    by_contra h; exact hpX j' (hSX j j.2 _ h)
  set J : (V → ℝ) → Finset V := fun c ↦ Finset.univ.filter (c · ≠ 0) with hJ
  have hJc : ∀ c, ∀ j ∈ J c, c j ≠ 0 := fun c j hj ↦ by simpa [hJ] using hj
  have hsumJ : ∀ (c f : V → ℝ), ∑ j, c j * f j = ∑ j ∈ J c, c j * f j := fun c f ↦
    (Finset.sum_filter_of_ne fun j _ h ↦ left_ne_zero_of_mul h).symm
  have hvp : ∀ (c : V → ℝ) j, (∑ j, c j • w j).1 (p j) = - c j := fun c j ↦ by
    simp [hw, Prod.fst_sum, Finset.sum_apply, hpx, Pi.single_apply, hpi.eq_iff]
  have hvX : ∀ (c : V → ℝ), ∀ l ∈ X,
      (∑ j, c j • w j).1 l = ∑ j ∈ J c, c j * (x j).val l := fun c l hl ↦ by
    have : ∀ j, (Pi.single (p j) 1 : Fin m → ℝ) l = 0 := fun j ↦
      Pi.single_eq_of_ne (fun h ↦ hpX j (by rw [← h]; exact hl)) _
    rw [← hsumJ]
    simp [hw, Prod.fst_sum, Finset.sum_apply, this]
  have hvi : ∀ (c : V → ℝ) q, (∑ j, c j • w j).1 (i q) =
      ∑ j ∈ J c with r j = q, c j * (x j).val (i (r j)) := fun c q ↦ by
    rw [hvX c _ (hiX q)]
    refine Eq.trans ?_ (Finset.sum_filter (s := J c) _ _).symm
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with h
    · rw [h]
    · rw [hrq j q (Ne.symm h), mul_zero]
  have hvf : ∀ (c : V → ℝ) q, (∑ j, c j • w j).2 q = - ∑ j ∈ J c with col j = q, c j * g j :=
    fun c q ↦ by
      rw [Finset.sum_filter]
      have := hsumJ c fun j ↦ if col j = q then g j else 0
      simp only [mul_ite, mul_zero] at this
      rw [← this]
      simp [hw, Prod.snd_sum, Finset.sum_apply, Pi.single_apply, eq_comm]
  have hpS : ∀ (c : V → ℝ) (S0 : Finset (Fin m)),
      (∀ l, l ∈ S0 ↔ (∑ j, c j • w j).1 l ≠ 0) → (J c).image p ⊆ S0 := fun c S0 hS0 l hl ↦ by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hl
    rw [hS0, hvp]
    exact neg_ne_zero.2 (hJc c j hj)
  have h0 : ∀ v : Fin m → ℝ, (v, (0 : Fin (h' + 1) → ℝ)) ∈ Submodule.span ℝ (Set.range w) →
      IsSparse (2 * 2) v → v = 0 := by
    intro v hvf' hs
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hvf'
    obtain ⟨S0, hS0, hS0'⟩ := hs.exists_finset
    have hv1 : (∑ j, c j • w j).1 = v := by rw [hc]
    by_contra hv0
    have hne : (J c).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
      refine hv0 (congrArg Prod.fst (hc.symm.trans (Finset.sum_eq_zero fun j hj ↦ ?_)))
      rw [not_not.1 (h hj), zero_smul]
    have hcol : ∀ q, ∑ j ∈ J c with col j = q, c j * g j = 0 := fun q ↦ by
      have := hvf c q
      rw [hc] at this
      simpa using this
    set E : Finset (Fin (h' + 1)) := Finset.univ.filter fun q ↦ v (i q) ≠ 0 with hE
    have hsub : (J c).image p ∪ E.image i ⊆ S0 := by
      refine Finset.union_subset (hpS c S0 (fun l ↦ by rw [hv1]; exact hS0' l)) fun l hl ↦ ?_
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hl
      exact (hS0' _).2 (Finset.mem_filter.1 hq).2
    have hcu : ((J c).image p ∪ E.image i).card = (J c).card + E.card := by
      rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ hpi,
        Finset.card_image_of_injective _ hinj]
      rw [Finset.disjoint_left]
      intro l hl hl'
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hl
      obtain ⟨q, -, h⟩ := Finset.mem_image.1 hl'
      exact hpX j (h ▸ hiX q)
    have hle := (Finset.card_le_card hsub).trans hS0
    rcases relation_cases K r col hrc hg (y := fun j ↦ (x j).val (i (r j))) (c := c)
      (fun j ↦ hxK j _) hr (J c) (hJc c) hne hcol E (fun q hq ↦ by
        rw [← hvi, hv1] at hq; simpa [hE] using hq) with h5 | ⟨h4, a, b, hab, hJab, hcab⟩
    · omega
    · -- two codes of the same colour, one of them with an entry outside
      obtain ⟨l, hlX, hl0, hlC⟩ : ∃ l ∈ X, ((x a).val l ≠ 0 ∨ (x b).val l ≠ 0) ∧
          ∀ q, l ≠ i q := by
        by_contra hcon
        push Not at hcon
        have : ∀ j : V, (∀ l ∈ X, (x j).val l ≠ 0 → ∃ q, l = i q) →
            ∀ l, l ≠ i (r j) → (x j).val l = 0 := fun j hj l hl ↦ by
          by_contra h
          obtain ⟨q, rfl⟩ := hj l (hSX j j.2 l h) h
          exact h (hrq j q fun h ↦ hl (h ▸ rfl))
        exact hab (hsc a b (this a fun l hl h ↦ hcon l hl (Or.inl h))
          (this b fun l hl h ↦ hcon l hl (Or.inr h)) hcab)
      have hlS : l ∈ S0 := by
        rw [hS0', ← hv1, hvX c l hlX, hJab, Finset.sum_pair hab]
        intro h0
        have hg0 := hcol (col a)
        rw [Finset.filter_true_of_mem (by simp [hJab, hcab]), hJab, Finset.sum_pair hab] at hg0
        have hca := hJc c a (by simp [hJab])
        have h3 : c a * (- (x b).val l * g a + (x a).val l * g b) = 0 := by
          linear_combination g b * h0 - (x b).val l * hg0
        have h4 := (mul_eq_zero.1 h3).resolve_left hca
        have h5 := coeff_eq_zero hg.linearIndependent {a, b}
          (fun j ↦ if j = a then - (x b).val l else (x a).val l)
          (fun j ↦ by split_ifs <;> simp [hxK]) (by
            rw [Finset.sum_pair hab]; simpa [hab.symm] using h4)
        have h6 := h5 a (by simp)
        have h7 := h5 b (by simp)
        simp only [hab.symm, ite_true, ite_false, neg_eq_zero] at h6 h7
        exact hl0.elim (· h7) (· h6)
      have h6 := (Finset.card_le_card (Finset.insert_subset hlS hsub)).trans hS0
      rw [Finset.card_insert_of_notMem, hcu] at h6
      · omega
      · rw [Finset.mem_union, not_or]
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
          exact hpX j hlX
        · obtain ⟨q, -, h⟩ := Finset.mem_image.1 h
          exact hlC q h.symm
  have h1 : ∀ v : Fin m → ℝ, ∀ f : Fin (h' + 1) → ℝ, (v, f) ∈ Submodule.span ℝ (Set.range w) →
      IsSparse 1 v → f = 0 := by
    intro v f hvf' hs
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hvf'
    obtain ⟨S0, hS0, hS0'⟩ := hs.exists_finset
    have hv1 : (∑ j, c j • w j).1 = v := by rw [hc]
    have hsub := hpS c S0 (fun l ↦ by rw [hv1]; exact hS0' l)
    have hle := (Finset.card_le_card hsub).trans hS0
    rw [Finset.card_image_of_injective _ hpi] at hle
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hle with h | h
    · ext q
      have := hvf c q
      rw [hc, Finset.card_eq_zero.1 h] at this
      simpa using this
    · exfalso
      obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h
      have h2 : i (r a) ∈ S0 := by
        rw [hS0', ← hv1, hvX c _ (hiX _), ha, Finset.sum_singleton]
        exact mul_ne_zero (hJc c a (by simp [ha])) (hr a)
      have h3 : p a ∈ S0 := hsub (Finset.mem_image_of_mem _ (by simp [ha]))
      have h4 := Finset.card_le_one.1 hS0 _ h2 _ h3
      exact hpX a (h4 ▸ hiX _)
  obtain ⟨L, A, hL, hLA, hA, hf⟩ := exists_linearMap (n := n) (by omega) hn _ h0 h1
    (Pi.single 0 1) (by simp)
  -- the competitor
  set P : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) × (Fin (h' + 1) → ℝ) :=
    { toFun := fun z ↦ (fun l ↦ if ∃ q, i q = l then 0 else z l, fun q ↦ z (i q))
      map_add' := fun z z' ↦ by
        ext l
        · simp only [Pi.add_apply, Prod.fst_add]
          split_ifs <;> simp
        · simp
      map_smul' := fun a z ↦ by
        ext l
        · simp only [Pi.smul_apply, smul_eq_mul, Prod.smul_fst, RingHom.id_apply]
          split_ifs <;> simp
        · simp } with hP
  have hB : ∀ z, LinearMap.toMatrix' (L ∘ₗ P) *ᵥ z = L (P z) := fun z ↦ by
    rw [LinearMap.toMatrix'_mulVec]; rfl
  have hPX : ∀ u : Fin m → ℝ, (∀ r, u (i r) = 0) → P u = (u, 0) := fun u hu ↦ by
    ext l
    · simp only [hP, LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs with h
      · obtain ⟨r, rfl⟩ := h; exact (hu r).symm
      · rfl
    · simp [hP, hu]
  have hPs : ∀ q, P (Pi.single (i q) 1) = (0, Pi.single q 1) := fun q ↦ by
    ext l
    · simp only [hP, LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs with h
      · rfl
      · exact Pi.single_eq_of_ne (fun h' ↦ h ⟨q, h'.symm⟩) _
    · simp [hP, Pi.single_apply, hinj.eq_iff]
  refine ⟨A, LinearMap.toMatrix' (L ∘ₗ P), hA, fun j ↦ ?_, i 0, fun l c ↦ ?_⟩
  · by_cases hj : ∃ r, (x j).val (i r) ≠ 0
    · set j' : V := ⟨j, by simpa [hV] using hj⟩
      refine ⟨⟨g j' • Pi.single (i (col j')) 1 + Pi.single (p j') 1,
        isSparse_of_subset {i (col j'), p j'} Finset.card_le_two fun l hl ↦ ?_⟩, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
        simp [hl]
      · rw [hB, hLA, map_add, map_smul, hPs, hPX _ fun q ↦
          Pi.single_eq_of_ne (fun h ↦ hpX j' (by rw [← h]; exact hiX q)) _, eq_comm, ← sub_eq_zero, ← map_sub]
        convert hL _ (Submodule.subset_span ⟨j', rfl⟩) using 2
        ext l
        · simp [hw, j']
        · simp [hw, Pi.single_apply]
    · push Not at hj
      exact ⟨x j, by rw [hB, hLA, hPX _ hj]⟩
  · rw [← Matrix.mulVec_single_one, hB, hPs]
    exact hf l c

/-- For `k = 2`, no list of at most `m^(3/2) / 8` codes works for every dictionary with the
spark condition. -/
theorem two_sparse_lower_bound (n m : ℕ)
    (hm : 4 ≤ m) (hn : 4 ≤ n) :
    ∀ N : ℕ, (N : ℝ) ≤ (m : ℝ) ^ (3 / 2 : ℝ) / 8 →
      ¬ ∃ x : Fin N → Code m 2, WorksForEverySpark n x := by
  rintro N hN ⟨x, hx⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hsq : ((m : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (m : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm0.le]; norm_num
  have hN' : 64 * N ^ 2 ≤ m ^ 3 := by
    have h1 : (8 * N : ℝ) ^ 2 ≤ ((m : ℝ) ^ (3 / 2 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    rw [hsq] at h1
    have : (64 : ℝ) * N ^ 2 ≤ m ^ 3 := by linarith
    exact_mod_cast this
  by_cases hNm : N < m
  · obtain ⟨A, hA⟩ := exists_sparkCondition (m := m) (n := n) (k := 2) (by omega) hn
    exact single_dictionary_lower_bound n m 2 (by omega) hm hn N hNm ⟨x, A, hA, hx A hA⟩
  push Not at hNm
  obtain ⟨A, B, hA, hB, a, ha⟩ : HasCompetitor n x := HasCompetitor.of_forall x
    fun ι _ y hy hprop ↦ by
      have h1 : 4 * N / m * m ≤ 4 * N := Nat.div_mul_le_self _ _
      have h2 : 4 * N < (4 * N / m + 1) * m := by
        have := Nat.lt_div_mul_add (a := 4 * N) (b := m) (by omega)
        rw [add_mul, one_mul]; exact this
      refine hasCompetitor_two (h := 4 * N / m) ?_ ?_ hn y hprop (by omega)
      · exact (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
      · have h3 : (4 * N / m * m) ^ 2 ≤ (4 * N) ^ 2 := Nat.pow_le_pow_left h1 2
        refine Nat.le_of_mul_le_mul_right (c := m ^ 2) ?_ (by positivity)
        calc 4 * (4 * N / m) ^ 2 * m ^ 2 = 4 * (4 * N / m * m) ^ 2 := by ring
          _ ≤ 4 * (4 * N) ^ 2 := by omega
          _ = 64 * N ^ 2 := by ring
          _ ≤ m ^ 3 := hN'
          _ = m * m ^ 2 := by ring
  exact not_determines hB a ha (hx A hA)

end SparseDictionary
