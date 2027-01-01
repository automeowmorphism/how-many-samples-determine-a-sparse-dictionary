module

public import Sparse.Generic
public import Sparse.Spark

/-!
# Almost every matrix has generic entries
-/

@[expose] public section

namespace SparseDictionary

open MeasureTheory
open scoped Matrix

variable {n m k : ℕ}

/-- A set that meets every line through a point `p` in a countable set has measure zero. -/
theorem measure_eq_zero_of_lines {f : (Fin n → Fin m → ℝ) → ℝ} (hf : Continuous f)
    (p : Fin n → Fin m → ℝ) (h : ∀ a, {t : ℝ | f (p + t • a) = 0}.Countable) :
    volume {a | f a = 0} = 0 := by
  set S : Set (ℝ × (Fin n → Fin m → ℝ)) := {q | f (p + q.1 • q.2) = 0} with hS
  have hSm : MeasurableSet S := (isClosed_singleton.preimage (hf.comp (by fun_prop :
    Continuous fun q : ℝ × (Fin n → Fin m → ℝ) ↦ p + q.1 • q.2))).measurableSet
  have h1 : (volume.prod volume : Measure (ℝ × (Fin n → Fin m → ℝ))) S = 0 := by
    rw [← Measure.prod_swap, Measure.map_apply measurable_swap hSm,
      Measure.measure_prod_null (measurable_swap hSm)]
    exact Filter.Eventually.of_forall fun a ↦ (h a).measure_zero _
  have h2 := Measure.ae_ae_of_ae_prod (measure_eq_zero_iff_ae_notMem.1 h1)
  have h3 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
  obtain ⟨t, ht, ht0⟩ := (h2.and h3).exists
  have h4 : volume {a : Fin n → Fin m → ℝ | f (p + t • a) = 0} = 0 :=
    measure_eq_zero_iff_ae_notMem.2 ht
  have h5 : {a : Fin n → Fin m → ℝ | f (p + t • a) = 0} =
      (t • ·) ⁻¹' ((p + ·) ⁻¹' {a | f a = 0}) := rfl
  rw [h5, Measure.addHaar_preimage_smul _ ht0, measure_preimage_add] at h4
  exact (mul_eq_zero.1 h4).resolve_left (by
    simp [ht0])

/-- The entries of almost every matrix are algebraically independent, also together with given
algebraically independent numbers. -/
theorem ae_algebraicIndependent {κ : Type} [Finite κ] {c : κ → ℝ}
    (hc : AlgebraicIndependent ℚ c) :
    ∀ᵐ a : Fin n → Fin m → ℝ, AlgebraicIndependent ℚ
      (Sum.elim (fun q : Fin n × Fin m ↦ a q.1 q.2) c) := by
  set K := IntermediateField.adjoin ℚ (Set.range c) with hK
  have hKc : Countable K := by
    rw [← Cardinal.mk_le_aleph0_iff]
    exact (IntermediateField.cardinalMk_adjoin_le ℚ _).trans
      (max_le (max_le (Cardinal.mk_le_aleph0_iff.2 inferInstance)
        (Cardinal.mk_le_aleph0_iff.2 (Set.countable_range _).to_subtype)) le_rfl)
  obtain ⟨p, hp⟩ := exists_algebraicIndependent K hKc (Fin n × Fin m)
  have hpc : AlgebraicIndependent ℚ (Sum.elim p c) := hc.sumElim_of_tower (S := K) (by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨c i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩, rfl⟩) hp
  have h : ∀ Q : MvPolynomial ((Fin n × Fin m) ⊕ κ) ℚ, Q ≠ 0 → ∀ᵐ a : Fin n → Fin m → ℝ,
      MvPolynomial.aeval (Sum.elim (fun q : Fin n × Fin m ↦ a q.1 q.2) c) Q ≠ 0 := by
    intro Q hQ
    rw [ae_iff]
    simp only [not_not]
    refine measure_eq_zero_of_lines ?_ (fun r i ↦ p (r, i)) fun a ↦ ?_
    · simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map]
      refine (MvPolynomial.continuous_eval _).comp (continuous_pi ?_)
      rintro (q | i)
      · exact (continuous_apply q.2).comp (continuous_apply q.1)
      · exact continuous_const
    · obtain ⟨q, hqdef⟩ : ∃ q : Polynomial ℝ, q = MvPolynomial.aeval (Sum.elim
        (fun q : Fin n × Fin m ↦ Polynomial.C (p q) + Polynomial.X * Polynomial.C (a q.1 q.2))
        fun i ↦ Polynomial.C (c i)) Q := ⟨_, rfl⟩
      have hq : ∀ t : ℝ, q.eval t = MvPolynomial.aeval (Sum.elim (fun q : Fin n × Fin m ↦
          p q + t * a q.1 q.2) c) Q := fun t ↦ by
        rw [hqdef, ← Polynomial.coe_aeval_eq_eval, ← AlgHom.restrictScalars_apply ℚ,
          ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
        congr 2
        funext i
        rcases i with q | i
        · simp only [Sum.elim_inl, AlgHom.restrictScalars_apply, Polynomial.coe_aeval_eq_eval,
            Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        · simp only [Sum.elim_inr, AlgHom.restrictScalars_apply, Polynomial.coe_aeval_eq_eval,
            Polynomial.eval_C]
      have hq0 : q ≠ 0 := by
        intro h0
        have := hq 0
        rw [h0, Polynomial.eval_zero] at this
        simp only [zero_mul, add_zero] at this
        exact hQ (hpc.eq_zero_of_aeval_eq_zero Q this.symm)
      refine (Polynomial.finite_setOfPred_isRoot hq0).countable.mono fun t ht ↦ ?_
      rw [Set.mem_ofPred_eq, Polynomial.IsRoot, hq]
      exact ht
  filter_upwards [ae_all_iff.2 fun Q : {Q : MvPolynomial ((Fin n × Fin m) ⊕ κ) ℚ // Q ≠ 0} ↦
    h Q.1 Q.2] with a ha
  rw [algebraicIndependent_iff]
  intro Q hQ
  by_contra hne
  exact ha ⟨Q, hne⟩ hQ

/-- A matrix with generic entries has the spark condition. -/
theorem sparkCondition_of_algebraicIndependent (hn : 2 * k ≤ n) {A : Matrix (Fin n) (Fin m) ℝ}
    (hA : AlgebraicIndependent ℚ fun q : Fin n × Fin m ↦ A q.1 q.2) : SparkCondition k A := by
  classical
  refine sparkCondition_of_eq_zero fun w S hS hw h ↦ ?_
  by_contra hne
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hne
  have hi₀ : w i₀ ≠ 0 := hi₀
  have hi₀S : i₀ ∈ S := by by_contra h; exact hi₀ (hw _ h)
  set G : Finset ℝ := (S.erase i₀).image fun i ↦ w i / w i₀ with hG
  have h1 := card_le_of_mem_adjoin hA G (Finset.univ.image fun r : Fin n ↦ (r, i₀)) fun q hq ↦ by
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hq
    have h2 : A r i₀ = - ∑ i ∈ S.erase i₀, A r i * (w i / w i₀) := by
      have h3 : ∑ i ∈ S, A r i * w i = 0 := by
        refine Eq.trans ?_ (congrFun h r)
        exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by rw [hw i hi, mul_zero]
      rw [← Finset.add_sum_erase _ _ hi₀S] at h3
      simp_rw [← mul_div_assoc]
      rw [← Finset.sum_div, ← neg_div, eq_div_iff hi₀]
      linarith
    change A r i₀ ∈ _
    rw [h2]
    refine neg_mem (sum_mem fun i hi ↦ mul_mem ?_ ?_)
    · refine IntermediateField.subset_adjoin _ _ (Or.inr ⟨(r, i), ?_, rfl⟩)
      simpa using (Finset.ne_of_mem_erase hi).symm
    · exact IntermediateField.subset_adjoin _ _ (Or.inl (Finset.mem_image_of_mem _ hi))
  rw [Finset.card_image_of_injective _ fun r r' h ↦ (Prod.ext_iff.1 h).1] at h1
  have h2 : G.card ≤ _ := Finset.card_image_le
  have h3 := Finset.card_erase_add_one hi₀S
  simp only [Finset.card_univ, Fintype.card_fin] at h1
  omega

/-- Almost every dictionary with at least `2 * k` rows has the spark condition. -/
theorem ae_spark (n m k : ℕ) (hn : 2 * k ≤ n) :
    AlmostEveryMatrix n m (SparkCondition k) := by
  have h := ae_algebraicIndependent (n := n) (m := m) (c := (Empty.elim : Empty → ℝ))
    (algebraicIndependent_empty_type_iff.2 (algebraMap ℚ ℝ).injective)
  filter_upwards [h] with a ha
  exact sparkCondition_of_algebraicIndependent hn (ha.comp Sum.inl Sum.inl_injective)

end SparseDictionary
