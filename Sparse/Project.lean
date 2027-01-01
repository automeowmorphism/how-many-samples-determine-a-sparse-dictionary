module

public import Sparse.Spark

/-!
# Generic linear maps

A generic linear map to a space of dimension `n` is injective on finitely many given subspaces of
dimension at most `n`. So a list that works for dictionaries with `2 k` rows also works for more
rows.
-/

@[expose] public section

namespace SparseDictionary

open scoped Matrix

theorem exists_linearMap_injOn (n : ℕ) {ι : Type} [Finite ι] (d : ℕ) :
    ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V],
      Module.finrank ℝ V = d → ∀ E : ι → Submodule ℝ V, (∀ i, Module.finrank ℝ (E i) ≤ n) →
      ∃ f : V →ₗ[ℝ] (Fin n → ℝ), ∀ i, ∀ v ∈ E i, f v = 0 → v = 0 := by
  induction d with
  | zero =>
    intro V _ _ _ hV E _
    have := Module.finrank_zero_iff.1 hV
    exact ⟨0, fun _ v _ _ ↦ Subsingleton.elim v 0⟩
  | succ d ih =>
    intro V _ _ _ hV E hE
    by_cases hdn : d + 1 ≤ n
    · set p : Fin n → Fin (d + 1) := fun i ↦ if h : (i : ℕ) < d + 1 then ⟨i, h⟩ else 0 with hp
      have hps : Function.Surjective p := fun i ↦ ⟨⟨i, i.2.trans_le hdn⟩, by
        simp only [hp, i.2, dite_true]⟩
      obtain ⟨f, hf⟩ : ∃ f : V →ₗ[ℝ] (Fin n → ℝ), Function.Injective f :=
        ⟨LinearMap.funLeft ℝ ℝ p ∘ₗ (Module.finBasisOfFinrankEq ℝ V hV).equivFun.toLinearMap, by
          rw [LinearMap.coe_comp]
          exact (LinearMap.funLeft_injective_of_surjective ℝ ℝ p hps).comp
            (LinearEquiv.injective _)⟩
      exact ⟨f, fun _ v _ hv ↦ hf (hv.trans (map_zero f).symm)⟩
    · obtain ⟨w, hw⟩ : ∃ w, ∀ i, w ∉ E i := by
        by_contra h
        push Not at h
        obtain ⟨i, hi⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (p := E)
          (Set.eq_univ_of_forall fun v ↦ Set.mem_iUnion.2 (h v))
        have := hE i
        rw [hi, finrank_top] at this
        omega
      rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
      · exact ⟨0, fun i ↦ (hι.false i).elim⟩
      have hw0 : w ≠ 0 := fun h ↦ hw i₀ (h ▸ zero_mem _)
      have hq : Module.finrank ℝ (V ⧸ Submodule.span ℝ {w}) = d := by
        have := Submodule.finrank_quotient_add_finrank (Submodule.span ℝ {w})
        rw [finrank_span_singleton hw0] at this
        omega
      obtain ⟨f, hf⟩ := ih _ hq (fun i ↦ (E i).map (Submodule.mkQ (Submodule.span ℝ {w})))
        fun i ↦ (Submodule.finrank_map_le _ _).trans (hE i)
      refine ⟨f ∘ₗ Submodule.mkQ (Submodule.span ℝ {w}), fun i v hv h ↦ ?_⟩
      have h1 := hf i _ (Submodule.mem_map_of_mem hv) h
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton] at h1
      obtain ⟨c, rfl⟩ := h1
      by_cases hc : c = 0
      · simp [hc]
      · exact absurd (((E i).smul_mem_iff hc).1 hv) (hw i)

variable {n m k N : ℕ}

/-- Some projection to dimension `2 k` keeps the spark condition. -/
theorem SparkCondition.exists_mul {A : Matrix (Fin n) (Fin m) ℝ} (hA : SparkCondition k A) :
    ∃ P : Matrix (Fin (2 * k)) (Fin n) ℝ, SparkCondition k (P * A) := by
  classical
  obtain ⟨f, hf⟩ := exists_linearMap_injOn (2 * k) (ι := {S : Finset (Fin m) // S.card ≤ 2 * k})
    n (Fin n → ℝ) (by simp) (fun S ↦ Submodule.span ℝ (A.col '' S.1)) fun S ↦ by
      rw [← Finset.coe_image]
      exact (finrank_span_finset_le_card _).trans (Finset.card_image_le.trans S.2)
  refine ⟨LinearMap.toMatrix' f, sparkCondition_of_eq_zero fun w S hS hw h ↦ ?_⟩
  rw [← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec] at h
  exact hA.eq_zero S hS hw (hf ⟨S, hS⟩ _ (mem_span_col_iff.2 ⟨w, hw, rfl⟩) h)

/-- A list that works for `2 k` rows and is not contained in a hyperplane works for more rows. -/
theorem WorksForEverySpark.of_two_mul {x : Fin N → Code m k}
    (hx : ∀ h : Fin m → ℝ, (∀ j, h ⬝ᵥ (x j).val = 0) → h = 0)
    (hw : WorksForEverySpark (2 * k) x) : WorksForEverySpark n x := by
  intro A hA B z hz
  obtain ⟨P, hP⟩ := hA.exists_mul
  obtain ⟨σ, d, hd, -, hdz⟩ := hw (P * A) hP (P * B) z fun j ↦ by
    rw [← Matrix.mulVec_mulVec, hz j, Matrix.mulVec_mulVec]
  refine ⟨σ, d, hd, fun i r ↦ ?_, hdz⟩
  have := hx (fun l ↦ B r (σ.symm l) * (d (σ.symm l))⁻¹ - A r l) fun j ↦ by
    have h := congrFun (hz j) r
    simp only [Matrix.mulVec, dotProduct] at h ⊢
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [sub_eq_zero, ← h, ← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hdz j l, Equiv.symm_apply_apply, mul_assoc]
  have h := congrFun this (σ i)
  simp only [Equiv.symm_apply_apply, Pi.zero_apply, sub_eq_zero] at h
  rw [← h, inv_mul_cancel_right₀ (hd i)]

end SparseDictionary
