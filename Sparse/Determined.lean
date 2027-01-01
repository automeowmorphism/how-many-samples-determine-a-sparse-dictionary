module

public import Sparse.Jacobian
public import Sparse.Rigid
public import Sparse.Codes

/-!
# Generic codes on cyclic intervals

For a generic dictionary and generic codes on the cyclic intervals, every competing dictionary
spans the columns in each interval.
-/

@[expose] public section

namespace SparseDictionary

open scoped Matrix

variable {n m k : ℕ}

/-- Without the code at `i`, the dictionary and the codes are algebraic over the data, one entry of
each column, and the unused numbers. -/
theorem exists_mem_algClosure (hk : 1 ≤ k) (hm : 2 * k ≤ m) (hn : 2 * k ≤ n)
    {A : Matrix (Fin n) (Fin m) ℝ} {c : (Fin m ⊕ Fin m) × Fin m → ℝ}
    (hθ : AlgebraicIndependent ℚ (Sum.elim (fun q : Fin n × Fin m ↦ A q.1 q.2) c)) (i : Fin m) :
    ∃ p : Fin m → Fin n, ∀ W : Set ℝ,
      (∀ h ≠ Sum.inl i, ∀ r, ∑ t ∈ interval k h, c (h, t) * A r t ∈ IntermediateField.adjoin ℚ W) →
      (∀ t, A (p t) t ∈ W) →
      (∀ h ≠ Sum.inl i, ∀ t ∉ interval k h, c (h, t) ∈ W) →
      (∀ r t, A r t ∈ algClosure W) ∧ ∀ h ≠ Sum.inl i, ∀ t, c (h, t) ∈ algClosure W := by
  classical
  obtain ⟨A₀, hA₀⟩ := exists_sparkCondition (n := n) (m := m) hk hn
  choose p hp using fun t ↦ Function.ne_iff.1 (hA₀.col_ne_zero hk t)
  refine ⟨p, fun W h1 h2 h3 ↦ ?_⟩
  let H := {h : Fin m ⊕ Fin m // h ≠ Sum.inl i}
  let Θ := (Fin n × Fin m) ⊕ (H × Fin m)
  let R := (H × Fin n) ⊕ (Fin m ⊕ {q : H × Fin m // q.2 ∉ interval k q.1.1})
  let f : Θ → (Fin n × Fin m) ⊕ ((Fin m ⊕ Fin m) × Fin m) :=
    Sum.map id fun q ↦ (q.1.1, q.2)
  have hf : Function.Injective f := Sum.map_injective.2
    ⟨Function.injective_id, fun q q' h ↦ Prod.ext (Subtype.ext (Prod.ext_iff.1 h).1)
      (Prod.ext_iff.1 h).2⟩
  let P : R → MvPolynomial Θ ℚ := Sum.elim
    (fun q ↦ ∑ t ∈ interval k q.1.1,
      MvPolynomial.X (Sum.inr (q.1, t)) * MvPolynomial.X (Sum.inl (q.2, t)))
    (Sum.elim (fun t ↦ MvPolynomial.X (Sum.inl (p t, t))) fun q ↦ MvPolynomial.X (Sum.inr q.1))
  let θ₀ : Θ → ℝ := Sum.elim (fun q ↦ A₀ q.1 q.2) fun q ↦ special i q.1.1 q.2
  let pr : Θ → (Θ → ℝ) →L[ℝ] ℝ := fun s ↦ ContinuousLinearMap.proj s
  let T : R → (Θ → ℝ) →L[ℝ] ℝ := Sum.elim
    (fun q ↦ ∑ t ∈ interval k q.1.1, (θ₀ (Sum.inr (q.1, t)) • pr (Sum.inl (q.2, t)) +
      θ₀ (Sum.inl (q.2, t)) • pr (Sum.inr (q.1, t))))
    (Sum.elim (fun t ↦ pr (Sum.inl (p t, t))) fun q ↦ pr (Sum.inr q.1))
  have hpr : ∀ s : Θ, HasStrictFDerivAt (fun x : Θ → ℝ ↦ x s) (pr s) θ₀ := fun s ↦
    hasStrictFDerivAt_apply s θ₀
  have key := mem_algClosure_of_injective (hθ.comp f hf) P θ₀ T (by
    rintro (q | t | q)
    · simp only [P, T, Sum.elim_inl, map_sum, map_mul, MvPolynomial.aeval_X]
      exact HasStrictFDerivAt.fun_sum fun t _ ↦ (hpr _).mul (hpr _)
    · simpa only [P, T, Sum.elim_inl, Sum.elim_inr, MvPolynomial.aeval_X] using hpr _
    · simpa only [P, T, Sum.elim_inr, MvPolynomial.aeval_X] using hpr _) (by
    intro v hv
    obtain ⟨h4, h5⟩ := eq_zero_of_special hk hm hA₀ hp i (fun r t ↦ v (Sum.inl (r, t)))
      (fun h t ↦ if hh : h ≠ Sum.inl i then v (Sum.inr (⟨h, hh⟩, t)) else 0)
      (fun h hh r ↦ by
        have := hv (Sum.inl (⟨h, hh⟩, r))
        simpa [T, pr, θ₀, hh] using this)
      (fun t ↦ hv (Sum.inr (Sum.inl t)))
    funext s
    rcases s with ⟨r, t⟩ | ⟨⟨h, hh⟩, t⟩
    · exact congrFun (congrFun h4 r) t
    · by_cases ht : t ∈ interval k h
      · simpa [hh] using h5 h hh t ht
      · exact hv (Sum.inr (Sum.inr ⟨(⟨h, hh⟩, t), ht⟩)))
  have hle := algClosure_le (W := Set.range fun ρ ↦ MvPolynomial.aeval
      ((Sum.elim (fun q : Fin n × Fin m ↦ A q.1 q.2) c) ∘ f) (P ρ)) (W' := W) (by
    rintro _ ⟨q | t | q, rfl⟩
    · simpa [P, f] using h1 q.1.1 q.1.2 q.2
    · simpa [P, f] using IntermediateField.subset_adjoin _ _ (h2 t)
    · simpa [P, f] using IntermediateField.subset_adjoin _ _ (h3 q.1.1.1 q.1.1.2 q.1.2 q.2))
  exact ⟨fun r t ↦ hle (key (Sum.inl (r, t))), fun h hh t ↦ hle (key (Sum.inr (⟨h, hh⟩, t)))⟩

theorem spannedBy_of_generic (hk : 1 ≤ k) (hm : 2 * k ≤ m) (hn : 2 * k ≤ n)
    {A B : Matrix (Fin n) (Fin m) ℝ} {c : (Fin m ⊕ Fin m) × Fin m → ℝ}
    (hθ : AlgebraicIndependent ℚ (Sum.elim (fun q : Fin n × Fin m ↦ A q.1 q.2) c))
    {z : Fin m ⊕ Fin m → Fin m → ℝ} {T : Fin m ⊕ Fin m → Finset (Fin m)}
    (hTk : ∀ h, (T h).card ≤ k) (hT : ∀ h, ∀ t ∉ T h, z h t = 0)
    (hz : ∀ h, B *ᵥ z h = ∑ t ∈ interval k h, c (h, t) • A.col t) (i : Fin m) :
    SpannedBy A B (startingAt k i) (T (Sum.inl i)) := by
  classical
  intro i₀ hi₀
  by_contra hne
  obtain ⟨p, hp⟩ := exists_mem_algClosure hk hm hn hθ i
  -- scale the columns of `B`
  have hρ : ∀ t, ∃ r₀, B r₀ t = 0 → ∀ r, B r t = 0 := fun t ↦ by
    by_cases h : ∀ r, B r t = 0
    · exact ⟨⟨0, by omega⟩, fun _ ↦ h⟩
    · push Not at h
      exact ⟨h.choose, fun h' ↦ absurd h' h.choose_spec⟩
  choose ρ hρ using hρ
  set b : Fin m → Fin n → ℝ := fun t r ↦ B r t / B (ρ t) t with hb
  set u : Fin m ⊕ Fin m → Fin m → ℝ := fun h t ↦ z h t * B (ρ t) t with hu
  have hbu : ∀ h r t, B r t * z h t = b t r * u h t := fun h r t ↦ by
    by_cases h0 : B (ρ t) t = 0
    · simp [hb, hρ t h0 r, h0]
    · simp only [hb, hu]; field_simp
  let H := {h : Fin m ⊕ Fin m // h ≠ Sum.inl i}
  let V := {q : Fin n × Fin m // q.1 ≠ ρ q.2} ⊕ {q : H × Fin m // q.2 ∈ T q.1.1} ⊕ Fin m ⊕
    {q : H × Fin m // q.2 ∉ interval k q.1.1} ⊕ {t : Fin m // t ≠ i₀}
  let w : V → ℝ := Sum.elim (fun q ↦ b q.1.2 q.1.1) <| Sum.elim (fun q ↦ u q.1.1.1 q.1.2) <|
    Sum.elim (fun t ↦ A (p t) t) <| Sum.elim (fun q ↦ c (q.1.1.1, q.1.2)) fun t ↦ c (Sum.inl i, t.1)
  set W : Finset ℝ := Finset.univ.image w with hW
  have hw : ∀ v, w v ∈ (W : Set ℝ) := fun v ↦ by simp [hW]
  have hbW : ∀ t r, b t r ∈ IntermediateField.adjoin ℚ (W : Set ℝ) := fun t r ↦ by
    by_cases hr : r = ρ t
    · subst hr
      by_cases h0 : B (ρ t) t = 0
      · simp only [hb, h0, div_zero]; exact zero_mem _
      · simp only [hb, div_self h0]; exact one_mem _
    · exact IntermediateField.subset_adjoin _ _ (hw (Sum.inl ⟨(r, t), hr⟩))
  have huW : ∀ h ≠ Sum.inl i, ∀ t, u h t ∈ IntermediateField.adjoin ℚ (W : Set ℝ) := by
    intro h hh t
    by_cases ht : t ∈ T h
    · exact IntermediateField.subset_adjoin _ _ (hw (Sum.inr (Sum.inl ⟨(⟨h, hh⟩, t), ht⟩)))
    · simp only [hu, hT h t ht, zero_mul]; exact zero_mem _
  obtain ⟨hA, hc⟩ := hp W (fun h hh r ↦ by
      have h1 := congrFun (hz h) r
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply] at h1
      rw [← h1]
      simp only [Matrix.mulVec, dotProduct, hbu]
      exact sum_mem fun t _ ↦ mul_mem (hbW t r) (huW h hh t))
    (fun t ↦ hw (Sum.inr (Sum.inr (Sum.inl t))))
    (fun h hh t ht ↦ hw (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨(⟨h, hh⟩, t), ht⟩)))))
  have hci : ∀ t ≠ i₀, c (Sum.inl i, t) ∈ algClosure (W : Set ℝ) := fun t ht ↦
    subset_algClosure _ (hw (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨t, ht⟩)))))
  -- the last code entry is determined by the others
  have hci₀ : c (Sum.inl i, i₀) ∈ algClosure (W : Set ℝ) := by
    have hsub : Submodule.span ℝ (b '' T (Sum.inl i)) ≤ Submodule.span ℝ (B.col '' T (Sum.inl i)) := by
      rw [Submodule.span_le]
      rintro _ ⟨t, ht, rfl⟩
      have : b t = (B (ρ t) t)⁻¹ • B.col t := by
        funext r; simp [hb, div_eq_inv_mul]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, ht, rfl⟩)
    obtain ⟨φ, hφ, hφa, hφ0⟩ := exists_functional (algClosure (W : Set ℝ)) (b '' T (Sum.inl i))
      (by rintro _ ⟨t, -, rfl⟩ r; exact adjoin_le_algClosure _ (hbW t r)) (A.col i₀)
      (fun r ↦ hA r i₀) (fun h ↦ hne (hsub h))
    have h1 : ∑ t ∈ startingAt k i, c (Sum.inl i, t) • A.col t ∈
        Submodule.span ℝ (b '' T (Sum.inl i)) := by
      have h2 := hz (Sum.inl i)
      change _ = ∑ t ∈ startingAt k i, _ at h2
      rw [← h2]
      have h3 : B *ᵥ z (Sum.inl i) = ∑ t ∈ T (Sum.inl i), u (Sum.inl i) t • b t := by
        funext r
        simp only [Matrix.mulVec, dotProduct, hbu, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [← Finset.sum_subset (Finset.subset_univ (T (Sum.inl i))) fun t _ ht ↦ by
          simp [hu, hT _ t ht]]
        exact Finset.sum_congr rfl fun t _ ↦ mul_comm _ _
      rw [h3]
      exact sum_mem fun t ht ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, ht, rfl⟩)
    have h2 := hφ0 _ h1
    simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul] at h2
    rw [← Finset.add_sum_erase _ _ hi₀] at h2
    have hmem : ∀ t, φ ⬝ᵥ A.col t ∈ algClosure (W : Set ℝ) := fun t ↦
      sum_mem fun r _ ↦ mul_mem (hφ r) (hA r t)
    have h3 : c (Sum.inl i, i₀) = -(∑ t ∈ (startingAt k i).erase i₀,
        c (Sum.inl i, t) * (φ ⬝ᵥ A.col t)) / (φ ⬝ᵥ A.col i₀) := by
      rw [eq_div_iff hφa]; linarith
    rw [h3]
    exact div_mem (neg_mem (sum_mem fun t ht ↦
      mul_mem (hci t (Finset.ne_of_mem_erase ht)) (hmem t))) (hmem i₀)
  -- count
  have h1 := card_le_of_mem_algClosure hθ W (by
    rintro (⟨r, t⟩ | ⟨h, t⟩)
    · exact hA r t
    · by_cases hh : h = Sum.inl i
      · subst hh
        by_cases ht : t = i₀
        · subst ht; exact hci₀
        · exact hci t ht
      · exact hc h hh t)
  have h2 : W.card ≤ Fintype.card V := Finset.card_image_le
  have c1 : Fintype.card {q : Fin n × Fin m // q.1 ≠ ρ q.2} + m = n * m := by
    have e : Fintype.card {q : Fin n × Fin m // q.1 = ρ q.2} = m := by
      refine Eq.trans ?_ (Fintype.card_fin m)
      exact Fintype.card_congr ⟨fun q ↦ q.1.2, fun t ↦ ⟨(ρ t, t), rfl⟩,
        fun q ↦ Subtype.ext (Prod.ext q.2.symm rfl), fun t ↦ by simp⟩
    have := Fintype.card_subtype_compl fun q : Fin n × Fin m ↦ q.1 = ρ q.2
    have h := Fintype.card_subtype_le fun q : Fin n × Fin m ↦ q.1 = ρ q.2
    rw [e] at this h
    simp only [Fintype.card_prod, Fintype.card_fin] at this h
    change Fintype.card {q : Fin n × Fin m // ¬ q.1 = ρ q.2} + m = _
    omega
  have hcount : ∀ S : Fin m ⊕ Fin m → Finset (Fin m),
      Fintype.card {q : H × Fin m // q.2 ∈ S q.1.1} = ∑ h : H, (S h.1).card := fun S ↦ by
    rw [Fintype.card_subtype, ← Finset.card_sigma]
    exact Finset.card_nbij' (fun q ↦ ⟨q.1, q.2⟩) (fun q ↦ (q.1, q.2)) (by intro; simp)
      (by intro; simp) (by intro; simp) (by intro; simp)
  have c2 : Fintype.card {q : H × Fin m // q.2 ∈ T q.1.1} ≤
      Fintype.card {q : H × Fin m // q.2 ∈ interval k q.1.1} := by
    rw [hcount, hcount]
    exact Finset.sum_le_sum fun h _ ↦ (hTk h.1).trans (card_interval (by omega) h.1).ge
  have c3 : Fintype.card {q : H × Fin m // q.2 ∈ interval k q.1.1} +
      Fintype.card {q : H × Fin m // q.2 ∉ interval k q.1.1} = Fintype.card H * m := by
    have := Fintype.card_subtype_compl fun q : H × Fin m ↦ q.2 ∈ interval k q.1.1
    have h := Fintype.card_subtype_le fun q : H × Fin m ↦ q.2 ∈ interval k q.1.1
    simp only [Fintype.card_prod, Fintype.card_fin] at this h
    omega
  have c4 : Fintype.card H + 1 = m + m := by
    have := Fintype.card_subtype_compl fun h : Fin m ⊕ Fin m ↦ h = Sum.inl i
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_subtype_eq] at this
    change Fintype.card {h : Fin m ⊕ Fin m // ¬ h = Sum.inl i} + 1 = _
    omega
  have c5 : Fintype.card {t : Fin m // t ≠ i₀} + 1 = m := by
    have := Fintype.card_subtype_compl fun t : Fin m ↦ t = i₀
    simp only [Fintype.card_fin, Fintype.card_subtype_eq] at this
    change Fintype.card {t : Fin m // ¬ t = i₀} + 1 = _
    omega
  have c6 : (m + m) * m = Fintype.card H * m + m := by rw [← c4]; ring
  simp only [V, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h1 h2
  omega

end SparseDictionary
