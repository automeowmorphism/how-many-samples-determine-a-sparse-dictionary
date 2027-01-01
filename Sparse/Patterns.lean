module

public import Mathlib

/-!
# Zero patterns of matrices of low rank

Few subsets of the entries are the support of a matrix of rank at most `r`. We count them as
Rónyai, Babai and Ganapathy do.
-/

@[expose] public section

namespace SparseDictionary

open Finset MvPolynomial

/-- Polynomials that are separated by points are linearly independent, so there are few of them. -/
theorem card_le_of_separated {σ κ : Type} [Fintype σ] [DecidableEq σ] (F : Finset κ)
    (f : κ → MvPolynomial σ ℝ) (d : ℕ) (hf : ∀ E ∈ F, (f E).IsHomogeneous d) (p : κ → σ → ℝ)
    (h1 : ∀ E ∈ F, eval (p E) (f E) ≠ 0)
    (h2 : ∀ E ∈ F, ∀ E' ∈ F, E ≠ E' → eval (p E) (f E') = 0) :
    F.card ≤ (Fintype.card σ + d - 1).choose d := by
  classical
  have hli : LinearIndependent ℝ fun E : F ↦ f E := by
    rw [Fintype.linearIndependent_iff]
    intro g hg E
    have := congrArg (eval (p E)) hg
    simp only [map_sum, smul_eval, map_zero] at this
    rw [Finset.sum_eq_single E (fun E' _ h ↦ by
      rw [h2 E E.2 E' E'.2 fun h' ↦ h (Subtype.ext h'.symm), mul_zero]) (by simp)] at this
    exact (mul_eq_zero.1 this).resolve_right (h1 E E.2)
  set M : Finset (MvPolynomial σ ℝ) :=
    ((univ : Finset σ).finsuppAntidiag d).image fun e ↦ monomial e 1 with hM
  have hsub : Submodule.span ℝ (Set.range fun E : F ↦ f E) ≤
      Submodule.span ℝ (M : Set (MvPolynomial σ ℝ)) := by
    rw [Submodule.span_le]
    rintro _ ⟨E, rfl⟩
    change f E ∈ Submodule.span ℝ (M : Set (MvPolynomial σ ℝ))
    rw [(f E).as_sum]
    refine sum_mem fun e he ↦ ?_
    rw [← mul_one ((f E).coeff e), ← smul_eq_mul, ← smul_monomial]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    refine mem_coe.2 (mem_image.2 ⟨e, ?_, rfl⟩)
    have := hf E E.2 (mem_support_iff.1 he)
    rw [mem_finsuppAntidiag]
    refine ⟨?_, subset_univ _⟩
    rw [← this, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  have h3 := finrank_span_eq_card hli
  have h4 := Submodule.finrank_mono hsub
  have h5 : M.card ≤ _ := card_image_le
  rw [card_finsuppAntidiag_nat_eq_choose, card_univ] at h5
  have h6 := finrank_span_finset_le_card (R := ℝ) M
  rw [Set.finrank] at h6
  rw [h3, Fintype.card_coe] at h4
  omega

/-- The number of supports with `t` elements of `b × s` matrices of rank at most `r`. -/
theorem card_patterns_le {b s r t : ℕ} (F : Finset (Finset (Fin b × Fin s)))
    (hF : ∀ E ∈ F, E.card = t ∧ ∃ (P : Fin r → Fin b → ℝ) (Q : Fin r → Fin s → ℝ),
      ∀ i j, (i, j) ∈ E ↔ ∑ l, P l i * Q l j ≠ 0) :
    F.card * 32 ^ (2 * t) ≤ 33 ^ (2 * t + r * (b + s)) := by
  classical
  have hF' : ∀ E, ∃ (P : Fin r → Fin b → ℝ) (Q : Fin r → Fin s → ℝ),
      E ∈ F → ∀ i j, (i, j) ∈ E ↔ ∑ l, P l i * Q l j ≠ 0 := fun E ↦ by
    by_cases h : E ∈ F
    · obtain ⟨-, P, Q, h'⟩ := hF E h
      exact ⟨P, Q, fun _ ↦ h'⟩
    · exact ⟨0, 0, fun h' ↦ (h h').elim⟩
  choose P Q hPQ using hF'
  set f : Finset (Fin b × Fin s) → MvPolynomial ((Fin r × Fin b) ⊕ (Fin r × Fin s)) ℝ :=
    fun E ↦ ∏ p ∈ E, ∑ l, X (Sum.inl (l, p.1)) * X (Sum.inr (l, p.2)) with hf
  set pt : Finset (Fin b × Fin s) → ((Fin r × Fin b) ⊕ (Fin r × Fin s)) → ℝ :=
    fun E ↦ Sum.elim (fun p ↦ P E p.1 p.2) fun p ↦ Q E p.1 p.2 with hpt
  have hev : ∀ E E', eval (pt E) (f E') = ∏ p ∈ E', ∑ l, P E l p.1 * Q E l p.2 := fun E E' ↦ by
    simp [hf, hpt, map_prod]
  have h1 := card_le_of_separated F f (2 * t) (fun E hE ↦ by
      have : (f E).IsHomogeneous (∑ _p ∈ E, 2) := IsHomogeneous.prod _ _ _ fun p _ ↦
        IsHomogeneous.sum _ _ _ fun l _ ↦ (isHomogeneous_X _ _).mul (isHomogeneous_X _ _)
      rwa [sum_const, (hF E hE).1, smul_eq_mul, mul_comm] at this) pt
    (fun E hE ↦ by
      rw [hev, prod_ne_zero_iff]
      exact fun p hp ↦ (hPQ E hE p.1 p.2).1 hp)
    (fun E hE E' hE' hne ↦ by
      rw [hev]
      obtain ⟨p, hp, hp'⟩ : ∃ p ∈ E', p ∉ E := by
        by_contra h
        push Not at h
        exact hne (eq_of_subset_of_card_le h (by rw [(hF E hE).1, (hF E' hE').1])).symm
      exact prod_eq_zero hp (not_not.1 (mt (hPQ E hE p.1 p.2).2 hp')))
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ← mul_add] at h1
  refine (Nat.mul_le_mul_right _ h1).trans ?_
  set n := r * (b + s) + 2 * t - 1
  have h2 : n.choose (2 * t) * 32 ^ (2 * t) ≤ 33 ^ n := by
    by_cases hn : 2 * t ≤ n
    · have := add_pow (32 : ℕ) 1 n
      rw [show (33 : ℕ) = 32 + 1 from rfl, this]
      refine le_trans (le_of_eq ?_) (single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (mem_range.2 (Nat.lt_succ_of_le hn)))
      simp [mul_comm]
    · rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]; exact Nat.zero_le _
  exact h2.trans (Nat.pow_le_pow_right (by norm_num) (by omega))

end SparseDictionary
