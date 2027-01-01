module

public import Sparse.Average
public import Sparse.Patterns

/-!
# Supports inside a block

We choose `64 k` sets of size `k` in a block with `3 k / 2` elements. They are spread so evenly that
no matrix of low rank has many columns that are almost supported on them.
-/

@[expose] public section

namespace SparseDictionary

open Finset

/-- The support of a vector. -/
noncomputable def supp {m : ℕ} (v : Fin m → ℝ) : Finset (Fin m) := univ.filter fun i ↦ v i ≠ 0

@[simp] theorem mem_supp {m : ℕ} {v : Fin m → ℝ} {i : Fin m} : i ∈ supp v ↔ v i ≠ 0 := by
  simp [supp]

/-- On average half the weight of the sets that contain `i` is lost. -/
theorem sum_ite_mem_le {b k : ℕ} (hk : 1 ≤ k) (hkb : k ≤ b) (hb : 2 * b ≤ 3 * k) (i : Fin b) :
    ∑ S ∈ powersetCard k (univ : Finset (Fin b)), (if i ∈ S then (1 / 2 : ℝ) else 1) ≤
      2 / 3 * b.choose k := by
  have h1 : ((powersetCard k (univ : Finset (Fin b))).filter (i ∈ ·)).card =
      (b - 1).choose (k - 1) := by
    have := card_filter_powersetCard_subset {i} (univ : Finset (Fin b)) k (subset_univ _)
      (by simpa using hk)
    simpa using this
  have h2 := Nat.add_one_mul_choose_eq (b - 1) (k - 1)
  rw [show b - 1 + 1 = b by omega, show k - 1 + 1 = k by omega] at h2
  have h3 : (b : ℝ) * (b - 1).choose (k - 1) = b.choose k * k := by exact_mod_cast h2
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hb' : (2 * b : ℝ) ≤ 3 * k := by exact_mod_cast hb
  have h4 : 2 / 3 * (b.choose k : ℝ) ≤ (b - 1).choose (k - 1) := by
    refine le_of_mul_le_mul_left ?_ hb0
    rw [h3]
    have : (0 : ℝ) ≤ b.choose k := Nat.cast_nonneg _
    nlinarith
  have h5 : ∀ S : Finset (Fin b), (if i ∈ S then (1 / 2 : ℝ) else 1) =
      1 - 1 / 2 * if i ∈ S then 1 else 0 := fun S ↦ by split_ifs <;> norm_num
  simp_rw [h5]
  rw [sum_sub_distrib, ← mul_sum, sum_boole, h1, sum_const, card_powersetCard, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  linarith

/-- The two failure probabilities add up to less than one. -/
theorem failure_lt_one {k b : ℕ} (hk : 3 ≤ k) (hb : 2 * b ≤ 3 * k) :
    (b : ℝ) * (2 ^ (32 * k) * (2 / 3) ^ (64 * k)) +
      b * (b * (64 * k) + 1) * (7 / 8) ^ (512 * (64 * k)) < 1 := by
  have h2k : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  have hb' : (b : ℝ) ≤ 2 * k := by exact_mod_cast (by omega : b ≤ 2 * k)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have e1 : (2 : ℝ) ^ (32 * k) * (2 / 3) ^ (64 * k) ≤ (1 / 16) ^ k := by
    rw [pow_mul, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  have e2 : (7 / 8 : ℝ) ^ (512 * (64 * k)) ≤ (1 / 4096) ^ k := by
    calc (7 / 8 : ℝ) ^ (512 * (64 * k)) ≤ (7 / 8) ^ (64 * k) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = ((7 / 8) ^ 64) ^ k := pow_mul _ _ _
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by norm_num) _
  have e3 : (b : ℝ) * (b * (64 * k) + 1) ≤ 258 * k ^ 3 := by
    calc (b : ℝ) * (b * (64 * k) + 1) ≤ (2 * k) * (2 * k * (64 * k) + 1) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ k) (by nlinarith : (0:ℝ) ≤ k ^ 2 - 1)]
  have e4 : (k : ℝ) ^ 3 ≤ 8 ^ k := by
    calc (k : ℝ) ^ 3 ≤ (2 ^ k) ^ 3 := by gcongr
      _ = 8 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have p1 : (1 / 8 : ℝ) ^ k ≤ (1 / 8) ^ 3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  have p2 : (1 / 512 : ℝ) ^ k ≤ (1 / 512) ^ 3 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  calc _ ≤ (2 * 2 ^ k) * (1 / 16 : ℝ) ^ k + (258 * 8 ^ k) * (1 / 4096) ^ k := by
        have e5 : (b : ℝ) * (b * (64 * k) + 1) ≤ 258 * 8 ^ k := e3.trans (by gcongr)
        have e6 : (b : ℝ) ≤ 2 * 2 ^ k := hb'.trans (by linarith)
        gcongr
    _ = 2 * (1 / 8) ^ k + 258 * (1 / 512) ^ k := by
        rw [mul_assoc, mul_assoc, ← mul_pow, ← mul_pow]; norm_num
    _ ≤ 2 * (1 / 8) ^ 3 + 258 * (1 / 512) ^ 3 := by gcongr
    _ < 1 := by norm_num

/-- Every element lies in at least half of the sets, and no space of small dimension contains
many large vectors that are almost supported on the sets. -/
theorem exists_block {k : ℕ} (hk : 3 ≤ k) :
    ∃ S : Fin (64 * k) → Finset (Fin (3 * k / 2)), (∀ j, (S j).card = k) ∧
      (∀ i, 32 * k ≤ (univ.filter fun j ↦ i ∈ S j).card) ∧
      ∀ r, 1 ≤ r → ∀ D : Submodule ℝ (Fin (3 * k / 2) → ℝ), Module.finrank ℝ D ≤ r →
        ∀ v : Fin (64 * k) → Fin (3 * k / 2) → ℝ, (∀ j, v j ∈ D) →
          (univ.filter fun j ↦ 4096 * r ≤ (supp (v j)).card ∧
            64 * (supp (v j) \ S j).card ≤ (supp (v j)).card).card < 8 * k := by
  classical
  set b := 3 * k / 2 with hb
  set s := 64 * k with hs
  set F := powersetCard k (univ : Finset (Fin b)) with hF
  set W : ℝ := ((b.choose k : ℕ) : ℝ) with hW
  have hkb : k ≤ b := by omega
  have hW0 : 0 < W := Nat.cast_pos.2 (Nat.choose_pos hkb)
  set Ω := Fintype.piFinset fun _ : Fin s ↦ F with hΩ
  have hΩc : (Ω.card : ℝ) = W ^ s := by
    rw [hΩ, Fintype.card_piFinset_const, hF, card_powersetCard, card_univ, Fintype.card_fin]
    push_cast; rfl
  -- the patterns
  set 𝓔 : ℕ → ℕ → Finset (Finset (Fin b × Fin s)) := fun r t ↦ univ.filter fun E ↦ E.card = t ∧
    ∃ (P : Fin r → Fin b → ℝ) (Q : Fin r → Fin s → ℝ),
      ∀ i j, (i, j) ∈ E ↔ ∑ l, P l i * Q l j ≠ 0 with h𝓔
  set col : Finset (Fin b × Fin s) → Fin s → Finset (Fin b) :=
    fun E j ↦ univ.filter fun i ↦ (i, j) ∈ E with hcol
  have hcolc : ∀ E, ∑ j, (col E j).card = E.card := fun E ↦ by
    rw [← card_sigma]
    exact card_bij (fun p _ ↦ (p.2, p.1)) (by simp [hcol]) (by
      rintro ⟨j, i⟩ _ ⟨j', i'⟩ _ h
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      rfl) (by
      rintro ⟨i, j⟩ h; exact ⟨⟨j, i⟩, by simpa [hcol] using h, rfl⟩)
  set Φ1 : (Fin s → Finset (Fin b)) → ℝ := fun S ↦
    ∑ i, 2 ^ (32 * k) * ∏ j, if i ∈ S j then (1 / 2 : ℝ) else 1 with hΦ1
  set Φ2 : (Fin s → Finset (Fin b)) → ℝ := fun S ↦
    ∑ r ∈ Icc 1 b, ∑ t ∈ (range (b * s + 1)).filter (512 * r * s ≤ ·), ∑ E ∈ 𝓔 r t,
      (24 / 23 : ℝ) ^ t * ∏ j, ((23 / 24 : ℝ) ^ 64) ^ (col E j \ S j).card with hΦ2
  have avg1 : ∑ S ∈ Ω, Φ1 S ≤ (b : ℝ) * (2 ^ (32 * k) * (2 / 3) ^ s) * W ^ s := by
    rw [hΦ1, sum_comm]
    calc _ ≤ ∑ _i : Fin b, 2 ^ (32 * k) * (2 / 3 * W) ^ s := by
          refine sum_le_sum fun i _ ↦ ?_
          rw [← mul_sum, sum_prod_piFinset F fun _ S ↦ if i ∈ S then (1 / 2 : ℝ) else 1]
          rw [prod_const, card_univ, Fintype.card_fin]
          have := sum_ite_mem_le (by omega) hkb (by omega) i
          gcongr
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]; ring
  have term : ∀ r t, 1 ≤ r → 512 * r * s ≤ t → ∑ S ∈ Ω, ∑ E ∈ 𝓔 r t,
      (24 / 23 : ℝ) ^ t * ∏ j, ((23 / 24 : ℝ) ^ 64) ^ (col E j \ S j).card ≤
        (7 / 8) ^ (512 * s) * W ^ s := by
    intro r t hr ht
    rw [sum_comm]
    have h1 : ∀ E ∈ 𝓔 r t, ∑ S ∈ Ω, (24 / 23 : ℝ) ^ t *
        ∏ j, ((23 / 24 : ℝ) ^ 64) ^ (col E j \ S j).card ≤ (4 / 5) ^ t * W ^ s := by
      intro E hE
      have hEt : E.card = t := (mem_filter.1 hE).2.1
      rw [← mul_sum, sum_prod_piFinset F fun j S ↦ ((23 / 24 : ℝ) ^ 64) ^ (col E j \ S).card]
      calc _ ≤ (24 / 23 : ℝ) ^ t * ∏ j, (((1 - (23 / 24 : ℝ) ^ 64) * (3 / 4) +
            (23 / 24) ^ 64) ^ (col E j).card * W) := by
            gcongr with j
            refine sum_pow_card_sdiff_le hkb ?_ (by omega) (by positivity) (by norm_num) _
            have : (4 * k : ℝ) ≤ 3 * b := by exact_mod_cast (by omega : 4 * k ≤ 3 * b)
            linarith
        _ = ((24 / 23 : ℝ) * ((1 - (23 / 24 : ℝ) ^ 64) * (3 / 4) + (23 / 24) ^ 64)) ^ t *
            W ^ s := by
            rw [prod_mul_distrib, prod_pow_eq_pow_sum, hcolc, hEt, prod_const, card_univ,
              Fintype.card_fin, mul_pow]; ring
        _ ≤ _ := by
            gcongr
            norm_num
    refine (sum_le_sum h1).trans ?_
    rw [sum_const, nsmul_eq_mul, ← mul_assoc]
    gcongr
    have h2 := card_patterns_le (𝓔 r t) fun E hE ↦ (mem_filter.1 hE).2
    have h3 : 256 * (r * (b + s)) ≤ t := by
      refine le_trans ?_ ht
      calc 256 * (r * (b + s)) ≤ 256 * (r * (2 * s)) := by gcongr; omega
        _ = _ := by ring
    have h4 : (((𝓔 r t).card : ℝ)) * 32 ^ (2 * t) ≤ 33 ^ (2 * t) * (1120 / 1089) ^ t := by
      calc (((𝓔 r t).card : ℝ)) * 32 ^ (2 * t) ≤ 33 ^ (2 * t + r * (b + s)) := by exact_mod_cast h2
        _ ≤ 33 ^ (2 * t) * ((1120 / 1089) ^ 256) ^ (r * (b + s)) := by
            rw [pow_add]; gcongr; norm_num
        _ = 33 ^ (2 * t) * (1120 / 1089) ^ (256 * (r * (b + s))) := by rw [← pow_mul]
        _ ≤ _ := by gcongr; norm_num
    have h5 : (7 / 8 : ℝ) ^ t ≤ (7 / 8) ^ (512 * s) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by
        refine le_trans ?_ ht
        exact Nat.mul_le_mul_right _ (by omega))
    refine le_trans ?_ h5
    refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < 32 ^ (2 * t) by positivity)
    calc _ = (((𝓔 r t).card : ℝ) * 32 ^ (2 * t)) * (4 / 5) ^ t := by ring
      _ ≤ 33 ^ (2 * t) * (1120 / 1089) ^ t * (4 / 5) ^ t := by gcongr
      _ = _ := by
        rw [pow_mul, pow_mul, ← mul_pow, ← mul_pow, ← mul_pow]
        norm_num
  have avg2 : ∑ S ∈ Ω, Φ2 S ≤ b * (b * s + 1) * (7 / 8) ^ (512 * s) * W ^ s := by
    rw [hΦ2, sum_comm]
    have : ∀ r ∈ Icc 1 b, ∑ S ∈ Ω, ∑ t ∈ (range (b * s + 1)).filter (512 * r * s ≤ ·),
        ∑ E ∈ 𝓔 r t, (24 / 23 : ℝ) ^ t * ∏ j, ((23 / 24 : ℝ) ^ 64) ^ (col E j \ S j).card ≤
          (b * s + 1) * ((7 / 8) ^ (512 * s) * W ^ s) := by
      intro r hr
      rw [sum_comm]
      refine (sum_le_card_nsmul _ _ _ fun t ht ↦ term r t (mem_Icc.1 hr).1
        (mem_filter.1 ht).2).trans ?_
      rw [nsmul_eq_mul]
      gcongr
      exact_mod_cast (card_filter_le _ _).trans (by simp)
    refine (sum_le_card_nsmul _ _ _ this).trans (le_of_eq ?_)
    rw [nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]; ring
  obtain ⟨S, hSΩ, hS⟩ : ∃ S ∈ Ω, Φ1 S + Φ2 S < 1 := by
    refine exists_lt_of_sum_lt ?_ |>.imp fun S h ↦ h
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, hΩc]
    refine lt_of_le_of_lt (add_le_add avg1 avg2) ?_
    rw [← add_mul]
    have := failure_lt_one hk (b := b) (by omega)
    push_cast [hs]
    exact mul_lt_of_lt_one_left (pow_pos hW0 _) this
  have hΦ1' : 0 ≤ Φ1 S := sum_nonneg fun i _ ↦ mul_nonneg (by positivity)
    (prod_nonneg fun j _ ↦ by split_ifs <;> norm_num)
  have hΦ2' : 0 ≤ Φ2 S := sum_nonneg fun r _ ↦ sum_nonneg fun t _ ↦ sum_nonneg fun E _ ↦ by
    positivity
  refine ⟨S, fun j ↦ (mem_powersetCard.1 (Fintype.mem_piFinset.1 hSΩ j)).2, fun i ↦ ?_,
    fun r hr D hD v hv ↦ ?_⟩
  · by_contra hcon
    push Not at hcon
    have h1 : 2 ^ (32 * k) * ∏ j, (if i ∈ S j then (1 / 2 : ℝ) else 1) ≤ Φ1 S :=
      single_le_sum (f := fun i ↦ 2 ^ (32 * k) * ∏ j, if i ∈ S j then (1 / 2 : ℝ) else 1)
        (fun i _ ↦ mul_nonneg (by positivity)
          (prod_nonneg fun j _ ↦ by split_ifs <;> norm_num)) (mem_univ i)
    rw [prod_ite, prod_const_one, mul_one, prod_const] at h1
    have h2 : (1 / 2 : ℝ) ^ (32 * k) ≤ (1 / 2) ^ (univ.filter fun j ↦ i ∈ S j).card :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hcon.le
    have h3 : (2 : ℝ) ^ (32 * k) * (1 / 2) ^ (32 * k) = 1 := by rw [← mul_pow]; norm_num
    have : (2 : ℝ) ^ (32 * k) * (1 / 2) ^ (32 * k) ≤
        2 ^ (32 * k) * (1 / 2) ^ (univ.filter fun j ↦ i ∈ S j).card := by gcongr
    linarith
  · by_contra hcon
    push Not at hcon
    set J := univ.filter fun j ↦ 4096 * r ≤ (supp (v j)).card ∧
      64 * (supp (v j) \ S j).card ≤ (supp (v j)).card with hJ
    -- the matrix of these columns
    obtain ⟨P, hP⟩ : ∃ P : Fin r → Fin b → ℝ, D ≤ Submodule.span ℝ (Set.range P) := by
      obtain ⟨f, -, hf, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (D : Set (Fin b → ℝ))
      have hnr : Module.finrank ℝ (Submodule.span ℝ (D : Set (Fin b → ℝ))) ≤ r := by
        rw [Submodule.span_eq]; exact hD
      refine ⟨fun l ↦ if h : (l : ℕ) <
        Module.finrank ℝ (Submodule.span ℝ (D : Set (Fin b → ℝ))) then f ⟨l, h⟩ else 0, ?_⟩
      calc D = Submodule.span ℝ (Set.range f) := by rw [hf, Submodule.span_eq]
        _ ≤ _ := Submodule.span_mono ?_
      rintro _ ⟨l, rfl⟩
      exact ⟨⟨l, l.2.trans_le hnr⟩, dite_eq_left l.2⟩
    have hQ : ∀ j, ∃ q : Fin r → ℝ, ∑ l, q l • P l = v j := fun j ↦
      (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hP (hv j))
    choose Q hQ using hQ
    set E : Finset (Fin b × Fin s) := univ.filter fun p ↦ p.2 ∈ J ∧ v p.2 p.1 ≠ 0 with hE
    have hcolE : ∀ j, col E j = if j ∈ J then supp (v j) else ∅ := fun j ↦ by
      ext i
      by_cases h : j ∈ J <;> simp [hcol, hE, h]
    have hEc : E.card = ∑ j ∈ J, (supp (v j)).card := by
      rw [← hcolc]
      simp_rw [hcolE, apply_ite card, card_empty, sum_ite_mem, univ_inter]
    have hEt : 512 * r * s ≤ E.card := by
      have h1 : ∑ _j ∈ J, 4096 * r ≤ ∑ j ∈ J, (supp (v j)).card :=
        sum_le_sum fun j hj ↦ (mem_filter.1 hj).2.1
      rw [sum_const, smul_eq_mul] at h1
      rw [hEc]
      refine le_trans ?_ h1
      calc 512 * r * s = 8 * k * (4096 * r) := by rw [hs]; ring
        _ ≤ _ := Nat.mul_le_mul_right _ hcon
    have hrb : r ≤ b := by
      obtain ⟨j, hj⟩ := card_pos.1 (by omega : 0 < J.card)
      have h1 := (mem_filter.1 hj).2.1
      have h2 := card_le_univ (supp (v j))
      rw [Fintype.card_fin] at h2
      omega
    have hE𝓔 : E ∈ 𝓔 r E.card := by
      refine mem_filter.2 ⟨mem_univ _, rfl, P, fun l j ↦ if j ∈ J then Q j l else 0, fun i j ↦ ?_⟩
      by_cases h : j ∈ J
      · have h1 : ∑ l, Q j l * P l i = v j i := by rw [← hQ j]; simp
        simp only [hE, mem_filter, mem_univ, true_and, h, ite_true]
        rw [← h1]
        simp_rw [mul_comm]
      · simp [hE, h]
    have h1 : (24 / 23 : ℝ) ^ E.card * ∏ j, ((23 / 24 : ℝ) ^ 64) ^ (col E j \ S j).card ≤
        Φ2 S := by
      refine le_trans ?_ (single_le_sum (f := fun r ↦
        ∑ t ∈ (range (b * s + 1)).filter (512 * r * s ≤ ·), ∑ E ∈ 𝓔 r t,
          (24 / 23 : ℝ) ^ t * ∏ j, ((23 / 24 : ℝ) ^ 64) ^ (col E j \ S j).card)
        (fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity) (mem_Icc.2 ⟨hr, hrb⟩))
      refine le_trans ?_ (single_le_sum (f := fun t ↦ ∑ E ∈ 𝓔 r t,
          (24 / 23 : ℝ) ^ t * ∏ j, ((23 / 24 : ℝ) ^ 64) ^ (col E j \ S j).card)
        (fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity)
        (mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le ?_), hEt⟩))
      · exact single_le_sum (f := fun E' ↦ (24 / 23 : ℝ) ^ E.card *
          ∏ j, ((23 / 24 : ℝ) ^ 64) ^ (col E' j \ S j).card) (fun _ _ ↦ by positivity) hE𝓔
      · simpa using card_le_univ E
    have h2 : 64 * ∑ j, (col E j \ S j).card ≤ E.card := by
      rw [hEc, mul_sum]
      calc _ ≤ ∑ j, if j ∈ J then (supp (v j)).card else 0 := by
            refine sum_le_sum fun j _ ↦ ?_
            rw [hcolE]
            split_ifs with h
            · exact (mem_filter.1 h).2.2
            · simp
        _ = _ := by rw [sum_ite_mem, univ_inter]
    have h3 : (1 : ℝ) ≤ (24 / 23 : ℝ) ^ E.card *
        ∏ j, ((23 / 24 : ℝ) ^ 64) ^ (col E j \ S j).card := by
      rw [prod_pow_eq_pow_sum, ← pow_mul]
      calc (1 : ℝ) = (24 / 23 : ℝ) ^ E.card * (23 / 24) ^ E.card := by rw [← mul_pow]; norm_num
        _ ≤ _ := by
          gcongr ?_ * ?_
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h2
    linarith

end SparseDictionary
