module

public import Sparse.Main

/-!
# The list for the main upper bound

We put a copy of the supports of one block into each of the blocks.
-/

@[expose] public section

namespace SparseDictionary

open scoped Matrix

variable {n m k : ℕ}

/-- The supports of one block, moved into a block of `Fin m`, keep their properties. -/
theorem worksForEverySpark_blocks (hk : 3 ≤ k) (hkm : 256 * k ≤ m) {g b : ℕ} (hb : b = 3 * k / 2)
    (S₀ : Fin (64 * k) → Finset (Fin b)) (hS₀ : ∀ j, (S₀ j).card = k)
    (hhalf : ∀ i, 32 * k ≤ (Finset.univ.filter fun j ↦ i ∈ S₀ j).card)
    (hrank : ∀ r, 1 ≤ r → ∀ D : Submodule ℝ (Fin b → ℝ), Module.finrank ℝ D ≤ r →
      ∀ v : Fin (64 * k) → Fin b → ℝ, (∀ j, v j ∈ D) →
        (Finset.univ.filter fun j ↦ 4096 * r ≤ (supp (v j)).card ∧
          64 * (supp (v j) \ S₀ j).card ≤ (supp (v j)).card).card < 8 * k)
    (U : Fin g → Finset (Fin m)) (hU : ∀ l, (U l).card = b) {lam : ℝ}
    (hlam : 4096 * ((m : ℝ) / k + k) ≤ lam)
    (hpair : ∀ i i', i ≠ i' →
      16 * ((Finset.univ.filter fun l ↦ i ∈ U l ∧ i' ∈ U l).card : ℝ) ≤ lam)
    (hmeet : ∀ R : Finset (Fin m), R.Nonempty → 32 * (R.card * b) ≤ m →
      lam * R.card ≤ 2 * ((Finset.univ.filter fun l ↦ ¬ Disjoint R (U l)).card : ℝ)) :
    ∃ x : Fin (g * (64 * k)) → Code m k, WorksForEverySpark n x := by
  classical
  set e := finProdFinEquiv (m := g) (n := 64 * k)
  set β : (l : Fin g) → Fin b ↪ Fin m := fun l ↦ ((U l).orderEmbOfFin (hU l)).toEmbedding with hβ
  have hβU : ∀ l i, i ∈ U l ↔ ∃ x, β l x = i := fun l i ↦ by
    have := (U l).range_orderEmbOfFin (hU l)
    rw [← Finset.mem_coe, ← this]; rfl
  set bl : Fin (g * (64 * k)) → Fin g := fun j ↦ (e.symm j).1 with hbl
  set S : Fin (g * (64 * k)) → Finset (Fin m) := fun j ↦ (S₀ (e.symm j).2).map (β (bl j)) with hS
  have hSe : ∀ l h, S (e (l, h)) = (S₀ h).map (β l) := fun l h ↦ by simp [hS, hbl]
  have hble : ∀ l h, bl (e (l, h)) = l := fun l h ↦ by simp [hbl]
  have hSc : ∀ j, (S j).card = k := fun j ↦ by rw [hS, Finset.card_map, hS₀]
  have hSU : ∀ j, S j ⊆ U (bl j) := fun j i hi ↦ by
    obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 hi
    exact (hβU _ _).2 ⟨x, rfl⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hlam0 : 0 < lam := lt_of_lt_of_le (by positivity) hlam
  -- the codes of block `l`
  have hblock : ∀ (l : Fin g) (p : Fin (g * (64 * k)) → Prop) [DecidablePred p],
      ((Finset.univ.filter fun j ↦ bl j = l).filter p).card =
        (Finset.univ.filter fun h ↦ p (e (l, h))).card := fun l p _ ↦ by
    symm
    refine Finset.card_bij (fun h _ ↦ e (l, h)) (fun h hh ↦ ?_) (fun h _ h' _ hhh ↦ ?_)
      fun j hj ↦ ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
      exact ⟨hble l h, hh⟩
    · exact (Prod.ext_iff.1 (e.injective hhh)).2
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hj
      have h3 : bl j = l := (Finset.mem_filter.1 h1).2
      have h4 : e (l, (e.symm j).2) = j := by
        rw [← h3]; exact e.apply_symm_apply j
      exact ⟨(e.symm j).2, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [h4]; exact h2⟩, h4⟩
  have hhalf' : ∀ l, ∀ i ∈ U l,
      32 * k ≤ (Finset.univ.filter fun j ↦ bl j = l ∧ i ∈ S j).card := fun l i hi ↦ by
    obtain ⟨x, rfl⟩ := (hβU l i).1 hi
    rw [← Finset.filter_filter, hblock l]
    refine (hhalf x).trans (Finset.card_le_card fun h hh ↦ ?_)
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [hSe]
    exact Finset.mem_map_of_mem _ (Finset.mem_filter.1 hh).2
  obtain ⟨c, hc⟩ := exists_algebraicIndependent_rat (Fin (g * (64 * k)) × Fin m)
  refine ⟨code S (fun j ↦ (hSc j).le) c, WorksForEverySpark.of_two_mul (fun h ↦
    eq_zero_of_dotProduct_code (by omega) hc (fun i ↦ ?_) h) fun A hA B z hz ↦
    conclusion_of_matches hA (by omega) (exists_matches_of_blocks hk hkm U (fun l ↦ (hU l).trans hb) hSc bl hSU hlam
      (fun i i' hii ↦ ?_) (hb ▸ hmeet) hhalf' (fun l r hr D hD v hvD hvU ↦ ?_) hc hA z hz) _ z hz⟩
  · have h1 := hmeet {i} (Finset.singleton_nonempty i) (by rw [Finset.card_singleton]; omega)
    rw [Finset.card_singleton, Nat.cast_one, mul_one] at h1
    have h2 : 0 < (Finset.univ.filter fun l ↦ ¬ Disjoint {i} (U l)).card := by
      by_contra h
      rw [Nat.pos_iff_ne_zero, not_not] at h
      rw [h] at h1
      norm_num at h1
      linarith
    obtain ⟨l, hl⟩ := Finset.card_pos.1 h2
    have hil : i ∈ U l := by simpa using hl
    refine le_trans (by omega : k ≤ 32 * k) ((hhalf' l i hil).trans (Finset.card_le_card ?_))
    exact fun j hj ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hj).2.2⟩
  · have h1 : (Finset.univ.filter fun j ↦ i ∈ S j ∧ i' ∈ S j).card ≤
        (Finset.univ.filter fun l ↦ i ∈ U l ∧ i' ∈ U l).card * (64 * k) := by
      refine (Finset.card_le_card_of_injOn e.symm (t := (Finset.univ.filter fun l ↦
        i ∈ U l ∧ i' ∈ U l) ×ˢ Finset.univ) (fun j hj ↦ ?_) e.symm.injective.injOn).trans
          (by rw [Finset.card_product]; simp)
      obtain ⟨h2, h3⟩ := (Finset.mem_filter.1 hj).2
      exact Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hSU j h2, hSU j h3⟩,
        Finset.mem_univ _⟩
    have h2 : ((Finset.univ.filter fun j ↦ i ∈ S j ∧ i' ∈ S j).card : ℝ) ≤
        (Finset.univ.filter fun l ↦ i ∈ U l ∧ i' ∈ U l).card * (64 * k) := by exact_mod_cast h1
    have h3 := hpair i i' hii
    calc _ ≤ _ := h2
      _ = 16 * ((Finset.univ.filter fun l ↦ i ∈ U l ∧ i' ∈ U l).card : ℝ) * (4 * k) := by ring
      _ ≤ lam * (4 * k) := by gcongr
      _ = _ := by ring
  · rw [hblock l]
    have hsupp : ∀ w : Fin m → ℝ, supp w ⊆ U l → supp w = (supp (w ∘ β l)).map (β l) := by
      intro w hw
      ext i
      simp only [Finset.mem_map, mem_supp, Function.comp_apply]
      constructor
      · intro hi
        obtain ⟨x, rfl⟩ := (hβU l i).1 (hw (mem_supp.2 hi))
        exact ⟨x, hi, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact hx
    have h1 := hrank r hr (D.map (LinearMap.funLeft ℝ ℝ (β l)))
      ((Submodule.finrank_map_le _ _).trans hD) (fun h ↦ v (e (l, h)) ∘ β l)
      fun h ↦ Submodule.mem_map_of_mem (hvD _)
    refine lt_of_le_of_lt (Finset.card_le_card fun h hh ↦ ?_) h1
    have h2 := (Finset.mem_filter.1 hh).2
    rw [hSe, hsupp _ (hvU _), Finset.card_map, ← Finset.map_sdiff, Finset.card_map] at h2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩

/-- For `k ≥ 3`, some list of at most `2¹⁹ (m² / k + k m)` codes works for every dictionary with
the spark condition. For `k ≤ √m` this has the same order `m² / k` as the lower bound. -/
theorem main_upper_bound (n m k : ℕ)
    (hk : 3 ≤ k) (hm : 2 * k ≤ m) (hn : 2 * k ≤ n) :
    ∃ N : ℕ,
      (N : ℝ) ≤ (2 : ℝ) ^ 19 * ((m : ℝ) ^ 2 / k + (k : ℝ) * m) ∧
      ∃ x : Fin N → Code m k, WorksForEverySpark n x := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  by_cases hkm : 256 * k ≤ m
  · have hblock := exists_block hk
    obtain ⟨b, hb⟩ : ∃ b, b = 3 * k / 2 := ⟨_, rfl⟩
    rw [← hb] at hblock
    obtain ⟨S₀, hS₀, hhalf, hrank⟩ := hblock
    have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    have hbk : (4 * k : ℝ) ≤ 3 * b := by exact_mod_cast (by omega : 4 * k ≤ 3 * b)
    set L : ℝ := (m : ℝ) / k + k with hL
    have hL0 : 0 < L := by positivity
    have hL4 : 4 * (m : ℝ) ≤ L ^ 2 := by
      have h1 : (m : ℝ) / k * k = m := div_mul_cancel₀ _ hk0.ne'
      nlinarith [sq_nonneg ((m : ℝ) / k - k)]
    set g := ⌈4096 * L * m / b⌉₊ with hg
    have hg1 : 4096 * L ≤ g * b / m := by
      have := Nat.le_ceil (4096 * L * m / b)
      rw [← hg, div_le_iff₀ hb0] at this
      rwa [le_div_iff₀ hm0]
    obtain ⟨U, hU, hpair, hmeet⟩ := exists_blocks (m := m) (b := b) (by omega) (by omega) hL4 hL0
      g hg1
    refine ⟨g * (64 * k), ?_, worksForEverySpark_blocks hk hkm hb S₀ hS₀ hhalf hrank U hU hg1 hpair
      hmeet⟩
    have hg2 : (g : ℝ) < 4096 * L * m / b + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : 4096 * L * m / b * (64 * k) ≤ 196608 * (L * m) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hb0]
      have : 0 ≤ L * m := by positivity
      nlinarith
    have h2 : L * m = (m : ℝ) ^ 2 / k + k * m := by rw [hL]; field_simp
    have h3 : (k : ℝ) ≤ L * m := by
      rw [h2]
      have : 0 ≤ (m : ℝ) ^ 2 / k := by positivity
      nlinarith
    rw [← h2]
    push_cast
    calc (g : ℝ) * (64 * k) ≤ (4096 * L * m / b + 1) * (64 * k) := by gcongr
      _ = 4096 * L * m / b * (64 * k) + 64 * k := by ring
      _ ≤ 196608 * (L * m) + 64 * (L * m) := by gcongr
      _ ≤ _ := by
        have : 0 ≤ L * m := by positivity
        nlinarith
  · obtain ⟨N, hN, hx⟩ := quadratic_upper_bound n m k (by omega) hm hn
    refine ⟨N, hN.trans ?_, hx⟩
    have h1 : (m : ℝ) ≤ 256 * k := by exact_mod_cast (not_le.1 hkm).le
    have h2 : 0 ≤ (m : ℝ) ^ 2 / k := by positivity
    have h3 : (m : ℝ) * m ≤ 256 * k * m := by gcongr
    have h4 : (0 : ℝ) ≤ k * m := by positivity
    nlinarith

end SparseDictionary
