module

public import Mathlib

/-!
# Helper sets for the lower bound

We need sets of size `k - 2` such that any three of them have a large union.
-/

@[expose] public section

namespace SparseDictionary

open Finset

/-- Functions that agree with a given one in at least `p` places are rare. -/
theorem card_agree_le (K P p : ℕ) (g : Fin K → Fin P) :
    (univ.filter fun h : Fin K → Fin P ↦ p ≤ (univ.filter fun i ↦ h i = g i).card).card ≤
      K.choose p * P ^ (K - p) := by
  classical
  have h1 : (univ.filter fun h : Fin K → Fin P ↦ p ≤ (univ.filter fun i ↦ h i = g i).card) ⊆
      (powersetCard p univ).biUnion fun A ↦
        Fintype.piFinset fun i ↦ if i ∈ A then {g i} else univ := by
    intro h hh
    obtain ⟨A, hA, hAp⟩ := exists_subset_card_eq (mem_filter.1 hh).2
    refine mem_biUnion.2 ⟨A, mem_powersetCard.2 ⟨subset_univ _, hAp⟩,
      Fintype.mem_piFinset.2 fun i ↦ ?_⟩
    split_ifs with hi
    · simpa using (mem_filter.1 (hA hi)).2
    · simp
  refine (card_le_card h1).trans ((card_biUnion_le_card_mul _ _ (P ^ (K - p)) fun A hA ↦ ?_).trans
    (by simp))
  have hAp := (mem_powersetCard.1 hA).2
  rw [Fintype.card_piFinset]
  simp only [apply_ite card, card_singleton, card_univ, Fintype.card_fin]
  rw [prod_ite]
  simp only [prod_const_one, one_mul, prod_const]
  rw [filter_not, card_sdiff_of_subset (filter_subset _ _)]
  simp [hAp]

/-- There are `q` functions that pairwise agree in fewer than `p` places. -/
theorem exists_functions (K P p q : ℕ) (hp : p ≤ K) (hP : 0 < P) (h : q * K.choose p < P ^ p) :
    ∃ g : Fin q → Fin K → Fin P,
      ∀ i j, i ≠ j → (univ.filter fun l ↦ g i l = g j l).card < p := by
  classical
  induction q with
  | zero => exact ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ q ih =>
    obtain ⟨g, hg⟩ := ih (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ q)) h)
    obtain ⟨f, hf⟩ : ∃ f : Fin K → Fin P, ∀ j, (univ.filter fun l ↦ f l = g j l).card < p := by
      by_contra hcon
      push Not at hcon
      have h1 : (univ : Finset (Fin K → Fin P)) ⊆ univ.biUnion fun j ↦
          univ.filter fun h ↦ p ≤ (univ.filter fun i ↦ h i = g j i).card := fun f _ ↦ by
        simpa using hcon f
      have h2 := (card_le_card h1).trans
        (card_biUnion_le_card_mul _ _ _ fun j _ ↦ card_agree_le K P p (g j))
      simp only [card_univ, Fintype.card_pi, Fintype.card_fin, prod_const] at h2
      have h3 : P ^ K = P ^ p * P ^ (K - p) := by rw [← pow_add]; congr 1; omega
      have h4 : q * (K.choose p * P ^ (K - p)) < P ^ p * P ^ (K - p) := by
        rw [← mul_assoc]
        exact Nat.mul_lt_mul_of_pos_right
          (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ q)) h) (pow_pos hP _)
      omega
    refine ⟨Fin.snoc g f, fun i j ↦ ?_⟩
    refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j ↦ ?_) j
    · simp
    · intro _; simpa using hf j
    · intro _; simpa [eq_comm] using hf i
    · intro hij; simpa using hg i j fun h ↦ hij (h ▸ rfl)

/-- The numerical condition for the helper sets. -/
theorem mul_choose_lt {K P p q : ℕ} (hp : 1 ≤ p) (hK : 3 * p + 1 ≤ K) (hK' : K ≤ 3 * p + 3)
    (hP : 120 * K ≤ P * K) (hq : 60 * q ≤ P * K + K) : q * K.choose p < P ^ p := by
  have hP' : 120 ≤ P := Nat.le_of_mul_le_mul_right hP (by omega)
  obtain rfl | hp2 := hp.eq_or_lt
  · rw [Nat.choose_one_right, pow_one]
    nlinarith
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hp2
  have h1 : 121 * (3 * r + 9) * 8 ^ (r + 3) < 7200 * 120 ^ (r + 1) := by
    clear * -
    induction r with
    | zero => norm_num
    | succ r ih =>
      calc 121 * (3 * (r + 1) + 9) * 8 ^ (r + 1 + 3)
          ≤ 16 * (121 * (3 * r + 9) * 8 ^ (r + 3)) := by rw [pow_succ]; nlinarith [pow_pos (show 0 < 8 by norm_num) (r + 3)]
        _ ≤ 120 * (121 * (3 * r + 9) * 8 ^ (r + 3)) := Nat.mul_le_mul_right _ (by norm_num)
        _ < 120 * (7200 * 120 ^ (r + 1)) := by omega
        _ = 7200 * 120 ^ (r + 1 + 1) := by ring
  have h2 : K.choose (2 + r) ≤ 8 ^ (r + 3) := by
    calc K.choose (2 + r) ≤ 2 ^ K := Nat.choose_le_two_pow _ _
      _ ≤ 2 ^ (3 * (r + 3)) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 8 ^ (r + 3) := by rw [pow_mul]; norm_num
  have h3 : 7200 * q ≤ 121 * P * (3 * r + 9) := by
    calc 7200 * q = 120 * (60 * q) := by ring
      _ ≤ 120 * (P * K + K) := by omega
      _ = (120 * P + 120) * K := by ring
      _ ≤ (121 * P) * (3 * r + 9) := Nat.mul_le_mul (by omega) (by omega)
  refine Nat.lt_of_mul_lt_mul_left (a := 7200) ?_
  calc 7200 * (q * K.choose (2 + r)) = 7200 * q * K.choose (2 + r) := by ring
    _ ≤ 121 * P * (3 * r + 9) * 8 ^ (r + 3) := Nat.mul_le_mul h3 h2
    _ = P * (121 * (3 * r + 9) * 8 ^ (r + 3)) := by ring
    _ < P * (7200 * 120 ^ (r + 1)) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
    _ ≤ P * (7200 * P ^ (r + 1)) := by gcongr
    _ = 7200 * P ^ (2 + r) := by ring

/-- For `q ≤ m / 64` there are `q` sets of size `k - 2` that avoid two given points, such that
any `t` of them have a large union. -/
theorem exists_helpers {k m : ℕ} (hk : 7 ≤ k) (hm : 128 * k ≤ m) {ι : Type} [Fintype ι]
    [DecidableEq ι] (hq : 64 * Fintype.card ι ≤ m) (a b : Fin m) :
    ∃ T : ι → Finset (Fin m), (∀ j, (T j).card = k - 2) ∧ (∀ j, a ∉ T j ∧ b ∉ T j) ∧
      (∀ J : Finset ι, J.Nonempty → J.card + k ≤ (J.biUnion T).card + 3) ∧
      ∀ J : Finset ι, 3 ≤ J.card → 2 * k + J.card ≤ (J.biUnion T).card + 2 := by
  classical
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 3 := ⟨k - 3, by omega⟩
  set q := Fintype.card ι with hqdef
  set p := (K - 1) / 3 with hp
  set P := (m - 2 - q) / K with hP
  have hK0 : 0 < K := by omega
  have hPK : P * K ≤ m - 2 - q := Nat.div_mul_le_self _ _
  have hPK' : m - 2 - q < P * K + K := by
    have := Nat.lt_div_mul_add (a := m - 2 - q) hK0
    rwa [← hP] at this
  have hP120 : 120 ≤ P := (Nat.le_div_iff_mul_le hK0).2 (by omega)
  obtain ⟨g, hg⟩ := exists_functions K P p q (by omega) (by omega)
    (mul_choose_lt (by omega) (by omega) (by omega) (Nat.mul_le_mul_right _ hP120) (by omega))
  obtain ⟨φ⟩ : Nonempty (ι ⊕ (Fin K × Fin P) ↪ (({a, b}ᶜ : Finset (Fin m)) : Type)) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    have := Finset.card_le_two (a := a) (b := b)
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, card_compl]
    rw [mul_comm K P]
    omega
  set e := Fintype.equivFin ι
  set U : ι → Finset (Fin K × Fin P) := fun j ↦ univ.image fun l ↦ (l, g (e j) l) with hU
  have hUc : ∀ j, (U j).card = K := fun j ↦ by
    rw [hU, card_image_of_injective _ fun l l' h ↦ (Prod.ext_iff.1 h).1]; simp
  have hUi : ∀ i j, i ≠ j → (U i ∩ U j).card < p := fun i j hij ↦ by
    refine lt_of_le_of_lt ?_ (hg (e i) (e j) fun h ↦ hij (e.injective h))
    refine card_le_card_of_injOn Prod.fst (fun x hx ↦ ?_) fun x hx y hy hxy ↦ ?_
    · simp only [hU, coe_inter, coe_image, coe_univ, Set.image_univ, Set.mem_inter_iff,
        Set.mem_range] at hx
      obtain ⟨⟨l, rfl⟩, ⟨l', h⟩⟩ := hx
      obtain ⟨rfl, h2⟩ := Prod.ext_iff.1 h
      simpa using h2.symm
    · simp only [hU, coe_inter, coe_image, coe_univ, Set.image_univ, Set.mem_inter_iff,
        Set.mem_range] at hx hy
      obtain ⟨⟨l, rfl⟩, -⟩ := hx
      obtain ⟨⟨l', rfl⟩, -⟩ := hy
      obtain rfl : l = l' := hxy
      rfl
  set ψ : ι ⊕ (Fin K × Fin P) ↪ Fin m := φ.trans (Function.Embedding.subtype _) with hψ
  have hψab : ∀ x, ψ x ≠ a ∧ ψ x ≠ b := fun x ↦ by
    have := (φ x).2
    rw [mem_compl, mem_insert, mem_singleton, not_or] at this
    exact this
  have hun : ∀ J : Finset ι, (J.biUnion fun j ↦ (({j} : Finset ι).disjSum (U j)).map ψ).card =
      J.card + (J.biUnion U).card := fun J ↦ by
    rw [← card_disjSum, ← card_map ψ]
    congr 1
    ext x
    simp only [mem_biUnion, mem_map, mem_disjSum, mem_singleton]
    constructor
    · rintro ⟨j, hj, y, (⟨_, rfl, rfl⟩ | ⟨u, hu, rfl⟩), rfl⟩
      · exact ⟨_, Or.inl ⟨_, hj, rfl⟩, rfl⟩
      · exact ⟨_, Or.inr ⟨u, ⟨j, hj, hu⟩, rfl⟩, rfl⟩
    · rintro ⟨y, (⟨j, hj, rfl⟩ | ⟨u, ⟨j, hj, hu⟩, rfl⟩), rfl⟩
      · exact ⟨j, hj, _, Or.inl ⟨j, rfl, rfl⟩, rfl⟩
      · exact ⟨j, hj, _, Or.inr ⟨u, hu, rfl⟩, rfl⟩
  refine ⟨fun j ↦ (({j} : Finset ι).disjSum (U j)).map ψ, fun j ↦ ?_, fun j ↦ ⟨?_, ?_⟩,
    fun J ⟨j, hj⟩ ↦ ?_, fun J hJ ↦ ?_⟩
  · rw [card_map, card_disjSum, hUc, card_singleton]; omega
  · intro h
    obtain ⟨x, -, hx⟩ := mem_map.1 h
    exact (hψab x).1 hx
  · intro h
    obtain ⟨x, -, hx⟩ := mem_map.1 h
    exact (hψab x).2 hx
  · rw [hun]
    have := card_le_card (subset_biUnion_of_mem U hj)
    rw [hUc] at this
    omega
  · rw [hun]
    obtain ⟨I, hIJ, hI⟩ := exists_subset_card_eq hJ
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.1 hI
    have h1 := card_le_card (biUnion_subset_biUnion_of_subset_left U hIJ)
    simp only [biUnion_insert, singleton_biUnion] at h1
    have h2 := card_union_add_card_inter (U x) (U y ∪ U z)
    have h3 := card_union_add_card_inter (U y) (U z)
    have h4 : (U x ∩ (U y ∪ U z)).card ≤ (U x ∩ U y).card + (U x ∩ U z).card := by
      rw [inter_union_distrib_left]; exact card_union_le _ _
    have := hUi x y hxy
    have := hUi x z hxz
    have := hUi y z hyz
    have := hUc x
    have := hUc y
    have := hUc z
    omega

end SparseDictionary
