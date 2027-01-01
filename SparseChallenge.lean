module

public import Mathlib

/-!
# How many samples determine a sparse dictionary?

A dictionary is a real `n × m` matrix `A`. A code is a vector with at most `k` nonzero
entries. We choose a list of codes `x 0, …, x (N - 1)` before `A` is known, and ask when the
data `A *ᵥ x j` determine `A` and the codes, up to order and scale of the columns.

We bound the number `N` of codes that is needed for every dictionary with the spark condition,
and for almost every dictionary. Throughout, `m ≥ 2 k` and `n ≥ 2 k`.
-/

@[expose] public section

namespace SparseDictionary

open MeasureTheory
open scoped Matrix

/-- A vector is `k`-sparse if at most `k` of its coordinates are nonzero. -/
def IsSparse {m : ℕ} (k : ℕ) (u : Fin m → ℝ) : Prop :=
  (Function.support u).ncard ≤ k

/-- A code is a `k`-sparse vector in dimension `m`. -/
abbrev Code (m k : ℕ) := {u : Fin m → ℝ // IsSparse k u}

/-- The spark condition: `A u = A v` implies `u = v` for all `k`-sparse `u` and `v`. -/
def SparkCondition {n m : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  ∀ u v : Fin m → ℝ,
    IsSparse k u → IsSparse k v → A *ᵥ u = A *ᵥ v → u = v

/-- The data `A *ᵥ x j` determine `A` and the codes `x j`, up to order and scale of the columns.
Let any matrix `B` and any codes `z j` give the same data. Then, for one permutation `σ` and
nonzero scalars `d`, column `i` of `B` is `d i` times column `σ i` of `A`, and entry `i` of `z j`
is entry `σ i` of `x j` divided by `d i`. Nothing is assumed about `B` except its size. -/
def Determines {n m k N : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (x : Fin N → Code m k) : Prop :=
  ∀ (B : Matrix (Fin n) (Fin m) ℝ) (z : Fin N → Code m k),
    (∀ j, B *ᵥ (z j).val = A *ᵥ (x j).val) →
    ∃ (σ : Equiv.Perm (Fin m)) (d : Fin m → ℝ),
      (∀ i, d i ≠ 0) ∧
      (∀ i r, B r i = A r (σ i) * d i) ∧
      (∀ j i, (z j).val i = (d i)⁻¹ * (x j).val (σ i))

/-- A property holds for almost every real `n × m` matrix, for Lebesgue measure on the entries. -/
def AlmostEveryMatrix (n m : ℕ)
    (p : Matrix (Fin n) (Fin m) ℝ → Prop) : Prop :=
  ∀ᵐ a ∂(volume : Measure (Fin n → Fin m → ℝ)), p (Matrix.of a)

/-- The list `x` works for every dictionary with `n` rows and the spark condition. -/
def WorksForEverySpark {m k N : ℕ} (n : ℕ) (x : Fin N → Code m k) : Prop :=
  ∀ A : Matrix (Fin n) (Fin m) ℝ, SparkCondition k A → Determines A x

/-- The list `x` works for almost every dictionary with `n` rows. -/
def WorksAlmostEverywhere {m k N : ℕ} (n : ℕ) (x : Fin N → Code m k) : Prop :=
  AlmostEveryMatrix n m (fun A ↦ Determines A x)

/-- Almost every dictionary with at least `2 * k` rows has the spark condition. -/
theorem ae_spark (n m k : ℕ) (hn : 2 * k ≤ n) :
    AlmostEveryMatrix n m (SparkCondition k) := by
  sorry

/-- For `k ≥ 3`, no list of at most `m² / (128 k)` codes works for every dictionary with the
spark condition. -/
theorem lower_bound (n m k : ℕ)
    (hk : 3 ≤ k) (hm : 2 * k ≤ m) (hn : 2 * k ≤ n) :
    ∀ N : ℕ, (N : ℝ) ≤ (m : ℝ) ^ 2 / (128 * (k : ℝ)) →
      ¬ ∃ x : Fin N → Code m k, WorksForEverySpark n x := by
  sorry

/-- For `k ≥ 3`, some list of at most `2¹⁹ (m² / k + k m)` codes works for every dictionary with
the spark condition. For `k ≤ √m` this has the same order `m² / k` as the lower bound. -/
theorem main_upper_bound (n m k : ℕ)
    (hk : 3 ≤ k) (hm : 2 * k ≤ m) (hn : 2 * k ≤ n) :
    ∃ N : ℕ,
      (N : ℝ) ≤ (2 : ℝ) ^ 19 * ((m : ℝ) ^ 2 / k + (k : ℝ) * m) ∧
      ∃ x : Fin N → Code m k, WorksForEverySpark n x := by
  sorry

/-- For `k ≥ 2`, some list of at most `16 m² + m` codes works for every dictionary with the
spark condition. -/
theorem quadratic_upper_bound (n m k : ℕ)
    (hk : 2 ≤ k) (hm : 2 * k ≤ m) (hn : 2 * k ≤ n) :
    ∃ N : ℕ, (N : ℝ) ≤ 16 * (m : ℝ) ^ 2 + m ∧
      ∃ x : Fin N → Code m k, WorksForEverySpark n x := by
  sorry

/-- For `k = 2`, no list of at most `m^(3/2) / 8` codes works for every dictionary with the
spark condition. -/
theorem two_sparse_lower_bound (n m : ℕ)
    (hm : 4 ≤ m) (hn : 4 ≤ n) :
    ∀ N : ℕ, (N : ℝ) ≤ (m : ℝ) ^ (3 / 2 : ℝ) / 8 →
      ¬ ∃ x : Fin N → Code m 2, WorksForEverySpark n x := by
  sorry

/-- For `k = 2`, some list of at most `m ⌈16 √m⌉` codes works for every dictionary with the
spark condition. -/
theorem two_sparse_upper_bound (n m : ℕ)
    (hm : 4 ≤ m) (hn : 4 ≤ n) :
    ∃ N : ℕ,
      (N : ℝ) ≤ (m : ℝ) * (⌈16 * Real.sqrt m⌉₊ : ℝ) ∧
      ∃ x : Fin N → Code m 2, WorksForEverySpark n x := by
  sorry

/-- For `k = 1`, some list of `m` codes works for every dictionary with the spark condition. -/
theorem one_sparse_upper_bound (n m : ℕ)
    (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ∃ x : Fin m → Code m 1, WorksForEverySpark n x := by
  sorry

/-- Some list of at most `2 m` codes works for almost every dictionary. -/
theorem ae_upper_bound (n m k : ℕ)
    (hk : 1 ≤ k) (hm : 2 * k ≤ m) (hn : 2 * k ≤ n) :
    ∃ N : ℕ, N ≤ 2 * m ∧
      ∃ x : Fin N → Code m k, WorksAlmostEverywhere n x := by
  sorry

/-- Fewer than `m` codes don't determine any dictionary with the spark condition. -/
theorem single_dictionary_lower_bound (n m k : ℕ)
    (hk : 1 ≤ k) (hm : 2 * k ≤ m) (hn : 2 * k ≤ n) :
    ∀ N : ℕ, N < m →
      ¬ ∃ (x : Fin N → Code m k) (A : Matrix (Fin n) (Fin m) ℝ),
        SparkCondition k A ∧ Determines A x := by
  sorry

end SparseDictionary
