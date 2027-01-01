module

public import Mathlib

/-!
# Definitions

The definitions of `SparseChallenge`.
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

end SparseDictionary
