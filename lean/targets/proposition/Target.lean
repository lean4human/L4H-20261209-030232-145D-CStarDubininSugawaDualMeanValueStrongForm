import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators

/-- Product of a nonempty list in a potentially nonunital algebra.
The empty-list branch is unused in the conjecture. -/
def krishnaFactorProduct {A : Type*} [Mul A] [Zero A] : List A → A
  | [] => 0
  | x :: xs => xs.foldl (· * ·) x

/-- The product of the given linear factors, with multiplicities. -/
def krishnaDualPoly {A : Type*} [NonUnitalCommRing A] {n : ℕ}
    (a : Fin n → A) (z : A) : A :=
  krishnaFactorProduct (List.ofFn fun j => z - a j)

/-- The derivative is the sum of products with one factor omitted. -/
def krishnaDualDerivative {A : Type*} [NonUnitalCommRing A] {n : ℕ}
    (a : Fin n → A) (z : A) : A :=
  ∑ j : Fin n, krishnaFactorProduct ((List.ofFn fun i => z - a i).eraseIdx j.val)

/-- Krishna's arXiv v1 Conjecture 3.2, with the C*-order written using its positive cone. -/
noncomputable def wishpool_target_prop : Prop :=
  ∀ (A : Type*) [NonUnitalCommCStarAlgebra A] (n : ℕ), 2 ≤ n →
    ∀ (a : Fin n → A) (z : A), krishnaDualDerivative a z ≠ 0 →
      ∃ w : A, krishnaDualDerivative a w = 0 ∧
        ∃ b : A,
          (krishnaDualPoly a z - krishnaDualPoly a w) *
              star (krishnaDualPoly a z - krishnaDualPoly a w) -
            ((1 : ℂ) / (n : ℂ) ^ 2) •
              ((z - w) * krishnaDualDerivative a z *
                star (krishnaDualDerivative a z) * star (z - w)) =
          star b * b
