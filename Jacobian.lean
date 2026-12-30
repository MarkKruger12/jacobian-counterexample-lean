/-
A counterexample to the Jacobian conjecture in three variables, checked by Lean.
The map was announced in July 2026 (Levent Alpöge, credited to Claude).
This file was written by Claude on 2026-12-29 to check the map itself.
Earlier Lean checks of the same map are listed in README.md.

The conjecture: a polynomial map whose Jacobian determinant is a nonzero constant
has a polynomial inverse.
-/
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

open MvPolynomial

variable (K : Type*) [Field K] [CharZero K]

/-- The three polynomials, in the variables x = X 0, y = X 1, z = X 2. -/
noncomputable def F : Fin 3 → MvPolynomial (Fin 3) K :=
  let x : MvPolynomial (Fin 3) K := X 0
  let y : MvPolynomial (Fin 3) K := X 1
  let z : MvPolynomial (Fin 3) K := X 2
  let u : MvPolynomial (Fin 3) K := 1 + x * y
  ![u ^ 3 * z + y ^ 2 * u * (4 + 3 * x * y),
    y + 3 * x * u ^ 2 * z + 3 * x * y ^ 2 * (4 + 3 * x * y),
    2 * x - 3 * x ^ 2 * y - x ^ 3 * z]

/-- The same map acting on points. -/
noncomputable def f (p : Fin 3 → K) : Fin 3 → K := fun i => eval p (F K i)

omit [CharZero K] in
/-- 1. The Jacobian determinant is the constant -2. -/
theorem det_jacobian :
    (Matrix.of fun i j => pderiv j (F K i)).det = C (-2 : K) := by
  -- the derivative of a number such as 2, 3 or 4 is zero
  have hn : ∀ (j : Fin 3) (n : ℕ) [n.AtLeastTwo],
      pderiv j (OfNat.ofNat n : MvPolynomial (Fin 3) K) = 0 := by
    intro j n _
    simpa using Derivation.map_natCast
      (pderiv j : Derivation K (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K))
      (OfNat.ofNat n)
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, F, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, map_add, map_sub, pderiv_mul, pderiv_pow, pderiv_one,
    pderiv_X_self, pderiv_X_of_ne h01, pderiv_X_of_ne h02, pderiv_X_of_ne h10,
    pderiv_X_of_ne h12, pderiv_X_of_ne h20, pderiv_X_of_ne h21, hn]
  rw [map_neg, map_ofNat]
  push_cast
  ring

/-- 2. Three different points land on the same point. -/
theorem three_points :
    f K ![0, 0, -1/4] = ![-1/4, 0, 0] ∧
    f K ![1, -3/2, 13/2] = ![-1/4, 0, 0] ∧
    f K ![-1, 3/2, 13/2] = ![-1/4, 0, 0] := by
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> simp [f, F] <;> norm_num

/-- 3. So the map is not one-to-one. -/
theorem not_injective : ¬ Function.Injective (f K) := by
  intro h
  have e := h ((three_points K).1.trans (three_points K).2.1.symm)
  have e0 := congrFun e 0
  simp at e0

/-- 4. So no polynomial map undoes it. -/
theorem no_polynomial_inverse :
    ¬ ∃ G : Fin 3 → MvPolynomial (Fin 3) K, ∀ p, (fun i => eval (f K p) (G i)) = p := by
  rintro ⟨G, hG⟩
  exact not_injective K
    (Function.LeftInverse.injective (g := fun q i => eval q (G i)) hG)

/-- All together, over the complex numbers, where the conjecture is usually stated. -/
theorem jacobian_conjecture_fails_in_three_variables :
    ∃ P : Fin 3 → MvPolynomial (Fin 3) ℂ,
      (∃ c : ℂ, c ≠ 0 ∧ (Matrix.of fun i j => pderiv j (P i)).det = C c) ∧
      ¬ ∃ G : Fin 3 → MvPolynomial (Fin 3) ℂ,
          ∀ p : Fin 3 → ℂ, (fun i => eval (fun j => eval p (P j)) (G i)) = p :=
  ⟨F ℂ, ⟨-2, by norm_num, det_jacobian ℂ⟩, no_polynomial_inverse ℂ⟩

#print axioms jacobian_conjecture_fails_in_three_variables
