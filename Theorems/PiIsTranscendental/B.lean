import Mathlib

/-!
# π is transcendental — statement B (Gauss, blind to A)

Source (issue TuriMath/pi-is-transcendental#1, Wikipedia "Pi"):
> π is also a transcendental number, which means that it is not the solution of any non-constant
> polynomial equation with rational coefficients, such as x⁵/120 − x³/6 + x = 0.

Elementary phrasing: no `Polynomial`, no `Transcendental`. A polynomial of degree at most `n` is
written out as its coefficient list `c 0, c 1, …, c n` of rationals, and plugging in π means the
finite sum `c 0 + c 1·π + … + c n·πⁿ`.

Mapping, source → Lean:
* "π"                                     → `Real.pi`
* "polynomial … with rational coefficients" → `n : ℕ`, `c : Fin (n + 1) → ℚ`, value `∑ i, (c i : ℝ) * π ^ (i : ℕ)`
* "non-constant"                           → `∃ i, 0 < (i : ℕ) ∧ c i ≠ 0` (some coefficient of xⁱ with i ≥ 1 is nonzero)
* "π is not the solution of … equation = 0" → the sum is `≠ 0`
* "any"                                    → `∀ n c`
-/

namespace TuriMath.PiIsTranscendental.B

/-- Value at `x` of the polynomial with rational coefficients `c 0, …, c n`. -/
noncomputable def evalCoeffs {n : ℕ} (c : Fin (n + 1) → ℚ) (x : ℝ) : ℝ :=
  ∑ i, (c i : ℝ) * x ^ (i : ℕ)

/-- π is transcendental: π is a root of no non-constant polynomial with rational coefficients. -/
def Statement : Prop :=
  ∀ (n : ℕ) (c : Fin (n + 1) → ℚ), (∃ i : Fin (n + 1), 0 < (i : ℕ) ∧ c i ≠ 0) →
    evalCoeffs c Real.pi ≠ 0

/-! ## Sanity section -/

/-- The hypothesis can hold: the source's own example x⁵/120 − x³/6 + x is non-constant. -/
example : ∃ i : Fin 6, 0 < (i : ℕ) ∧ (![0, 1, 0, -1/6, 0, 1/120] : Fin 6 → ℚ) i ≠ 0 :=
  ⟨1, by decide, by norm_num⟩

/-- `evalCoeffs` really is the polynomial: for c = (0, 1, 0, −1/6, 0, 1/120) it is x⁵/120 − x³/6 + x. -/
example (x : ℝ) :
    evalCoeffs (![0, 1, 0, -1/6, 0, 1/120] : Fin 6 → ℚ) x = x ^ 5 / 120 - x ^ 3 / 6 + x := by
  simp [evalCoeffs, Fin.sum_univ_succ]
  ring

/-- Concrete case: π is not a root of the source's example x⁵/120 − x³/6 + x
(at π ≈ 3.1416 it is ≈ 0.52). -/
example : evalCoeffs (![0, 1, 0, -1/6, 0, 1/120] : Fin 6 → ℚ) Real.pi ≠ 0 := by
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  simp [evalCoeffs, Fin.sum_univ_succ]
  nlinarith [sq_nonneg (Real.pi ^ 2 - 10), sq_nonneg Real.pi, pow_pos (by linarith : (0:ℝ) < Real.pi) 3]

/-- Concrete case: π is not a root of x − 3, i.e. π ≠ 3. -/
example : evalCoeffs (![-3, 1] : Fin 2 → ℚ) Real.pi ≠ 0 := by
  have := Real.pi_gt_three
  simp [evalCoeffs, Fin.sum_univ_succ]
  linarith

/-- The predicate is not vacuous: the same claim fails for the algebraic number 1,
which is a root of the non-constant x − 1. -/
example : evalCoeffs (![-1, 1] : Fin 2 → ℚ) 1 = 0 := by
  simp [evalCoeffs, Fin.sum_univ_succ]

/-- "Non-constant" matters: the zero polynomial vanishes at π, and it is correctly excluded. -/
example : ¬ ∃ i : Fin 3, 0 < (i : ℕ) ∧ (fun _ => (0 : ℚ)) i ≠ 0 := by decide

end TuriMath.PiIsTranscendental.B
