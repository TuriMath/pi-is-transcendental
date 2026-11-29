import Mathlib

/-!
# π is transcendental: statement A (Noether)

Source (Wikipedia, "Pi"; Freek 100 item 53; Lindemann 1882):
> π is also a transcendental number, which means that it is not the solution of any
> non-constant polynomial equation with rational coefficients.
-/

namespace TuriMath.PiIsTranscendental.A

open Polynomial

/-- **π is transcendental** (Lindemann, 1882).

Mapping from the source quote to the Lean:
* "π"                                         ↦ `Real.pi` (Mathlib's real constant π).
* "polynomial … with rational coefficients"   ↦ polynomials in `ℚ[X]` (base ring `ℚ`).
* "is the solution of" a polynomial equation  ↦ `aeval Real.pi p = 0` (inside `IsAlgebraic`).
* "non-constant"                              ↦ `IsAlgebraic` asks for `p ≠ 0`; for a polynomial
                                                 with a root this is the same as non-constant
                                                 (proved below as `statement_iff_nonconstant`).
* "is a transcendental number … not …"        ↦ Mathlib's `Transcendental ℚ Real.pi`,
                                                 i.e. `¬ IsAlgebraic ℚ Real.pi`.

Choices: base ring `ℚ` (not `ℤ`) because the source says "rational coefficients";
π as a real number (not complex) because the source treats π as a real constant.
The Lindemann–Weierstrass theorem is not assumed: the statement is unconditional. -/
def Statement : Prop := Transcendental ℚ Real.pi

/-! ## Sanity section

`Statement` has no hypotheses, so there is nothing to show jointly satisfiable.
Instead we check that Mathlib's `Transcendental` unfolds to the source's wording:
"not a root of any non-constant polynomial with rational coefficients". -/

/-- Unfolded form: no nonzero rational polynomial vanishes at π. -/
theorem statement_iff_nonzero :
    Statement ↔ ∀ p : ℚ[X], p ≠ 0 → aeval Real.pi p ≠ 0 := by
  unfold Statement Transcendental IsAlgebraic
  push Not
  rfl

/-- The source's exact wording: π is not a root of any *non-constant* rational polynomial. -/
theorem statement_iff_nonconstant :
    Statement ↔ ∀ p : ℚ[X], 0 < p.natDegree → aeval Real.pi p ≠ 0 := by
  rw [statement_iff_nonzero]
  constructor
  · intro h p hp
    exact h p (fun h0 => by simp [h0] at hp)
  · intro h p hp0 hroot
    rcases Nat.eq_zero_or_pos p.natDegree with hd | hd
    · rw [eq_C_of_natDegree_eq_zero hd] at hroot hp0
      simp only [aeval_C, map_eq_zero] at hroot
      exact hp0 (by simp [hroot])
    · exact h p hd hroot

/-- The source's example polynomial `x⁵/120 − x³/6 + x` is non-constant with rational
coefficients, so it is one of the polynomials the statement quantifies over. -/
example : 0 < (C (1 / 120) * X ^ 5 - C (1 / 6) * X ^ 3 + X : ℚ[X]).natDegree := by
  have h : (C (1 / 120) * X ^ 5 - C (1 / 6) * X ^ 3 + X : ℚ[X]).natDegree = 5 := by
    compute_degree!
  omega

end TuriMath.PiIsTranscendental.A
