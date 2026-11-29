import Theorems.PiIsTranscendental.A
import Theorems.PiIsTranscendental.B

/-!
# π is transcendental: A ↔ B (Euler)

Matching proof: a rational polynomial and a coefficient list are translated into each other;
each direction uses the other statement as hypothesis.
-/

namespace TuriMath.PiIsTranscendental

open Polynomial

theorem equiv : A.Statement ↔ B.Statement := by
  rw [A.statement_iff_nonzero]
  constructor
  · intro h n c ⟨i, hi, hci⟩
    have hp : (∑ j : Fin (n + 1), C (c j) * X ^ (j : ℕ) : ℚ[X]) ≠ 0 := by
      intro h0
      have := congrArg (fun q : ℚ[X] => q.coeff (i : ℕ)) h0
      simp [coeff_C_mul, coeff_X_pow] at this
      rw [Finset.sum_eq_single i] at this
      · simp at this; exact hci this
      · intro j _ hj
        have hne : (i : ℕ) ≠ j := fun e => hj (Fin.ext e.symm)
        simp [hne]
      · simp
    have := h _ hp
    intro h0
    apply this
    rw [← h0]
    simp [B.evalCoeffs, map_sum]
  · intro h p hp0
    have hd : p.natDegree ≠ 0 ∨ p.natDegree = 0 := by omega
    have key : aeval Real.pi p = B.evalCoeffs (fun i : Fin (p.natDegree + 1) => p.coeff i) Real.pi := by
      rw [aeval_eq_sum_range, B.evalCoeffs, Finset.sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Algebra.smul_def]
    rcases hd with hd | hd
    · rw [key]
      exact h _ _ ⟨⟨p.natDegree, by omega⟩, by simpa using Nat.pos_of_ne_zero hd,
        by simpa using hp0⟩
    · rw [eq_C_of_natDegree_eq_zero hd] at hp0 ⊢
      simp only [aeval_C]
      simpa using hp0

end TuriMath.PiIsTranscendental
