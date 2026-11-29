import Theorems.PiIsTranscendental.A

/-!
# π is transcendental: proof (Euler)

Lindemann's argument, specialised to π.

1. Suppose π is algebraic. Then `iπ` is algebraic; let `α_j` be the roots (with multiplicity) of
   its minimal polynomial `q` over ℚ.
2. Since `exp (iπ) = -1`, `∏_j (1 + exp α_j) = 0`. Expanding,
   `∑_{S ⊆ roots} exp (β_S) = 0` where `β_S = ∑_{j ∈ S} α_j`.
3. The polynomial `∏_S (X - β_S)` has rational coefficients: its coefficients are symmetric
   polynomials in the `α_j` (`genPoly`, `coeff_genPoly_mem`, `lift_spec`).
   Dividing out the `m ≥ 1` zero roots and clearing denominators gives `f : ℤ[X]` with
   `f(0) ≠ 0` whose complex roots are exactly the nonzero `β_S`, and
   `m + ∑_{r ∈ roots f} exp r = 0`.
4. Hermite's approximation (`LindemannWeierstrass.exp_polynomial_approx`) turns this into an
   integer that is not divisible by a large prime `p` yet has absolute value `< 1`
   (`key_contra`). Contradiction.

Mathlib lemmas that carry the weight:
`LindemannWeierstrass.exp_polynomial_approx` (analytic part, Hermite integrals),
`Polynomial.pow_smul_sum_map_aroots_aeval_mem_range_algebraMap` and
`MvPolynomial.symmetricSubalgebra.aevalMultiset_map_aroots_mem_range_algebraMap`
(symmetric functions of roots are rational / integral),
`IsFractionRing.aroots_integerNormalization`, `Complex.exp_pi_mul_I`, `Finset.prod_one_add`,
`FloorSemiring.tendsto_mul_pow_div_factorial_sub_atTop`, `Nat.exists_infinite_primes`.
-/

namespace TuriMath.PiIsTranscendental

open Polynomial Complex Filter

open scoped Nat

/-- Analytic step: no `f : ℤ[X]` with `f 0 ≠ 0` and `m ≥ 1` can satisfy
`m + ∑_{r ∈ roots f} exp r = 0`. -/
theorem key_contra (f : ℤ[X]) (hf : f.eval 0 ≠ 0) (m : ℕ) (hm : 0 < m)
    (h : (m : ℂ) + ((f.aroots ℂ).map exp).sum = 0) : False := by
  obtain ⟨c, hc⟩ := LindemannWeierstrass.exp_polynomial_approx f hf
  set L := f.leadingCoeff with hL
  set dg := f.natDegree
  set R := f.aroots ℂ
  set D := Multiset.card R
  have hf0 : f ≠ 0 := fun h0 => hf (by simp [h0])
  have hL0 : L ≠ 0 := leadingCoeff_ne_zero.mpr hf0
  set A : ℝ := (|(L : ℝ)|) ^ dg * |c|
  have ht := FloorSemiring.tendsto_mul_pow_div_factorial_sub_atTop (D : ℝ) A 1
  have hev : ∀ᶠ p : ℕ in atTop, (D : ℝ) * A ^ p / (p - 1)! < 1 :=
    ht.eventually (gt_mem_nhds one_pos)
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hev
  obtain ⟨p, hpge, hp⟩ :=
    Nat.exists_infinite_primes (N0 + (eval 0 f).natAbs + m + L.natAbs + 1)
  have hpN0 : N0 ≤ p := by omega
  have hpf : p > (eval 0 f).natAbs := by omega
  have hpm : m < p := by omega
  have hpL : L.natAbs < p := by omega
  obtain ⟨n, hn, g, hg, hbd⟩ := hc p hpf hp
  have hsplit : (f.map (algebraMap ℤ ℂ)).Splits := IsAlgClosed.splits _
  obtain ⟨z, hz⟩ := pow_smul_sum_map_aroots_aeval_mem_range_algebraMap f g L (p * dg)
    dvd_rfl (hg.trans (Nat.sub_le _ _)) hsplit
  -- the integer
  set Nint : ℤ := L ^ (p * dg) * (m * n) + p * z
  have hNC : (Nint : ℂ) = - ((L : ℂ) ^ (p * dg) *
      (R.map (fun r => n • exp r - p • aeval r g)).sum) := by
    have hz' : (z : ℂ) = (L : ℂ) ^ (p * dg) * (R.map (fun r => aeval r g)).sum := by
      simpa [zsmul_eq_mul, Algebra.smul_def] using hz
    have hm' : (m : ℂ) = -(R.map exp).sum := eq_neg_of_add_eq_zero_left h
    simp only [Nint, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, hz', hm',
      zsmul_eq_mul, nsmul_eq_mul, Multiset.sum_map_sub, Multiset.sum_map_mul_left]
    ring
  have hbound : ‖(Nint : ℂ)‖ < 1 := by
    rw [hNC, norm_neg, norm_mul, norm_pow]
    have h1 : ‖(R.map (fun r => n • exp r - p • aeval r g)).sum‖ ≤ D * (c ^ p / (p - 1)!) := by
      refine (norm_multiset_sum_le _).trans ?_
      rw [Multiset.map_map]
      refine (Multiset.sum_le_card_nsmul _ (c ^ p / (p - 1)!) ?_).trans ?_
      · intro x hx
        obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
        exact hbd hr
      · simp [D, nsmul_eq_mul]
    have hcp : c ^ p ≤ |c| ^ p := by
      rw [← abs_pow]; exact le_abs_self _
    calc ‖(L : ℂ)‖ ^ (p * dg) * ‖(R.map (fun r => n • exp r - p • aeval r g)).sum‖
        ≤ |(L : ℝ)| ^ (p * dg) * (D * (|c| ^ p / (p - 1)!)) := by
          have : ‖(L : ℂ)‖ = |(L : ℝ)| := by simp
          rw [this]
          gcongr
          exact h1.trans (by gcongr)
      _ = (D : ℝ) * A ^ p / (p - 1)! := by
          simp only [A, mul_pow, ← pow_mul]; ring_nf
      _ < 1 := hN0 p hpN0
  have hN0' : Nint = 0 := by
    have : |(Nint : ℝ)| < 1 := by
      have := hbound; rwa [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs] at this
    have h2 : |Nint| < 1 := by exact_mod_cast this
    rw [abs_lt] at h2; omega
  have hdvd : (p : ℤ) ∣ L ^ (p * dg) * (m * n) := by
    have : (p : ℤ) ∣ Nint := by rw [hN0']; exact dvd_zero _
    exact (dvd_add_left (dvd_mul_right _ _)).mp this
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hpz.dvd_or_dvd hdvd with h3 | h3
  · have := hpz.dvd_of_dvd_pow h3
    have := Int.natAbs_dvd_natAbs.mpr this
    simp at this
    exact absurd (Nat.le_of_dvd (Int.natAbs_pos.mpr hL0) this) (by omega)
  rcases hpz.dvd_or_dvd h3 with h4 | h4
  · have : p ∣ m := by exact_mod_cast h4
    exact absurd (Nat.le_of_dvd hm this) (by omega)
  · exact hn h4

/-- `∏_{S ⊆ σ} (X - ∑_{j ∈ S} Y_j)` over the multivariate ring `ℚ[Y_j : j ∈ σ]`. -/
noncomputable def genPoly (σ : Type*) [Fintype σ] : (MvPolynomial σ ℚ)[X] :=
  ∏ S : Finset σ, (X - C (∑ j ∈ S, MvPolynomial.X j))

theorem coeff_genPoly_mem {σ : Type*} [Fintype σ] [DecidableEq σ] (n : ℕ) :
    (genPoly σ).coeff n ∈ MvPolynomial.symmetricSubalgebra σ ℚ := by
  intro e
  show (MvPolynomial.rename e).toRingHom _ = _
  rw [← Polynomial.coeff_map]
  refine congrArg (fun p : (MvPolynomial σ ℚ)[X] => p.coeff n) ?_
  simp only [genPoly, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C]
  refine Fintype.prod_equiv (Equiv.finsetCongr e)
    (fun S : Finset σ => (X : (MvPolynomial σ ℚ)[X]) - C ((MvPolynomial.rename e).toRingHom (∑ j ∈ S, MvPolynomial.X j)))
    (fun S : Finset σ => (X : (MvPolynomial σ ℚ)[X]) - C (∑ j ∈ S, MvPolynomial.X j)) fun S => ?_
  simp [Finset.sum_map, map_sum]

theorem lift_spec (q : ℚ[X]) (hq : q.Monic) [DecidableEq (q.aroots ℂ).ToType] :
    ∃ P : ℚ[X], P.map (algebraMap ℚ ℂ) =
      ∏ S : Finset (q.aroots ℂ).ToType, (X - C (∑ j ∈ S, (j : ℂ))) := by
  set σ := (q.aroots ℂ).ToType
  have hprod : (∏ S : Finset σ, (X - C (∑ j ∈ S, (j : ℂ)))) =
      (genPoly σ).map (MvPolynomial.aeval (fun j : σ => (j : ℂ))).toRingHom := by
    simp only [genPoly, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C]
    simp [map_sum]
  rw [← Polynomial.mem_lifts, Polynomial.lifts_iff_coeff_lifts, hprod]
  intro n
  rw [Polynomial.coeff_map]
  have hs := coeff_genPoly_mem (σ := σ) n
  have := MvPolynomial.symmetricSubalgebra.aevalMultiset_map_aroots_mem_range_algebraMap
    (σ := σ) (R := ℚ) (A := ℂ) (q := q) (p := ⟨_, hs⟩) (IsAlgClosed.splits _)
  have e : (q.aroots ℂ).map (q.leadingCoeff • ·) =
      (Finset.univ : Finset σ).val.map (fun j : σ => (j : ℂ)) := by
    rw [hq.leadingCoeff, Multiset.map_univ_coe]; simp
  rw [e, MvPolynomial.symmetricSubalgebra.aevalMultiset_map] at this
  exact this

/-- **π is transcendental** (Lindemann, 1882). -/
theorem main : A.Statement := by
  unfold A.Statement
  classical
  intro hal
  have hI : IsIntegral ℚ I := ⟨X ^ 2 + 1, by monicity!, by simp⟩
  have hπ : IsIntegral ℚ ((Real.pi : ℝ) : ℂ) :=
    (hal.isIntegral).map (IsScalarTower.toAlgHom ℚ ℝ ℂ)
  have hint : IsIntegral ℚ (I * Real.pi) := hI.mul hπ
  set q := minpoly ℚ (I * Real.pi)
  have hq : q.Monic := minpoly.monic hint
  have hq0 : q ≠ 0 := minpoly.ne_zero hint
  set σ := (q.aroots ℂ).ToType
  have hmem : I * Real.pi ∈ q.aroots ℂ := by
    rw [mem_aroots]; exact ⟨hq0, minpoly.aeval ℚ _⟩
  obtain ⟨j0, hj0⟩ : ∃ j : σ, (j : ℂ) = I * Real.pi := by
    rw [← Multiset.map_univ_coe (q.aroots ℂ)] at hmem
    obtain ⟨j, -, hj⟩ := Multiset.mem_map.mp hmem
    exact ⟨j, hj⟩
  obtain ⟨Pq, hPq⟩ := lift_spec q hq
  set β : Finset σ → ℂ := fun S => ∑ j ∈ S, (j : ℂ)
  set Z := (Finset.univ : Finset (Finset σ)).filter (fun S => β S = 0)
  set NZ := (Finset.univ : Finset (Finset σ)).filter (fun S => β S ≠ 0)
  set m := Z.card
  set Pnz : ℂ[X] := ∏ S ∈ NZ, (X - C (β S))
  -- split off the zero roots
  have hsplit : (∏ S : Finset σ, (X - C (β S))) = X ^ m * Pnz := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun S => β S = 0)]
    congr 1
    rw [Finset.prod_congr rfl (g := fun _ => (X : ℂ[X])), Finset.prod_const]
    intro S hS
    simp [(Finset.mem_filter.mp hS).2]
  have hXm : ((X : ℚ[X]) ^ m).Monic := monic_X_pow m
  set P0 := Pq /ₘ X ^ m
  have hP0 : P0.map (algebraMap ℚ ℂ) = Pnz := by
    simp only [P0]
    rw [map_divByMonic _ hXm, hPq, hsplit, Polynomial.map_pow, map_X,
      mul_divByMonic_cancel_left _ (monic_X_pow m)]
  have hroots : P0.aroots ℂ = NZ.val.map β := by
    rw [aroots_def, hP0]
    simp only [Pnz, Finset.prod_eq_multiset_prod]
    have := roots_multiset_prod_X_sub_C (NZ.val.map β)
    rwa [Multiset.map_map] at this
  have hP0coeff : P0.coeff 0 ≠ 0 := by
    intro h0
    have : Pnz.coeff 0 = 0 := by rw [← hP0, coeff_map, h0, map_zero]
    rw [coeff_zero_eq_eval_zero, eval_prod, Finset.prod_eq_zero_iff] at this
    obtain ⟨S, hS, hS0⟩ := this
    simp only [eval_sub, eval_X, eval_C, zero_sub, neg_eq_zero] at hS0
    exact (Finset.mem_filter.mp hS).2 hS0
  set f := IsLocalization.integerNormalization (nonZeroDivisors ℤ) P0
  have hf0 : f.eval 0 ≠ 0 := by
    rw [← coeff_zero_eq_eval_zero]
    simpa [f] using hP0coeff
  have hfroots : f.aroots ℂ = NZ.val.map β := by
    rw [← hroots]; exact IsFractionRing.aroots_integerNormalization P0
  -- the exponential identity
  have hprod : ∏ j : σ, (1 + exp (j : ℂ)) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ j0)
    rw [hj0, mul_comm, exp_pi_mul_I]; ring
  rw [Finset.prod_one_add, Finset.powerset_univ] at hprod
  have hsum : ∑ S : Finset σ, exp (β S) = 0 := by
    rw [← hprod]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp [β, Complex.exp_sum]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S => β S = 0)] at hsum
  have hZ : ∑ S ∈ Z, exp (β S) = m := by
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℂ))]
    · simp [m]
    · intro S hS; simp [(Finset.mem_filter.mp hS).2]
  have hNZ : ∑ S ∈ NZ, exp (β S) = ((f.aroots ℂ).map exp).sum := by
    rw [hfroots, Multiset.map_map, Finset.sum_eq_multiset_sum]; rfl
  have hm : 0 < m := Finset.card_pos.mpr ⟨∅, by simp [Z, β]⟩
  exact key_contra f hf0 m hm (by rw [← hZ, ← hNZ]; exact hsum)

end TuriMath.PiIsTranscendental
