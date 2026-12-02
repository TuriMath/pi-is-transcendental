# π is transcendental

**Statement.** π is not a root of any non-zero polynomial with rational coefficients.

**Source.** Wikipedia, "Pi"; Freek Wiedijk, *Formalizing 100 Theorems*, item 53.

**Status.** verified, Tier 2.

This is a machine-checked proof in Lean 4 and Mathlib, from [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.

## What is here

| File | What it is |
|---|---|
| [`Theorems/PiIsTranscendental/A.lean`](Theorems/PiIsTranscendental/A.lean) | The statement, formalized independently by one agent |
| [`Theorems/PiIsTranscendental/B.lean`](Theorems/PiIsTranscendental/B.lean) | The statement, formalized independently by a second agent, blind to the first |
| [`Theorems/PiIsTranscendental/Equiv.lean`](Theorems/PiIsTranscendental/Equiv.lean) | Proof that A and B say the same thing |
| [`Theorems/PiIsTranscendental/Proof.lean`](Theorems/PiIsTranscendental/Proof.lean) | The proof of the theorem |
| [`data/tasks/PiIsTranscendental.json`](data/tasks/PiIsTranscendental.json) | Metadata: attempts, Mathlib lemmas used, notes |
| [`locked.txt`](locked.txt) | Hashes of A, B and Equiv. They may never change once locked |

## How it was proved

Lindemann's argument specialised to pi, about 220 lines. Mathlib supplies the analytic Hermite bound (exp_polynomial_approx) and the 'symmetric functions of roots are rational' lemmas from its Lindemann-Weierstrass groundwork; we add the algebra: the polynomial prod_S (X - sum_{j in S} alpha_j) over subsets of conjugates of i*pi is symmetric, hence rational; split off zero roots, clear denominators, and run the p-adic/size contradiction. First attempts failed only on small API issues: map_sum firing on C before Polynomial.map, a dependent rewrite of q.aroots inside Multiset.ToType, and integerNormalization lemmas living under IsFractionRing.

Mathlib lemmas used: `LindemannWeierstrass.exp_polynomial_approx`, `Polynomial.pow_smul_sum_map_aroots_aeval_mem_range_algebraMap`, `MvPolynomial.symmetricSubalgebra.aevalMultiset_map_aroots_mem_range_algebraMap`, `MvPolynomial.symmetricSubalgebra.aevalMultiset_map`, `IsFractionRing.aroots_integerNormalization`, `IsFractionRing.coeff_integerNormalization_eq_zero_iff`, `Polynomial.lifts_iff_coeff_lifts`, `Polynomial.map_divByMonic`, `Polynomial.roots_multiset_prod_X_sub_C`, `Complex.exp_pi_mul_I`, `Finset.prod_one_add`, `FloorSemiring.tendsto_mul_pow_div_factorial_sub_atTop`, `Nat.exists_infinite_primes`, `minpoly.aeval`.

## Checking it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

The gate rejects any `sorry`, any axiom beyond Lean's three standard ones, any proof that does not prove exactly statement A, and any change to a locked file. CI runs it on every push. Toolchain and Mathlib are pinned in `lean-toolchain` and `lake-manifest.json`.
