# EvenClifford

Formal verification in Lean 4 (with Mathlib v4.24.0) of the even-dimensional part of **Theorem 1** for compressed Clifford multiplication:

`g_Cl(n) ≅ so(2^n - 2, R)` for all even `n >= 4`,

including the explicit specialization for `Cl(4,0)`: `g_Cl(4) ≅ so(14, R)`.

## Verification
All theorems (`EvenCl.theorem1_even`, `EvenCl.evenEquiv`, `EvenCl.cl40Equiv`) are verified in Lean 4.24.0 without `sorry` or custom axioms, relying solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
