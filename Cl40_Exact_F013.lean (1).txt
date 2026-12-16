import Kritov_11_IntegralLatticeCl40
import Kritov_12d_TwoF013NotInL5

/-!
Exact integral multiples of F(0,13) for the five-generator Lie lattice.

This supplement uses both of A. Mokhov's modules unchanged. In a directory
with the two original files (extensions .lean), run the following commands
with Lean 4.37.0 on Linux or macOS. If the attachments end in .lean.txt,
remove the trailing .txt before compiling. In CI, build the two imports first.

    lean -o Kritov_11_IntegralLatticeCl40.olean Kritov_11_IntegralLatticeCl40.lean
    lean -o Kritov_12d_TwoF013NotInL5.olean Kritov_12d_TwoF013NotInL5.lean
    LEAN_PATH=. lean Cl40_Exact_F013.lean

The source files used for this check have the following Git blob IDs.
  11   01572c926eee30a0171951c9fd2b42d0965bb151
  12d  53f8059d20f581a105ef9c781617c151368380e7

The first module uses an unbounded inductive span of five matrices.
The second module filters the span of eight matrices by expression depth.
We apply the second module's invariant directly to the first module's span.
-/

namespace Cl40GenCheck

/-- Here k is a bound on the construction depth. -/
theorem two_F013_not_in_any_level (k : Nat) : ¬ InL5 k (matSmul 2 F013) :=
  fun h => two_F013_not_inv9 (inL5_inv9 h)

end Cl40GenCheck

namespace IntegralLatticeCl40

/-- All five cached matrices agree entry by entry with the invariant module. -/
theorem five_generators_agree :
    A0 = Cl40GenCheck.A0 ∧ A1 = Cl40GenCheck.A1 ∧ A2 = Cl40GenCheck.A2 ∧
    A3 = Cl40GenCheck.A3 ∧ B0 = Cl40GenCheck.B0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    funext i j
    revert j i
    decide

/-- The invariant holds for an arbitrary expression in the original five generators. -/
theorem span5_invariant {X : Mat14} (h : InLieSpan5 X) : Cl40GenCheck.Invariant9 X := by
  rcases Cl40GenCheck.inv9_gens with ⟨a0, a1, a2, a3, b0, _⟩
  rcases five_generators_agree with ⟨e0, e1, e2, e3, eb⟩
  induction h with
  | genA0 => rw [e0]; exact a0
  | genA1 => rw [e1]; exact a1
  | genA2 => rw [e2]; exact a2
  | genA3 => rw [e3]; exact a3
  | genB0 => rw [eb]; exact b0
  | add _ _ hX hY => exact Cl40GenCheck.inv9_add hX hY
  | sub _ _ hX hY => exact Cl40GenCheck.inv9_sub hX hY
  | smul c _ hX => exact Cl40GenCheck.inv9_smul c hX
  | comm _ _ hX hY => exact Cl40GenCheck.inv9_comm hX hY
  | congr heq _ hX => exact (funext fun i => funext (heq i)) ▸ hX

theorem F013_eq_F : F013 = F 0 13 := by
  funext i j
  revert j i
  decide

theorem tau_multiple_F013 (m : Int) : Cl40GenCheck.tau (matSmul m F013) = m := by
  have h : Cl40GenCheck.tau F013 = 1 := by decide
  calc
    _ = m * Cl40GenCheck.tau F013 := by
      simp only [Cl40GenCheck.tau, matSmul, Int.mul_add]
    _ = m := by rw [h, Int.mul_one]

/-- The full intersection with the coordinate line is 4 Z F(0,13). -/
theorem multiple_F013_iff (m : Int) : InLieSpan5 (matSmul m F013) ↔ 4 ∣ m := by
  constructor
  · intro hm
    have h := (span5_invariant hm).2.2.2
    rw [tau_multiple_F013] at h
    exact Int.dvd_iff_emod_eq_zero.mpr h
  · rintro ⟨k, rfl⟩
    refine InLieSpan5.congr ?_ (InLieSpan5.smul k four_F013_in_L5)
    intro i j
    change k * (4 * F013 i j) = (4 * k) * F013 i j
    rw [← Int.mul_assoc, Int.mul_comm k 4]

theorem two_F013_not_in_span5 : ¬ InLieSpan5 (matSmul 2 F013) := by
  rw [multiple_F013_iff]
  decide

/-- Equivalent statement using the generic elementary rotation of module 11. -/
theorem exact_F_zero_thirteen (m : Int) :
    InLieSpan5 (matSmul m (F 0 13)) ↔ 4 ∣ m := by
  rw [← F013_eq_F, multiple_F013_iff]

end IntegralLatticeCl40

#print axioms Cl40GenCheck.two_F013_not_in_any_level
#print axioms IntegralLatticeCl40.multiple_F013_iff
#print axioms IntegralLatticeCl40.two_F013_not_in_span5
#print axioms IntegralLatticeCl40.exact_F_zero_thirteen
