import Kritov_11_IntegralLatticeCl40

import EvenClifford_01a_SumBase

/-!
# Sharp integral multipliers for compressed Cl(4,0)

This supplement connects A. Mokhov's modules at commit 3357f44 in
aleksejmohov647-hub/cl40-so14-integral-lie-lean4. Prepared with ChatGPT
(OpenAI) for review by Alexander Kritov and Alexey Mokhov.

To check in the directory containing all three .lean files, run with Lean
4.37.0 on Linux or macOS. Remove any trailing .txt from filenames first.

    mkdir -p build
    lean -o build/Kritov_11_IntegralLatticeCl40.olean Kritov_11_IntegralLatticeCl40.lean
    lean -o build/EvenClifford_01a_SumBase.olean EvenClifford_01a_SumBase.lean
    LEAN_PATH=build lean -DwarningAsError=true Cl40_PairedBridge.lean

The concrete lattice is the inductive predicate InLieSpan5 from module 11.
Its five generators are A0, A1, A2, A3, B0. Module 11 already derives B1, B2
and B3 from them. The generic paired lattice is InGeneratedLattice m from
EvenClifford01a. The two lattices coincide at m = 7.

Main results in namespace Bridge14
* compressed_iff_paired proves both inclusions for the concrete matrices.
* paired_threshold_even is the exact coordinate test in the abstract model
  for every m >= 2. It assumes no Clifford realization.
* compressed_threshold gives the coordinate test for the 91 directions in
  the concrete model, with the original module 11 matrix and span definitions.
* common_multiplier_iff shows that the common multiplier ideal is 4 Z.

All statements here concern integer matrices. The real Lie-algebra
isomorphism and general Clifford dimension are outside this module.
-/

/-!
## Decomposing the compressed generators into paired rotations

Both modules use the same zero-based ordering of the 14 coordinates.
The generic matrix product starts its sum at zero, while the specialized
product starts with the first summand. We identify the products before
transporting the induction on expressions in the five generators.
-/

namespace Bridge14

open EvenClifford01a
open IntegralLatticeCl40 (A0 A1 A2 A3 B0 Mat14 InLieSpan5)

private theorem mul_eq (X Y : Mat14) : matMul X Y = IntegralLatticeCl40.matMul X Y := by
  funext i j
  simp [matMul, sumNat, IntegralLatticeCl40.matMul, IntegralLatticeCl40.sum14]

theorem bracket_eq_matComm (X Y : Mat14) :
    bracket X Y = IntegralLatticeCl40.matComm X Y := by
  unfold bracket IntegralLatticeCl40.matComm
  rw [mul_eq, mul_eq]
  rfl

/-- Each generator is a sum of three paired rotations, with orientation
chosen to absorb the sign of the first edge in each pair. The entrywise
comparisons check the signs against the cached Clifford matrices. -/
theorem pairedGenerators :
    InGeneratedLattice 7 A0 ∧ InGeneratedLattice 7 A1 ∧ InGeneratedLattice 7 A2 ∧
    InGeneratedLattice 7 A3 ∧ InGeneratedLattice 7 B0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have eq : A0 = matAdd (H 1 2 1) (matAdd (H 1 4 3) (H 1 5 6)) := by
      funext i j
      revert j i
      decide
    rw [eq]
    exact .add (.gen_plus 2 1 (by decide))
      (.add (.gen_plus 4 3 (by decide)) (.gen_plus 5 6 (by decide)))
  · have eq : A1 = matAdd (H (-1) 0 2) (matAdd (H (-1) 5 3) (H (-1) 6 4)) := by
      funext i j
      revert j i
      decide
    rw [eq]
    exact .add (.gen_minus 0 2 (by decide))
      (.add (.gen_minus 5 3 (by decide)) (.gen_minus 6 4 (by decide)))
  · have eq : A2 = matAdd (H 1 0 4) (matAdd (H 1 1 5) (H 1 2 6)) := by
      funext i j
      revert j i
      decide
    rw [eq]
    exact .add (.gen_plus 0 4 (by decide))
      (.add (.gen_plus 1 5 (by decide)) (.gen_plus 2 6 (by decide)))
  · have eq : A3 = matAdd (H (-1) 0 8) (matAdd (H (-1) 1 9) (H (-1) 2 10)) := by
      funext i j
      revert j i
      decide
    rw [eq]
    exact .add (.gen_minus 0 8 (by decide))
      (.add (.gen_minus 1 9 (by decide)) (.gen_minus 2 10 (by decide)))
  · have eq : B0 = matAdd (H (-1) 1 2) (matAdd (H (-1) 3 4) (H (-1) 5 6)) := by
      funext i j
      revert j i
      decide
    rw [eq]
    exact .add (.gen_minus 1 2 (by decide))
      (.add (.gen_minus 3 4 (by decide)) (.gen_minus 5 6 (by decide)))

/-- The entire five-generator integral Lie lattice lies in the lattice
of paired rotations with seven complement pairs. -/
theorem toPaired {X : Mat14} (h : InLieSpan5 X) : InGeneratedLattice 7 X := by
  rcases pairedGenerators with ⟨a0, a1, a2, a3, b0⟩
  induction h with
  | genA0 => exact a0
  | genA1 => exact a1
  | genA2 => exact a2
  | genA3 => exact a3
  | genB0 => exact b0
  | add _ _ hX hY => exact .add hX hY
  | @sub X Y _ _ hX hY =>
    have eq : IntegralLatticeCl40.matSub X Y = matAdd X (matSmul (-1) Y) := by
      funext i j
      simp only [IntegralLatticeCl40.matSub, matAdd, matSmul, Int.neg_mul, Int.one_mul,
        Int.sub_eq_add_neg]
    rw [eq]
    exact .add hX (.smul (-1) hY)
  | smul c _ hX => exact .smul c hX
  | comm _ _ hX hY =>
    rw [← bracket_eq_matComm]
    exact .bracket hX hY
  | congr heq _ hX => exact (funext fun i => funext (heq i)) ▸ hX

end Bridge14

/-!
## A concrete generating star for the 14-dimensional compressed matrices.
The labels of the four singleton Clifford words are 0, 1, 3, 7.
All equalities proved by decision below are closed comparisons of matrix
entries or finite coordinate lists. The path and spanning arguments reuse
the general theorems of EvenClifford01a.
-/

namespace Bridge14
open EvenClifford01a
open IntegralLatticeCl40 (A0 A1 A2 B1 B2 B3 Mat14 InLieSpan5 matComm
  B1_in_L5 B2_in_L5 B3_in_L5)

private abbrev P (s : Int) (x y : Fin 14) := InLieSpan5 (H s x y)
private def Both (v : Fin 14) := P 1 0 v ∧ P (-1) 0 v

private theorem along {s t : Int} {y z : Fin 14}
    (hy : (0 : Fin 14) ≠ y) (hy' : (0 : Fin 14) ≠ comp y)
    (hz : y ≠ z) (hz' : y ≠ comp z)
    (h0 : (0 : Fin 14) ≠ z) (h0' : (0 : Fin 14) ≠ comp z)
    (a : P s 0 y) (b : P t y z) : P (s*t) 0 z := by
  refine InLieSpan5.congr ?_ (.comm a b)
  rw [← bracket_eq_matComm]
  exact bracket_H_path (by decide) s t 0 y z hy hy' hz hz' h0 h0'

private theorem advance {y z : Fin 14} {t : Int}
    (a : Both y) (b : P t y z) (ht : t = 1 ∨ t = -1)
    (hy : (0 : Fin 14) ≠ y) (hy' : (0 : Fin 14) ≠ comp y)
    (hz : y ≠ z) (hz' : y ≠ comp z)
    (h0 : (0 : Fin 14) ≠ z) (h0' : (0 : Fin 14) ≠ comp z) : Both z := by
  have hp := along hy hy' hz hz' h0 h0' a.1 b
  have hm := along hy hy' hz hz' h0 h0' a.2 b
  rcases ht with rfl | rfl
  · exact ⟨hp,hm⟩
  · exact ⟨hm,hp⟩

/-- A0 kills both centres. Bracketing changes only the outer labels. -/
private theorem toggle {x y : Fin 14} (c : Int) (h : Both x)
    (hp : ∀ i j, matSmul c (matComm A0 (H 1 0 x)) i j = H 1 0 y i j)
    (hm : ∀ i j, matSmul c (matComm A0 (H (-1) 0 x)) i j = H (-1) 0 y i j) :
    Both y :=
  ⟨.congr hp (.smul c (.comm .genA0 h.1)), .congr hm (.smul c (.comm .genA0 h.2))⟩

/-- Mixed left-right commutators produce the signed edges between singletons. -/
private theorem d01 : P 1 0 1 :=
  InLieSpan5.congr (by decide) (.comm .genA0 B1_in_L5)
private theorem d02 : P (-1) 0 3 :=
  InLieSpan5.congr (by decide) (.comm .genA0 B2_in_L5)
private theorem d21 : P 1 3 1 :=
  InLieSpan5.congr (by decide) (.comm .genA2 B1_in_L5)
private theorem d12 : P 1 1 3 :=
  InLieSpan5.congr (by decide) (.comm .genA1 B2_in_L5)
private theorem d13 : P (-1) 1 7 :=
  InLieSpan5.congr (by decide) (.comm .genA1 B3_in_L5)
private theorem d23 : P 1 3 7 :=
  InLieSpan5.congr (by decide) (.comm .genA2 B3_in_L5)

/-- The path 0 to 3 to 1 supplies the other sign at the first edge. -/
private theorem star1 : Both 1 :=
  ⟨d01, along (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) d02 d21⟩

private theorem star3 : Both 3 :=
  advance star1 d12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem star7 : Both 7 :=
  advance star1 d13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Three new edges end at two-letter words without the first letter. -/
private theorem star5 : Both 5 := by
  have step : P (-1) 1 5 := InLieSpan5.congr (by decide) (.comm .genA1 d12)
  exact advance star1 step (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem star9 : Both 9 := by
  have step : P 1 1 9 := InLieSpan5.congr (by decide) (.comm .genA1 d13)
  exact advance star1 step (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem star11 : Both 11 := by
  have step : P 1 3 11 := InLieSpan5.congr (by decide) (.comm .genA2 d23)
  exact advance star3 step (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem star2 : Both 2 := toggle 1 star1 (by decide) (by decide)
private theorem star4 : Both 4 := toggle 1 star3 (by decide) (by decide)
private theorem star6 : Both 6 := toggle (-1) star5 (by decide) (by decide)
private theorem star8 : Both 8 := toggle 1 star7 (by decide) (by decide)
private theorem star10 : Both 10 := toggle (-1) star9 (by decide) (by decide)
private theorem star12 : Both 12 := toggle (-1) star11 (by decide) (by decide)

/-- Both paired rotations for each of the twelve allowed leaves. -/
theorem compressedStar (v : Fin 14) (hv : v ≠ 0) (hc : v ≠ comp 0) :
    InLieSpan5 (H 1 0 v) ∧ InLieSpan5 (H (-1) 0 v) := by
  have cover : ∀ a : Fin 14, a ≠ 0 → a ≠ comp 0 →
      a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨
      a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 := by decide
  rcases cover v hv hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact star1
  · exact star2
  · exact star3
  · exact star4
  · exact star5
  · exact star6
  · exact star7
  · exact star8
  · exact star9
  · exact star10
  · exact star11
  · exact star12

theorem ofPaired {X : Mat14} (h : InGeneratedLattice 7 X) : InLieSpan5 X := by
  have hs := (inGeneratedLattice_iff_starSpanning 7 (by decide) X).mp h
  refine StarSpanningLattice.rec (m := 7) (motive := fun Y _ => InLieSpan5 Y)
    ?_ ?_ ?_ ?_ ?_ hs
  · exact fun v hv hc => (compressedStar v hv hc).1
  · exact fun v hv hc => (compressedStar v hv hc).2
  · exact fun _ _ hX hY => .add hX hY
  · intro c X _ hX
    exact .smul c hX
  · intro U V _ _ hU hV
    rw [bracket_eq_matComm]
    exact .comm hU hV

theorem compressed_iff_paired (X : Mat14) : InLieSpan5 X ↔ InGeneratedLattice 7 X :=
  ⟨toPaired, ofPaired⟩

end Bridge14

/-!
## Sharp multipliers for the abstract paired model in even dimensions at least four
The two divisibility tests use different components of the same invariant.
-/

namespace Bridge14
open EvenClifford01a

private theorem scale_multiple {m : Nat} {a d : Int} {U : Mat (2 * m)}
    (h : InGeneratedLattice m (matSmul a U)) (hd : a ∣ d) :
    InGeneratedLattice m (matSmul d U) := by
  obtain ⟨k, rfl⟩ := hd
  have heq : matSmul (a * k) U = matSmul k (matSmul a U) := by
    funext i j
    simp only [matSmul, Int.mul_comm a k, Int.mul_assoc]
  rw [heq]
  exact InGeneratedLattice.smul k h

private theorem F_at_edge {N : Nat} {x y : Fin N} (h : x ≠ y) : F x y x y = 1 := by
  unfold F
  rw [fin_bne_true h, fin_beq_true (rfl : x = x), fin_beq_true (rfl : y = y),
      fin_beq_false h.symm]
  rfl

/-- Only one coordinate of an oriented complement edge contributes to the sum. -/
private theorem tau_pair_first {m : Nat} {x : Fin (2 * m)} (hx : x.val < m) :
    tauM m (F x (comp x)) = 1 := by
  have hc : m ≤ (comp x).val := by simp only [comp]; omega
  unfold tauM
  rw [sumNat_single m x.val _ hx]
  · rw [dite_eq_left x.isLt]
    exact F_at_edge (comp_ne_self (by omega) x).symm
  · intro j hj hjx
    have hj2 : j < 2 * m := by omega
    have ne1 : x ≠ (⟨j, hj2⟩ : Fin (2 * m)) := by intro h; exact hjx (congrArg Fin.val h).symm
    have ne2 : comp x ≠ (⟨j, hj2⟩ : Fin (2 * m)) := by
      intro h
      have he : (comp x).val = j := congrArg Fin.val h
      omega
    rw [dite_eq_left hj2]
    unfold F
    rw [fin_beq_false ne1, fin_beq_false ne2, bool_and_false]
    rfl

private theorem tau_pair {m : Nat} (x : Fin (2 * m)) :
    tauM m (F x (comp x)) = 1 ∨ tauM m (F x (comp x)) = -1 := by
  by_cases hx : x.val < m
  · exact Or.inl (tau_pair_first hx)
  · right
    have he : (comp x).val < m := by simp only [comp]; omega
    have hflip : F x (comp x) = matSmul (-1) (F (comp x) (comp (comp x))) := by
      rw [comp_comp]
      funext i j
      rw [matSmul, Int.neg_mul, Int.one_mul, F_antisymm (comp x) x i j]
    rw [hflip, tauM_smul, tau_pair_first he, Int.mul_one]

/-- Reflection sends a noncomplementary edge to a disjoint edge. -/
private theorem F_at_reflection {m : Nat} {x y : Fin (2 * m)} (h : y ≠ comp x) :
    F x y (comp x) (comp y) = 0 := by
  have hn := (comp_ne_self (by omega) x).symm
  unfold F
  rw [fin_beq_false hn, fin_beq_false h, bool_and_false]
  rfl

/-- The coefficient of an elementary rotation ranges over 4ℤ or 2ℤ,
depending on whether its two coordinates are complementary. -/
theorem paired_threshold_even (m : Nat) (hm : 2 ≤ m)
    (x y : Fin (2 * m)) (hxy : x ≠ y) (d : Int) :
    InGeneratedLattice m (matSmul d (F x y)) ↔ (if y = comp x then (4 : Int) else 2) ∣ d := by
  by_cases hc : y = comp x
  · subst y
    rw [ite_eq_left rfl]
    constructor
    · intro h
      have ht := tauMod4M_of_inLatticeInv m _ (inGeneratedLattice_subset_inv m h)
      unfold TauMod4M at ht
      rw [tauM_smul] at ht
      rcases tau_pair x with e | e
      · rw [e, Int.mul_one] at ht
        exact Int.dvd_iff_emod_eq_zero.mpr ht
      · rw [e, Int.mul_neg, Int.mul_one] at ht
        omega
    · exact scale_multiple (four_Kx_in_generated_lattice m hm x)
  · rw [ite_eq_right hc]
    constructor
    · intro h
      rcases inGeneratedLattice_subset_inv m h with ⟨P, M, add, _, _, hp, hm, _, _⟩
      have e := F_at_edge hxy
      have ec := F_at_reflection hc
      have a := add x y
      have b := add (comp x) (comp y)
      rw [matSmul, e, Int.mul_one] at a
      rw [matSmul, ec, Int.mul_zero, hp x y, hm x y] at b
      omega
    · exact scale_multiple (two_F_in_generated_lattice m x y hc)

/-- Specialization to the 91 coordinate directions in dimension 14. -/
theorem paired_threshold (x y : Fin 14) (hxy : x ≠ y) (d : Int) :
    InGeneratedLattice 7 (matSmul d (F x y)) ↔ (if y = comp x then (4 : Int) else 2) ∣ d :=
  paired_threshold_even 7 (by decide) x y hxy d

end Bridge14

/-! ## Coordinate tests in the compressed lattice -/

namespace Bridge14
open EvenClifford01a
open IntegralLatticeCl40 (InLieSpan5)

/-- Both source modules use the same oriented elementary rotation. -/
theorem rotation_agrees (x y : Fin 14) :
    IntegralLatticeCl40.F x y = F x y := by
  funext i j
  unfold IntegralLatticeCl40.F F
  by_cases h : x = y
  · subst y
    simp
  rw [ite_eq_right h, fin_bne_true h]
  by_cases hi : i = x
  · subst i
    by_cases hj : j = y
    · subst j
      simp [b2i, h, Ne.symm h]
    · simp [b2i, h, Ne.symm h, hj, Ne.symm hj]
  by_cases hi' : i = y
  · subst i
    by_cases hj : j = x
    · subst j
      simp [b2i, h, Ne.symm h]
    · simp [b2i, h, Ne.symm h, hj, Ne.symm hj]
  simp [b2i, hi, Ne.symm hi, hi', Ne.symm hi']

/-- Every integer multiple of every coordinate rotation, in the notation
of the original compressed Cl(4,0) module. Indices run from 0 to 13. -/
theorem compressed_threshold (x y : Fin 14) (hxy : x ≠ y) (d : Int) :
    InLieSpan5 (IntegralLatticeCl40.matSmul d (IntegralLatticeCl40.F x y)) ↔
      (if x.val + y.val = 13 then (4 : Int) else 2) ∣ d := by
  have hc : y = comp x ↔ x.val + y.val = 13 := by
    rw [Fin.ext_iff]
    simp only [comp]
    omega
  rw [rotation_agrees, compressed_iff_paired]
  change InGeneratedLattice 7 (matSmul d (F x y)) ↔ _
  rw [paired_threshold x y hxy d]
  by_cases h : y = comp x
  · rw [ite_eq_left h, ite_eq_left (hc.mp h)]
  · rw [ite_eq_right h, ite_eq_right (mt hc.mpr h)]

/-- The common multiplier test for all 91 unordered pairs. -/
theorem common_multiplier_iff (d : Int) :
    (∀ x y : Fin 14, x < y →
      InLieSpan5 (IntegralLatticeCl40.matSmul d (IntegralLatticeCl40.F x y))) ↔ 4 ∣ d := by
  constructor
  · intro h
    exact (compressed_threshold 0 13 (by decide) d).mp (h 0 13 (by decide))
  · intro hd x y hxy
    rw [compressed_threshold x y (Fin.ne_of_lt hxy)]
    split
    · exact hd
    · omega

theorem all_91_four (x y : Fin 14) (hxy : x < y) :
    InLieSpan5 (IntegralLatticeCl40.matSmul 4 (IntegralLatticeCl40.F x y)) :=
  (common_multiplier_iff 4).mpr (by decide) x y hxy

end Bridge14

#print axioms Bridge14.compressedStar
#print axioms Bridge14.compressed_iff_paired
#print axioms Bridge14.paired_threshold_even
#print axioms Bridge14.compressed_threshold
#print axioms Bridge14.common_multiplier_iff
#print axioms Bridge14.all_91_four
