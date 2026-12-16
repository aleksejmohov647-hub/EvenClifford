import Kritov_11_IntegralLatticeCl40

/-!
The integral spanning-tree certificate at scale 256.
This alternative implementation follows A. Mokhov's proposed module 13
(Kritov_13_SpanningTree256, commit a240f77) and uses module 11 unchanged.
The matrix statement here is over the integers. To deduce the real generation
claim, identify these matrices with the phase-transformed compressed operators,
pass to the real span and use skew-symmetry.
-/

namespace IntegralLatticeCl40
namespace TreeCertificate

def Edge (d : Int) (u v : Idx) : Prop := InLieSpan5 (matSmul d (F u v))

private def K := matSmul 4 F013
private theorem hk : InLieSpan5 K := four_F013_in_L5

theorem central : Edge 4 0 13 := InLieSpan5.congr (by decide) hk

/-- Attaching one leaf to a centre, then applying A0 to reach the next leaf. -/
private theorem twoLeaves {M : Mat14} (h : InLieSpan5 M)
    {s t : Int} {u v u' v' : Idx}
    (p : ∀ i j, matSmul s (matComm M K) i j = matSmul 8 (F u v) i j)
    (q : ∀ i j, matSmul t (matComm A0 (matSmul 8 (F u v))) i j =
      matSmul 8 (F u' v') i j) :
    Edge 8 u v ∧ Edge 8 u' v' := by
  have x := InLieSpan5.congr p (InLieSpan5.smul s (InLieSpan5.comm h hk))
  exact ⟨x, InLieSpan5.congr q (InLieSpan5.smul t (InLieSpan5.comm InLieSpan5.genA0 x))⟩

-- Each of the next six proofs certifies two weighted edges by exact evaluation.
-- The two signs are applied to the first commutator and the normalized second step.
theorem left1 : Edge 8 0 11 ∧ Edge 8 0 12 :=
  twoLeaves (s := 1) (t := -1) (InLieSpan5.add .genA1 B1_in_L5) (by decide) (by decide)

theorem left2 : Edge 8 0 9 ∧ Edge 8 0 10 :=
  twoLeaves (s := -1) (t := -1) (InLieSpan5.add .genA2 B2_in_L5) (by decide) (by decide)

theorem left3 : Edge 8 0 5 ∧ Edge 8 0 6 :=
  twoLeaves (s := 1) (t := -1) (InLieSpan5.add .genA3 B3_in_L5) (by decide) (by decide)

theorem right1 : Edge 8 2 13 ∧ Edge 8 1 13 :=
  twoLeaves (s := -1) (t := -1) (InLieSpan5.sub .genA1 B1_in_L5) (by decide) (by decide)

theorem right2 : Edge 8 4 13 ∧ Edge 8 3 13 :=
  twoLeaves (s := -1) (t := -1) (InLieSpan5.sub .genA2 B2_in_L5) (by decide) (by decide)

theorem right3 : Edge 8 8 13 ∧ Edge 8 7 13 :=
  twoLeaves (s := -1) (t := -1) (InLieSpan5.sub .genA3 B3_in_L5) (by decide) (by decide)


/-- A single nonzero term survives the explicit sum over 14 coordinates. -/
private theorem sum_one (k : Idx) (z : Int) :
    sum14 (fun a => if a = k then z else 0) = z := by
  have one : ∀ b : Idx, sum14 (fun a => if a = b then 1 else 0) = 1 := by decide
  calc
    _ = sum14 (fun a => (if a = k then 1 else 0) * z) := by
      apply congrArg sum14
      funext a
      split <;> simp
    _ = sum14 (fun a => if a = k then 1 else 0) * z := by
      simp only [sum14, Int.add_mul]
    _ = z := by rw [one, Int.one_mul]

private theorem left_action (c : Int) {u v : Idx} (huv : u ≠ v)
    (Y : Mat14) (i j : Idx) :
    matMul (matSmul c (F u v)) Y i j =
      if i = u then c * Y v j else if i = v then -(c * Y u j) else 0 := by
  unfold matMul
  by_cases h : i = u
  · subst i
    rw [ite_eq_left rfl, ← sum_one v (c * Y v j)]
    apply congrArg sum14
    funext a
    by_cases h : a = v <;> simp [matSmul, F, huv, h]
  · rw [ite_eq_right h]
    by_cases h' : i = v
    · subst i
      rw [ite_eq_left rfl, ← sum_one u (-(c * Y u j))]
      apply congrArg sum14
      funext a
      by_cases ha : a = u <;> simp [matSmul, F, huv, h, ha, Int.neg_mul, Int.mul_neg]
    · simp [sum14, matSmul, F, huv, h, h']

theorem Edge.reverse {a : Int} {u v : Idx} (h : Edge a u v) : Edge a v u := by
  refine InLieSpan5.congr ?_ (InLieSpan5.smul (-1) h)
  intro i j
  have sw : F v u i j = -F u v i j := by
    by_cases h : u = v
    · subst v
      simp [F]
    by_cases hi : i = u
    · subst i
      by_cases hj : j = v <;> simp [F, h, Ne.symm h, hj]
    by_cases hv : i = v
    · subst i
      by_cases hj : j = u <;> simp [F, h, hi, hj]
    simp [F, h, Ne.symm h, hi, hv]
  simp only [matSmul, sw, Int.mul_neg, Int.neg_mul, Int.one_mul]

/-- Brackets multiply the two integral weights. -/
theorem Edge.join {a b : Int} {u v w : Idx}
    (h : Edge a u v) (g : Edge b v w) (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    Edge (a * b) u w := by
  refine InLieSpan5.congr ?_ (InLieSpan5.comm h g)
  intro i j
  unfold matComm matSub
  rw [left_action a huv, left_action b hvw]
  by_cases hi : i = u
  · subst i
    by_cases hj : j = w <;> simp [matSmul, F, huv, hvw, huw, hj]
  by_cases hv : i = v
  · subst i
    simp [matSmul, F, huv, hvw, huw, hi, Ne.symm hvw, Ne.symm huw]
  by_cases hw : i = w
  · subst i
    by_cases hj : j = u <;> simp [matSmul, F, huv, huw, hi, hv, hj, Ne.symm huv,
      Int.mul_comm, Int.mul_neg]
  simp [matSmul, F, hi, hv, hw]

theorem Edge.scale {a : Int} {u v : Idx} (h : Edge a u v) (k : Int) :
    Edge (k * a) u v := by
  refine InLieSpan5.congr ?_ (InLieSpan5.smul k h)
  intro i j
  simp only [matSmul, Int.mul_assoc]


/-- The two centres and their respective sets of six leaves cover all vertices. -/
private theorem classify (x : Idx) :
    x = 0 ∨ x = 13 ∨ (x ≠ 0 ∧ x ≠ 13 ∧ Edge 8 0 x) ∨ (x ≠ 0 ∧ x ≠ 13 ∧ Edge 8 x 13) := by
  have split14 : ∀ a : Idx, a = 0 ∨ a = 13 ∨
      (a ≠ 0 ∧ a ≠ 13 ∧ (a = 11 ∨ a = 12 ∨ a = 9 ∨ a = 10 ∨ a = 5 ∨ a = 6)) ∨
      (a ≠ 0 ∧ a ≠ 13 ∧ (a = 2 ∨ a = 1 ∨ a = 4 ∨ a = 3 ∨ a = 8 ∨ a = 7)) := by decide
  rcases split14 x with e | e | ⟨h0,h13,h⟩ | ⟨h0,h13,h⟩
  · exact .inl e
  · exact .inr (.inl e)
  · refine .inr (.inr (.inl ⟨h0,h13,?_⟩))
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact left1.1
    · exact left1.2
    · exact left2.1
    · exact left2.2
    · exact left3.1
    · exact left3.2
  · refine .inr (.inr (.inr ⟨h0,h13,?_⟩))
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact right1.1
    · exact right1.2
    · exact right2.1
    · exact right2.2
    · exact right3.1
    · exact right3.2

/-- Each path has weight 4, 8, 32, 64 or 256. All divide 256. -/
theorem connected {u v : Idx} (hne : u ≠ v) : Edge 256 u v := by
  have c : (0 : Idx) ≠ 13 := by decide
  rcases classify u with rfl | rfl | ⟨u0,u13,hu⟩ | ⟨u0,u13,hu⟩ <;>
    rcases classify v with rfl | rfl | ⟨v0,v13,hv⟩ | ⟨v0,v13,hv⟩
  · exact absurd rfl hne
  · exact central.scale 64
  · exact hv.scale 32
  · exact (central.join hv.reverse c (Ne.symm v13) hne).scale 8
  · exact central.reverse.scale 64
  · exact absurd rfl hne
  · exact (central.reverse.join hv (Ne.symm c) (Ne.symm v0) hne).scale 8
  · exact hv.reverse.scale 32
  · exact hu.reverse.scale 32
  · exact (hu.reverse.join central u0 c hne).scale 8
  · exact (hu.reverse.join hv u0 (Ne.symm v0) hne).scale 4
  · exact (hu.reverse.join central u0 c u13).join hv.reverse u13 (Ne.symm v13) hne
  · exact (hu.join central.reverse u13 (Ne.symm c) hne).scale 8
  · exact hu.scale 32
  · exact (hu.join central.reverse u13 (Ne.symm c) u0).join hv u0 (Ne.symm v0) hne
  · exact (hu.join hv.reverse u13 (Ne.symm v13) hne).scale 4

end TreeCertificate

/-- All 91 elementary rotations at a sufficient common integral scale. -/
theorem all_91_256_in_L5 (u v : Idx) (huv : u < v) : InLieSpan5 (matSmul 256 (F u v)) :=
  TreeCertificate.connected (Fin.ne_of_lt huv)

end IntegralLatticeCl40

#print axioms IntegralLatticeCl40.all_91_256_in_L5
