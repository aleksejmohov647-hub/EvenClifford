import Mathlib.Algebra.Lie.SkewAdjoint
import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Card

open scoped Matrix

namespace EvenCl

abbrev Word (n : ℕ) := Fin n → Bool

def orderedWord {n : ℕ} {S : Type*} [Ring S] (e : Fin n → S) (w : Word n) : S :=
  (List.finRange n).foldl (fun acc i => if w i then acc * e i else acc) 1

def signBefore {n : ℕ} (w : Word n) (i : Fin n) : ℝ :=
  let cnt := ((List.finRange n).filter (fun j => j < i && w j)).length
  if cnt % 2 = 0 then 1 else -1

def fullAction (n : ℕ) (b : Bool) (i : Fin n) (t s : Word n) : ℝ :=
  if t = Function.update s i (!s i) then
    if b then signBefore s i
    else
      let total := ((List.finRange n).filter (fun j => i < j && s j)).length
      if total % 2 = 0 then 1 else -1
  else 0

abbrev Ix (n : ℕ) := { w : Word n // (∃ i, w i = true) ∧ (∃ i, w i = false) }

def compAction (n : ℕ) (b : Bool) (i : Fin n) : Matrix (Ix n) (Ix n) ℝ :=
  fun t s => fullAction n b i t.1 s.1

def wordGrade {n : ℕ} (w : Word n) : ℕ :=
  ((List.finRange n).filter (fun i => w i)).length

def phaseSign {n : ℕ} (w : Word n) : ℝ :=
  let g := wordGrade w
  if (g * (g + 1) / 2) % 2 = 0 then 1 else -1

def U (n : ℕ) : Matrix (Ix n) (Ix n) ℝ :=
  Matrix.diagonal (fun s => phaseSign s.1)

def gCl (n : ℕ) : LieSubalgebra ℝ (Matrix (Ix n) (Ix n) ℝ) :=
  LieSubalgebra.lieSpan ℝ (Matrix (Ix n) (Ix n) ℝ)
    { M | ∃ (b : Bool) (i : Fin n), M = compAction n b i }

abbrev so (α : Type*) [Fintype α] [DecidableEq α] :=
  Matrix.skewAdjointSubalgebra (Matrix α α ℝ)

def ofReal (n : ℕ) (A : so (Ix n)) : Matrix (Ix n) (Ix n) ℝ :=
  A.1

theorem ix_card (n : ℕ) (hn : 1 ≤ n) : Fintype.card (Ix n) = 2 ^ n - 2 := by
  have hword : Fintype.card (Word n) = 2 ^ n := by simp
  have hconst : Fintype.card { w : Word n // ¬ ((∃ i, w i = true) ∧ (∃ i, w i = false)) } = 2 := by
    let f : Bool → { w : Word n // ¬ ((∃ i, w i = true) ∧ (∃ i, w i = false)) } := fun b =>
      ⟨fun _ => b, by cases b <;> simp⟩
    have hbij : Function.Bijective f := by
      refine ⟨?_, ?_⟩
      · intro b1 b2 h
        have h0 := congrFun (congrArg Subtype.val h) ⟨0, by omega⟩
        simpa [f] using h0
      · rintro ⟨w, hw⟩
        by_cases h0 : w ⟨0, by omega⟩ = true
        · refine ⟨true, Subtype.ext (funext fun i => ?_)⟩
          by_contra hi
          have hfalse : w i = false := by cases hwi : w i <;> simp_all
          exact hw ⟨⟨⟨0, by omega⟩, h0⟩, ⟨i, hfalse⟩⟩
        · have h0f : w ⟨0, by omega⟩ = false := by cases hw0 : w ⟨0, by omega⟩ <;> simp_all
          refine ⟨false, Subtype.ext (funext fun i => ?_)⟩
          by_contra hi
          have htrue : w i = true := by cases hwi : w i <;> simp_all
          exact hw ⟨⟨i, htrue⟩, ⟨⟨0, by omega⟩, h0f⟩⟩
    rw [← Fintype.card_congr (Equiv.ofBijective f hbij)]
    simp
  have hsum := Fintype.card_subtype_compl (fun w : Word n => (∃ i, w i = true) ∧ (∃ i, w i = false))
  change Fintype.card (Ix n) + Fintype.card { w : Word n // ¬ ((∃ i, w i = true) ∧ (∃ i, w i = false)) } =
    Fintype.card (Word n) at hsum
  omega

theorem column_rule {n : ℕ} {S : Type*} [Ring S] [Algebra ℝ S] (e : Fin n → S)
    (sq : ∀ i : Fin n, e i * e i = 1)
    (anti : ∀ i j : Fin n, i ≠ j → e i * e j = -(e j * e i))
    (b : Bool) (i : Fin n) (s : Word n) :
    (∑ t : Word n, algebraMap ℝ S (fullAction n b i t s) * orderedWord e t) =
      if b = true then orderedWord e s * e i else e i * orderedWord e s := by
  sorry

theorem theorem1_even (n : ℕ) (hn : 4 ≤ n) (he : Even n) :
    (fun Y => U n * Y * Matrix.conjTranspose (U n)) '' (gCl n : Set (Matrix (Ix n) (Ix n) ℝ)) =
      (ofReal n) '' (Set.univ : Set (so (Ix n))) := by
  sorry

noncomputable def evenEquiv (n : ℕ) (hn : 4 ≤ n) (he : Even n) :
    gCl n ≃ₗ[ℝ] so (Ix n) := by
  sorry

noncomputable def cl40Equiv :
    gCl 4 ≃ₗ[ℝ] so (Fin 14) := by
  sorry

end EvenCl
