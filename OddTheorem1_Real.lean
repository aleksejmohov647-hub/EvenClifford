import OddTheorem1_Final
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Algebra.Lie.Matrix
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.Algebra.Ring.GrindInstances
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Lie.Classical
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Algebra.Lie.Prod

/-!
Real Lie equivalences for odd n ≥ 3 in Euclidean signature.
See OddCl.generator, OddCl.gCl, OddCl.splitEquiv, OddCl.suEquiv and
OddCl.theorem1_odd_real. Requires Lean 4.37.1 and Mathlib v4.37.1.
This companion file is kept out of the Init-only build. MIT license, see LICENSE.
-/

/-!
Comparison of the coordinate model over ℝ with Mathlib's real Lie subalgebras
of complex matrices. The span uses real scalars and the ordinary commutator.
-/
noncomputable section
namespace OddRealSource
open OddTransport
attribute [local instance 100] LieRing.ofAssociativeRing
variable {N : ℕ}

def asMatrix (X : CM ℝ N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j => ⟨(X i j).1, (X i j).2⟩

def fromMatrix (X : Matrix (Fin N) (Fin N) ℂ) : CM ℝ N :=
  fun i j => ((X i j).re, (X i j).im)

@[simp] theorem asMatrix_fromMatrix (X : Matrix (Fin N) (Fin N) ℂ) :
    asMatrix (fromMatrix X) = X := rfl

@[simp] theorem fromMatrix_asMatrix (X : CM ℝ N) : fromMatrix (asMatrix X) = X := rfl

theorem asMatrix_injective : Function.Injective (asMatrix (N := N)) :=
  Function.LeftInverse.injective fromMatrix_asMatrix

theorem asMatrix_surjective : Function.Surjective (asMatrix (N := N)) :=
  fun X => ⟨fromMatrix X, asMatrix_fromMatrix X⟩

theorem asMatrix_zero : asMatrix (N := N) (fun _ _ => (0,0)) = 0 := rfl

theorem asMatrix_add (A B : CM ℝ N) :
    asMatrix (cadd A B) = asMatrix A + asMatrix B := rfl

theorem asMatrix_smul (a : ℝ) (A : CM ℝ N) :
    asMatrix (cscale a A) = a • asMatrix A := by
  apply Matrix.ext
  intro i j
  rw [Matrix.smul_apply]
  apply Complex.ext
  · rw [Complex.smul_re, smul_eq_mul]; rfl
  · rw [Complex.smul_im, smul_eq_mul]; rfl

theorem total_range (n : ℕ) (f : ℕ → ℝ) :
    OddScalar.total n f = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp [OddScalar.total]
  | succ n ih => rw [OddScalar.total, ih, Finset.sum_range_succ]

theorem total_fin (f : Fin N → ℝ) :
    OddScalar.total N (fun k => if h : k < N then f ⟨k,h⟩ else 0) = ∑ k, f k := by
  rw [total_range, Finset.sum_fin_eq_sum_range]

theorem asMatrix_cbr (A B : CM ℝ N) :
    asMatrix (cbr A B) = ⁅asMatrix A, asMatrix B⁆ := by
  apply Matrix.ext
  intro i j
  rw [LieRing.of_associative_ring_bracket, Matrix.sub_apply,
    Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  apply Complex.ext
  · rw [Complex.re_sum]
    exact total_fin (fun k => ((asMatrix A i k * asMatrix B k j) -
      (asMatrix B i k * asMatrix A k j)).re)
  · rw [Complex.im_sum]
    exact total_fin (fun k => ((asMatrix A i k * asMatrix B k j) -
      (asMatrix B i k * asMatrix A k j)).im)

theorem fromMatrix_add (A B : Matrix (Fin N) (Fin N) ℂ) :
    fromMatrix (A + B) = cadd (fromMatrix A) (fromMatrix B) := rfl

theorem fromMatrix_smul (a : ℝ) (A : Matrix (Fin N) (Fin N) ℂ) :
    fromMatrix (a • A) = cscale a (fromMatrix A) :=
  asMatrix_injective (asMatrix_smul a (fromMatrix A)).symm

theorem fromMatrix_cbr (A B : Matrix (Fin N) (Fin N) ℂ) :
    fromMatrix ⁅A,B⁆ = cbr (fromMatrix A) (fromMatrix B) :=
  asMatrix_injective (asMatrix_cbr (fromMatrix A) (fromMatrix B)).symm

theorem lie_iff (P : CM ℝ N → Prop) (A : CM ℝ N) :
    CLie P A ↔ asMatrix A ∈ LieSubalgebra.lieSpan ℝ _ (asMatrix '' {X | P X}) := by
  constructor
  · intro h
    induction h with
    | base hx => exact LieSubalgebra.subset_lieSpan ⟨_, hx, rfl⟩
    | zero => rw [asMatrix_zero]; exact LieSubalgebra.zero_mem _
    | add _ _ h₁ h₂ =>
      rw [asMatrix_add]
      exact LieSubalgebra.add_mem _ h₁ h₂
    | smul a _ h =>
      rw [asMatrix_smul]
      exact LieSubalgebra.smul_mem _ a h
    | comm _ _ h₁ h₂ =>
      rw [asMatrix_cbr]
      exact LieSubalgebra.lie_mem _ h₁ h₂
  · intro h
    change CLie P (fromMatrix (asMatrix A))
    refine LieSubalgebra.lieSpan_induction ℝ
      (p := fun X _ => CLie P (fromMatrix X)) ?_ ?_ ?_ ?_ ?_ h
    · rintro _ ⟨Z,hZ,rfl⟩
      exact .base hZ
    · exact .zero
    · intro X Y _ _ hX hY
      exact .add hX hY
    · intro a X _ hX
      rw [fromMatrix_smul]
      exact .smul a hX
    · intro X Y _ _ hX hY
      rw [fromMatrix_cbr]
      exact .comm hX hY

theorem mem_lieSpan_iff (P : CM ℝ N → Prop) (A : Matrix (Fin N) (Fin N) ℂ) :
    A ∈ LieSubalgebra.lieSpan ℝ _ (asMatrix '' {X | P X}) ↔ CLie P (fromMatrix A) :=
  (lie_iff P (fromMatrix A)).symm

end OddRealSource
end

/-!
The real and complex matrix models of the two targets in odd dimension.
The complex algebra is viewed over the reals. All matrix products, adjoints,
traces and orthogonal Lie algebras on the right are those of Mathlib.
-/

noncomputable section
namespace OddRealTarget
open OddScalar Matrix
variable {m : ℕ}

abbrev RMat (m : ℕ) := Matrix (Fin m) (Fin m) ℝ
abbrev CMat (m : ℕ) := Matrix (Fin m) (Fin m) ℂ

def realM (X : MatrixK ℝ m) : RMat m := Matrix.of X
def realPair (Z : PairK ℝ m) := (realM Z.1, realM Z.2)
def complexM (Z : PairK ℝ m) : CMat m := Matrix.of fun i j => ⟨Z.1 i j, Z.2 i j⟩
def parts (A : CMat m) : PairK ℝ m := (fun i j => (A i j).re, fun i j => (A i j).im)

theorem parts_complexM (Z : PairK ℝ m) : parts (complexM Z) = Z := rfl
theorem complexM_parts (A : CMat m) : complexM (parts A) = A := rfl

theorem complexM_add (X Y : PairK ℝ m) :
    complexM (addP X Y) = complexM X + complexM Y := rfl

theorem complexM_smul (t : ℝ) (X : PairK ℝ m) :
    complexM (mulP t X) = t • complexM X := by
  ext i j; apply Complex.ext <;> simp only [complexM, mulP, scale, Matrix.of_apply, Matrix.smul_apply, Complex.smul_re, Complex.smul_im, smul_eq_mul]

private theorem total_range (m : ℕ) (f : ℕ → ℝ) :
    total m f = ∑ k ∈ Finset.range m, f k := by
  induction m with
  | zero => simp [total]
  | succ k ih => rw [total, ih, Finset.sum_range_succ]

theorem total_fin (f : Fin m → ℝ) :
    total m (fun k => if h : k < m then f ⟨k,h⟩ else 0) = ∑ k, f k := by
  rw [total_range, Finset.sum_range]
  simp

theorem realBracket (A B : MatrixK ℝ m) :
    realM (bracket A B) = realM A * realM B - realM B * realM A := by
  ext i j
  simp only [realM, Matrix.of_apply, bracket, Matrix.sub_apply, Matrix.mul_apply]
  rw [← Finset.sum_sub_distrib]
  exact total_fin (fun k => A i k * B k j - B i k * A k j)

theorem realPair_bracket (X Y : PairK ℝ m) :
    realPair (targetBracket true X Y) =
      (realM X.1 * realM Y.1 - realM Y.1 * realM X.1,
       realM X.2 * realM Y.2 - realM Y.2 * realM X.2) :=
  Prod.ext (realBracket _ _) (realBracket _ _)

theorem real_skew (A : MatrixK ℝ m) :
    isSkewK A ↔ realM A ∈ LieAlgebra.Orthogonal.so (Fin m) ℝ := by
  rw [LieAlgebra.Orthogonal.mem_so]
  exact ⟨fun h => Matrix.ext h, fun h i j => congrArg (fun M => M i j) h⟩

theorem split_iff (Z : PairK ℝ m) :
    targetCond true Z ↔
      realM Z.1 ∈ LieAlgebra.Orthogonal.so (Fin m) ℝ ∧
      realM Z.2 ∈ LieAlgebra.Orthogonal.so (Fin m) ℝ :=
  and_congr (real_skew _) (real_skew _)

theorem bracket_entry (X Y : MatrixK ℝ m) (i j : Fin m) :
    bracket X Y i j = ∑ k, (X i k * Y k j - Y i k * X k j) :=
  total_fin (fun k => X i k * Y k j - Y i k * X k j)

theorem complexM_bracket (X Y : PairK ℝ m) :
    complexM (targetBracket false X Y) =
      complexM X * complexM Y - complexM Y * complexM X := by
  ext i j; apply Complex.ext <;> simp only [complexM, Matrix.of_apply, targetBracket, Bool.false_eq_true,
    ite_false, diff, plus, scale, bracket_entry, Matrix.sub_apply, Matrix.mul_apply,
    Complex.sub_re, Complex.sub_im, Complex.re_sum, Complex.im_sum,
    Complex.mul_re, Complex.mul_im, neg_one_mul, ← sub_eq_add_neg,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib] <;>
    apply Finset.sum_congr rfl <;> intros <;> ring

theorem su_iff (Z : PairK ℝ m) :
    targetCond false Z ↔ (complexM Z)ᴴ = -complexM Z ∧ Matrix.trace (complexM Z) = 0 := by
  change (isSkewK Z.1 ∧ isSymK Z.2 ∧ traceK Z.2 = 0) ↔ _
  have hi : (Matrix.trace (complexM Z)).im = traceK Z.2 := by
    rw [Matrix.trace, Complex.im_sum]
    exact (total_fin (fun k => Z.2 k k)).symm
  constructor
  · rintro ⟨h, d, tr⟩
    constructor
    · ext i j; apply Complex.ext
      · exact h i j
      · exact congrArg Neg.neg (d i j)
    · apply Complex.ext
      · rw [Matrix.trace, Complex.re_sum]
        apply Finset.sum_eq_zero
        intro i _
        change Z.1 i i = 0
        have hdiag := h i i
        grind
      · exact hi.trans tr
  · rintro ⟨h, tr⟩
    refine ⟨fun i j => ?_, fun i j => ?_, hi.symm.trans (congrArg Complex.im tr)⟩
    · exact congrArg (fun M => (M i j).re) h
    · exact neg_injective (congrArg (fun M => (M i j).im) h)

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The compact special unitary Lie algebra, as a real matrix Lie subalgebra. -/
def su (m : ℕ) : LieSubalgebra ℝ (CMat m) where
  carrier := {A | Aᴴ = -A ∧ Matrix.trace A = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro A B ⟨ha,ta⟩ ⟨hb,tb⟩
    change (A + B)ᴴ = -(A + B) ∧ Matrix.trace (A + B) = 0
    rw [Matrix.conjTranspose_add, ha, hb, Matrix.trace_add, ta, tb]
    simp [add_comm]
  smul_mem' := by
    rintro t A ⟨ha,ta⟩
    change (t • A)ᴴ = -(t • A) ∧ Matrix.trace (t • A) = 0
    rw [Matrix.conjTranspose_smul, star_trivial, ha, smul_neg,
        Matrix.trace_smul, ta, smul_zero]
    exact ⟨rfl, rfl⟩
  lie_mem' := by
    rintro A B ⟨ha,_⟩ ⟨hb,_⟩
    change (A * B - B * A)ᴴ = -(A * B - B * A) ∧ Matrix.trace (A * B - B * A) = 0
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        ha, hb, Matrix.trace_sub, Matrix.trace_mul_comm A B, sub_self]
    simp

theorem mem_su (A : CMat m) : A ∈ su m ↔ Aᴴ = -A ∧ Matrix.trace A = 0 := Iff.rfl

theorem realPair_smul (t : ℝ) (X : PairK ℝ m) :
    realPair (mulP t X) = t • realPair X := rfl


end OddRealTarget
end

noncomputable section
namespace OddCl
open OddRealSource OddRealTarget OddScalar OddFinal OddPhaseData OddTransport CliffordOdd
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ}

/-- The original 2n generators in the ordered word basis of Cl(n,0).
    Label false selects the left action, true the right action.
    Indices 0,...,2^n-3 represent masks 1,...,2^n-2, so the scalar
    and volume words are removed on both rows and columns. -/
def generator (n : ℕ) (g : Bool × Fin n) : CMat (N n) :=
  Matrix.of fun y x => Complex.I * (OddPhase.entry n g.2.val g.1 (y.val+1) (x.val+1) : ℂ)

/-- The real Lie subalgebra generated inside the complex matrix algebra. -/
def gCl (n : ℕ) := LieSubalgebra.lieSpan ℝ _ (Set.range (generator n))

theorem generator_eq (n : ℕ) (g : Bool × Fin n) :
    generator n g = asMatrix (original ℝ n g.2.val g.1) := by
  ext i j
  apply Complex.ext <;> simp [generator,asMatrix,original,zcast,Complex.mul_re,Complex.mul_im]

theorem generators_eq (n : ℕ) :
    Set.range (generator n) = asMatrix '' {X | inputs ℝ n X} := by
  ext X
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨_,⟨g.2.val,g.2.isLt,g.1,rfl⟩,(generator_eq n g).symm⟩
  · rintro ⟨A,⟨j,hj,b,rfl⟩,rfl⟩
    exact ⟨(b,⟨j,hj⟩),generator_eq n _⟩

theorem mem_gCl (A : CMat (N n)) :
    A ∈ gCl n ↔ generated ℝ n (fromMatrix A) := by
  rw [gCl,generators_eq,mem_lieSpan_iff]

abbrev soR (m : ℕ) := LieAlgebra.Orthogonal.so (Fin m) ℝ
abbrev Split (m : ℕ) := ↥(soR m) × ↥(soR m)

def out (hn : 3 ≤ n) (s : Bool) (x : gCl n) :=
  readout hn s (fromMatrix x.val)

private theorem half_ok : (1 / 2 : ℝ) * 2 = 1 := one_div_mul_cancel two_ne_zero

private theorem certificate (hn : 3 ≤ n) (ho : n%2 = 1)
    {s : Bool} (hs : s = decide (n%4 = 3)) :
    (∀ x : gCl n, targetCond s (out hn s x)) ∧
    (∀ Z, targetCond s Z → ∃ x : gCl n, out hn s x = Z) ∧
    Function.Injective (out hn s) ∧
    (∀ x y : gCl n, out hn s ⁅x,y⁆ = targetBracket s (out hn s x) (out hn s y)) := by
  have mem (x : gCl n) := (mem_gCl x.val).mp x.property
  obtain ⟨into,ontoF,inj,_,_,br⟩ := theorem1_odd (1/2 : ℝ) half_ok hn ho hs
  refine ⟨fun x => into _ (mem x),?_,?_,?_⟩
  · intro Z hZ
    obtain ⟨A,hA,h⟩ := ontoF Z hZ
    exact ⟨⟨asMatrix A, (mem_gCl _).mpr hA⟩,h⟩
  · intro x y he
    exact Subtype.ext (congrArg asMatrix (inj _ _ (mem x) (mem y) he))
  · intro x y
    change readout hn s (fromMatrix ⁅x.val,y.val⁆) = _
    rw [fromMatrix_cbr]
    exact br _ _ (mem x) (mem y)

private theorem out_add (hn : 3 ≤ n) (s : Bool) (x y : gCl n) :
    out hn s (x+y) = addP (out hn s x) (out hn s y) := by
  change readout hn s (fromMatrix (x.val+y.val)) = _
  rw [fromMatrix_add,readout_add]; rfl

private theorem out_smul (hn : 3 ≤ n) (s : Bool) (t : ℝ) (x : gCl n) :
    out hn s (t • x) = mulP t (out hn s x) := by
  change readout hn s (fromMatrix (t • x.val)) = _
  rw [fromMatrix_smul,readout_smul]; rfl

private theorem splitFlag (h3 : n%4 = 3) : true = decide (n%4 = 3) := by simp [h3]
private theorem suFlag (h1 : n%4 = 1) : false = decide (n%4 = 3) := by simp [h1]

private theorem splitMem (hn : 3 ≤ n) (h3 : n%4 = 3) (x : gCl n) :
    realM (out hn true x).1 ∈ soR (pairCount n) ∧
    realM (out hn true x).2 ∈ soR (pairCount n) :=
  (split_iff _).mp ((certificate hn (by omega) (splitFlag h3)).1 x)

def splitHom (hn : 3 ≤ n) (h3 : n%4 = 3) :
    gCl n →ₗ⁅ℝ⁆ Split (pairCount n) where
  toFun x := (⟨_,(splitMem hn h3 x).1⟩,⟨_,(splitMem hn h3 x).2⟩)
  map_add' x y := by
    apply Prod.ext <;> apply Subtype.ext
    · change realM (out hn true (x+y)).1 = _
      rw [out_add]; rfl
    · change realM (out hn true (x+y)).2 = _
      rw [out_add]; rfl
  map_smul' t x := by
    apply Prod.ext <;> apply Subtype.ext
    · change realM (out hn true (t • x)).1 = _
      rw [out_smul]; rfl
    · change realM (out hn true (t • x)).2 = _
      rw [out_smul]; rfl
  map_lie' {x y} := by
    have e := (certificate hn (by omega) (splitFlag h3)).2.2.2 x y
    have eq := (congrArg realPair e).trans (realPair_bracket _ _)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst eq)) (Subtype.ext (congrArg Prod.snd eq))

theorem split_bijective (hn : 3 ≤ n) (h3 : n%4 = 3) :
    Function.Bijective (splitHom hn h3) := by
  obtain ⟨_,ontoF,inj,_⟩ := certificate hn (by omega) (splitFlag h3)
  constructor
  · intro x y he
    apply inj
    have e : realPair (out hn true x) = realPair (out hn true y) :=
      congrArg (fun z : Split (pairCount n) => (z.1.val,z.2.val)) he
    exact e
  · intro z
    let Z : PairK ℝ (pairCount n) := (z.1.val,z.2.val)
    have hz : targetCond true Z := (split_iff Z).mpr ⟨z.1.property,z.2.property⟩
    obtain ⟨x,hx⟩ := ontoF Z hz
    exact ⟨x,Prod.ext (Subtype.ext (congrArg (fun p : PairK ℝ (pairCount n) => realM p.1) hx))
      (Subtype.ext (congrArg (fun p : PairK ℝ (pairCount n) => realM p.2) hx))⟩

private theorem suMem (hn : 3 ≤ n) (h1 : n%4 = 1) (x : gCl n) :
    complexM (out hn false x) ∈ su (pairCount n) :=
  (su_iff _).mp ((certificate hn (by omega) (suFlag h1)).1 x)

def suHom (hn : 3 ≤ n) (h1 : n%4 = 1) :
    gCl n →ₗ⁅ℝ⁆ su (pairCount n) where
  toFun x := ⟨_,suMem hn h1 x⟩
  map_add' x y := Subtype.ext ((congrArg complexM (out_add hn false x y)).trans (complexM_add _ _))
  map_smul' t x := Subtype.ext ((congrArg complexM (out_smul hn false t x)).trans (complexM_smul _ _))
  map_lie' {x y} := by
    have e := (certificate hn (by omega) (suFlag h1)).2.2.2 x y
    exact Subtype.ext ((congrArg complexM e).trans (complexM_bracket _ _))

theorem su_bijective (hn : 3 ≤ n) (h1 : n%4 = 1) :
    Function.Bijective (suHom hn h1) := by
  obtain ⟨_,ontoF,inj,_⟩ := certificate hn (by omega) (suFlag h1)
  constructor
  · intro x y he
    exact inj (congrArg (fun z : su (pairCount n) => parts z.val) he)
  · intro z
    have hz : targetCond false (parts z.val) := (su_iff _).mpr z.property
    obtain ⟨x,hx⟩ := ontoF _ hz
    exact ⟨x,Subtype.ext (congrArg complexM hx)⟩

/-- Theorem 1 for n = 3 mod 4, including n = 3. -/
def splitEquiv (hn : 3 ≤ n) (h3 : n%4 = 3) :
    gCl n ≃ₗ⁅ℝ⁆ (↥(soR (pairCount n)) × ↥(soR (pairCount n))) :=
  LieEquiv.ofBijective _ (split_bijective hn h3)

/-- Theorem 1 for n = 1 mod 4, starting at n = 5. -/
def suEquiv (hn : 3 ≤ n) (h1 : n%4 = 1) :
    gCl n ≃ₗ⁅ℝ⁆ su (pairCount n) :=
  LieEquiv.ofBijective _ (su_bijective hn h1)

theorem theorem1_odd_real (hn : 3 ≤ n) (ho : n%2 = 1) :
    (n%4 = 3 ∧ Nonempty (gCl n ≃ₗ⁅ℝ⁆ Split (pairCount n))) ∨
    (n%4 = 1 ∧ Nonempty (gCl n ≃ₗ⁅ℝ⁆ su (pairCount n))) := by
  rcases (by omega : n%4 = 3 ∨ n%4 = 1) with h | h
  · exact Or.inl ⟨h,⟨splitEquiv hn h⟩⟩
  · exact Or.inr ⟨h,⟨suEquiv hn h⟩⟩

example : gCl 3 ≃ₗ⁅ℝ⁆ (↥(soR 3) × ↥(soR 3)) := splitEquiv (by decide) (by decide)
example : gCl 5 ≃ₗ⁅ℝ⁆ su 15 := suEquiv (by decide) (by decide)

#print axioms splitEquiv
#print axioms suEquiv
#print axioms theorem1_odd_real
end OddCl
end
