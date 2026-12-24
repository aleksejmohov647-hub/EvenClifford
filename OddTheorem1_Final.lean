import OddTargetCharacterization

/-!
Theorem 1 for odd n ≥ 3 in ordered word coordinates, without Mathlib.
Entry points: OddFinal.original, OddFinal.full_transport, OddFinal.theorem1_odd.
K may be any commutative ring with invertible 2. The companion module
Real.OddTheorem1_Real specializes to ℝ and constructs both real Lie equivalences.
The parity phase is evaluated on the retained word, independently of the sheet.
Based on the six odd-case dependencies at 80f8ccf94146339e63878de3414860531c89c65e.
Lean 4.37.1. MIT license, see LICENSE.
-/

/-!
Changing the index of a finite matrix sum along a bijection.
The proof uses the graph of the bijection and exchanges two finite sums.
-/
namespace OddReindex
open OddScalar Lean.Grind
variable {K : Type} [CommRing K] {N M : Nat}

private theorem zero_sum (n : Nat) : total n (fun _ => (0 : K)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [total, ih]; grind

private theorem sum_add (m : Nat) (f g : Nat → K) :
    total m (fun i => f i + g i) = total m f + total m g := by
  induction m with
  | zero => simp only [total]; grind
  | succ k ih => simp only [total, ih]; grind

private theorem sum_flip (n m : Nat) (f : Nat → Nat → K) :
    total n (fun i => total m (f i)) =
    total m (fun j => total n (fun i => f i j)) := by
  induction n with
  | zero => simp only [total, zero_sum]
  | succ k ih =>
    simp only [total, ih]
    exact (sum_add m (fun j => total k (fun i => f i j)) (f k)).symm

private def sumF (f : Fin N → K) : K :=
  total N (fun i => if h : i < N then f ⟨i,h⟩ else 0)

private theorem sumF_flip (f : Fin N → Fin M → K) :
    sumF (fun i => sumF (f i)) = sumF (fun j => sumF (fun i => f i j)) := by
  let g (i j : Nat) := if hi : i < N then
    (if hj : j < M then f ⟨i,hi⟩ ⟨j,hj⟩ else 0) else 0
  have left : sumF (fun i => sumF (f i)) = total N (fun i => total M (g i)) := by
    unfold sumF
    congr 1
    funext i
    by_cases h : i < N
    · simp only [g, dite_eq_left h]
    · simp only [g, dite_eq_right h, zero_sum]
  rw [left, sum_flip]
  unfold sumF
  congr 1
  funext j
  by_cases hj : j < M
  · simp only [g, dite_eq_left hj]
  · have hz : (fun i => g i j) = fun _ => 0 := by
      funext i
      by_cases hi : i < N <;> simp [g, hi, hj]
    rw [hz, zero_sum, dite_eq_right hj]

private theorem delta_sum (i : Fin N) (v : K) :
    sumF (fun j => if j = i then v else 0) = v := by
  have hs : ∀ k, k ≤ N →
      total k (fun j => if h : j < N then (if (⟨j,h⟩ : Fin N) = i then v else 0) else 0) =
      if i.val < k then v else 0 := by
    intro k
    induction k with
    | zero => intro _; simp [total]
    | succ k ih =>
      intro hk
      have h : k < N := by omega
      rw [total, ih (by omega), dite_eq_left h]
      by_cases he : k = i.val
      · have he' : (⟨k,h⟩ : Fin N) = i := Fin.ext he
        rw [ite_eq_left he', ite_eq_right (by omega : ¬ i.val < k), ite_eq_left (by omega : i.val < k + 1)]
        grind
      · have he' : (⟨k,h⟩ : Fin N) ≠ i := fun e => he (congrArg Fin.val e)
        rw [ite_eq_right he']
        split <;> split <;> first | omega | grind
  unfold sumF
  rw [hs N (Nat.le_refl N), ite_eq_left i.isLt]

/-- Reindex the sum used in matrix multiplication without requiring the two
index bounds to be definitionally equal. -/
theorem reindex_total (p : Fin M → Fin N) (q : Fin N → Fin M)
    (hp : ∀ i, q (p i) = i) (hq : ∀ i, p (q i) = i) (f : Fin N → K) :
    total N (fun k => if h : k < N then f ⟨k,h⟩ else 0) =
    total M (fun k => if h : k < M then f (p ⟨k,h⟩) else 0) := by
  let g (i : Fin N) (j : Fin M) := if j = q i then f i else 0
  have hleft : (fun i => sumF (g i)) = f :=
    funext fun i => delta_sum (q i) (f i)
  have hright : (fun j => sumF (fun i => g i j)) = fun j => f (p j) := by
    funext j
    have hg : (fun i => g i j) = fun i => if i = p j then f (p j) else 0 := by
      funext i
      by_cases h : i = p j
      · subst i; simp [g, hp]
      · have hne : j ≠ q i := fun he => h (by rw [he, hq])
        simp [g, h, hne]
    rw [hg, delta_sum]
  have hs := sumF_flip g
  rw [hleft, hright] at hs
  exact hs

end OddReindex

/-!
The monomial basis change for compressed Clifford multiplication.
An input index x represents the retained word x+1. A paired index represents
a sheet and a row. Its phase is the parity phase of the word times the
sheet sign used by OddTransfer.paired.
-/
namespace OddPhaseData
open CliffordOdd OddMasks OddTransfer

abbrev N (n : Nat) := 2 ^ n - 2
abbrev M (n : Nat) := pairCount n + pairCount n

private def unslot {m : Nat} (i : Fin (m+m)) : Bool × Fin m :=
  if h : i.val < m then (false, ⟨i.val, h⟩)
  else (true, ⟨i.val-m, by omega⟩)

private theorem unslot_slot {m : Nat} (a : Bool) (r : Fin m) :
    unslot (slot a r) = (a, r) := by
  have hr : ¬m + r.val < m := by omega
  cases a <;> simp [unslot, slot, hr]

/-- Row permutation from the paired basis to the retained-word basis. -/
def p {n : Nat} (hn : 3 ≤ n) (i : Fin (M n)) : Fin (N n) :=
  let z := unslot i
  ⟨word (n-1) z.1 z.2 - 1, by
    have h := bounds (n-1) z.1 z.2
    rw [show n-1+1 = n by omega] at h
    unfold N
    omega⟩

theorem p_slot {n : Nat} (hn : 3 ≤ n) (a : Bool) (r : Fin (pairCount n)) :
    (p hn (slot a r)).val + 1 = word (n-1) a r := by
  simp only [p, unslot_slot]
  have h := bounds (n-1) a r
  omega

private theorem dim {n : Nat} (hn : 3 ≤ n) : N n = M n := by
  have h : 2^n = 2^(n-1)*2 := by rw [← Nat.pow_succ, show (n-1).succ = n by omega]
  unfold N M pairCount
  have hp : 1 ≤ 2 ^ (n-1) := Nat.one_le_two_pow
  omega

/-- A zero-based word index is reflected in the second sheet. -/
def q {n : Nat} (hn : 3 ≤ n) (x : Fin (N n)) : Fin (M n) :=
  if h : x.val < pairCount n then slot false ⟨x.val,h⟩
  else slot true ⟨N n - 1 - x.val, by
    have hd := dim hn
    unfold M at hd
    omega⟩

theorem pq {n : Nat} (hn : 3 ≤ n) (x : Fin (N n)) : p hn (q hn x) = x := by
  apply Fin.ext
  suffices (p hn (q hn x)).val + 1 = x.val + 1 by omega
  unfold q
  split
  · rw [p_slot]; rfl
  · rw [p_slot]
    erw [word_true, show n-1+1 = n by omega]
    have hx := x.isLt
    dsimp only [N] at hx ⊢
    omega

private theorem p_injective {n : Nat} (hn : 3 ≤ n) {i k : Fin (M n)}
    (h : p hn i = p hn k) : i = k := by
  obtain ⟨a,r,rfl⟩ := slots i
  obtain ⟨b,c,rfl⟩ := slots k
  have he : word (n-1) a r = word (n-1) b c := by rw [← p_slot hn, ← p_slot hn, h]
  obtain ⟨rfl,rfl⟩ := word_injective he
  rfl

theorem qp {n : Nat} (hn : 3 ≤ n) (i : Fin (M n)) : q hn (p hn i) = i :=
  p_injective hn (pq hn (p hn i))

private def timesSign (s : Int) (z : Int × Int) : Int × Int := (s*z.1, s*z.2)

/-- The signed unit multiplying row i. -/
def u (n : Nat) (i : Fin (M n)) : Int × Int :=
  let z := unslot i
  timesSign (weight (n-1) z.1 z.2) (OddPhase.phase n (word (n-1) z.1 z.2))

private theorem u_slot (n : Nat) (a : Bool) (r : Fin (pairCount n)) :
    u n (slot a r) = timesSign (weight (n-1) a r) (OddPhase.phase n (word (n-1) a r)) := by
  simp only [u, unslot_slot]

theorem unit (n : Nat) (i : Fin (M n)) :
    OddPhase.mul (u n i) (OddPhase.conj (u n i)) = (1,0) := by
  obtain ⟨a,r,rfl⟩ := slots i
  rw [u_slot]
  unfold OddPhase.phase
  split <;> simp [OddPhase.mul, OddPhase.conj, timesSign, Int.mul_neg] <;> exact weight_sq (n-1) a r

private theorem phase_mul (x y : Int × Int) (s t e : Int) :
    OddPhase.mul (OddPhase.mul (timesSign s x) (0, e)) (OddPhase.conj (timesSign t y)) =
      timesSign (s*t) (OddPhase.mul (OddPhase.mul x (OddPhase.mul (0,1) (e,0))) (OddPhase.conj y)) := by
  apply Prod.ext <;> simp only [OddPhase.mul, OddPhase.conj, timesSign] <;> grind

/-- The basis change of either i times compressed multiplication agrees
    entry by entry with the matrix used in the block generation theorem. -/
theorem entry {n : Nat} (hn : 3 ≤ n) (j : Nat) (side a b : Bool) (r c : Fin (pairCount n)) :
    let i := slot a r
    let k := slot b c
    OddPhase.mul (OddPhase.mul (u n i)
      (0, OddPhase.entry n j side ((p hn i).val+1) ((p hn k).val+1)))
      (OddPhase.conj (u n k)) = paired (n-1) j side a b r c := by
  dsimp only
  rw [u_slot, u_slot, p_slot, p_slot, phase_mul]
  unfold paired
  rw [show n-1+1 = n by omega]
  rfl

end OddPhaseData

/-!
Matrices over K[i], i² = -1, stored as pairs of K entries.
The bracket uses ordinary matrix multiplication. Scalars act diagonally.
-/
namespace OddTransport
open OddScalar Lean.Grind
attribute [local instance] Ring.intCast
variable {K : Type} [CommRing K] {N M : Nat}
abbrev CM (K : Type) (N : Nat) := Fin N → Fin N → K × K

def za (z w : K × K) : K × K := (z.1+w.1,z.2+w.2)
def zs (z w : K × K) : K × K := (z.1-w.1,z.2-w.2)
def zm (z w : K × K) : K × K := (z.1*w.1-z.2*w.2,z.1*w.2+z.2*w.1)
def zc (z : K × K) : K × K := (z.1,-z.2)
def zk (a : K) (z : K × K) : K × K := (a*z.1,a*z.2)
def zcast (K : Type) [CommRing K] (z : Int × Int) : K × K :=
  (Int.cast z.1, Int.cast z.2)
def zsum (f : Fin N → K × K) : K × K :=
  (total N (fun k => if h : k < N then (f ⟨k,h⟩).1 else 0),
   total N (fun k => if h : k < N then (f ⟨k,h⟩).2 else 0))

def cadd (A B : CM K N) : CM K N := fun i j => za (A i j) (B i j)
def cscale (a : K) (A : CM K N) : CM K N := fun i j => zk a (A i j)
def cbr (A B : CM K N) : CM K N := fun i j =>
  zsum fun k => zs (zm (A i k) (B k j)) (zm (B i k) (A k j))
def incl (A : MatrixK K N) : CM K N := fun i j => (A i j,0)

/-- Closure under K-linear combinations and the matrix commutator. -/
inductive CLie (P : CM K N → Prop) : CM K N → Prop where
 | base {A} : P A → CLie P A
 | zero : CLie P (fun _ _ => (0,0))
 | add {A B} : CLie P A → CLie P B → CLie P (cadd A B)
 | smul (a : K) {A} : CLie P A → CLie P (cscale a A)
 | comm {A B} : CLie P A → CLie P B → CLie P (cbr A B)

end OddTransport

/-!
Conjugation by a unitary monomial matrix, written entrywise. Reindexing
and the cancellation of the intermediate phase apply to each product
in the commutator. The coefficient pair represents real and imaginary parts.
-/
namespace OddTransport

open OddScalar Lean.Grind
variable {K : Type} [CommRing K] {N M : Nat}

def twist (u v z : K × K) := zm (zm u z) (zc v)

def changeBasis (p : Fin M → Fin N) (u : Fin M → K × K) (A : CM K N) : CM K M :=
  fun i j => twist (u i) (u j) (A (p i) (p j))

theorem change_add (p : Fin M → Fin N) (u : Fin M → K × K) (A B : CM K N) :
    changeBasis p u (cadd A B) = cadd (changeBasis p u A) (changeBasis p u B) := by
  funext i j
  apply Prod.ext <;> simp only [changeBasis, twist, cadd, za, zm, zc] <;> grind

theorem change_scale (p : Fin M → Fin N) (u : Fin M → K × K) (a : K) (A : CM K N) :
    changeBasis p u (cscale a A) = cscale a (changeBasis p u A) := by
  funext i j
  apply Prod.ext <;> simp only [changeBasis, twist, cscale, zk, zm, zc] <;> grind

theorem change_zero (p : Fin M → Fin N) (u : Fin M → K × K) :
    changeBasis p u (fun _ _ => (0,0)) = fun _ _ => (0,0) := by
  funext i j
  apply Prod.ext <;> simp only [changeBasis, twist, zm, zc] <;> grind

private theorem mul_assoc_z (x y z : K × K) : zm (zm x y) z = zm x (zm y z) := by
  apply Prod.ext <;> simp only [zm] <;> grind

private theorem mul_comm_z (x y : K × K) : zm x y = zm y x := by
  apply Prod.ext <;> simp only [zm] <;> grind

private theorem mul_one_z (x : K × K) : zm x (1,0) = x := by
  apply Prod.ext <;> simp only [zm] <;> grind

private theorem one_mul_z (x : K × K) : zm (1,0) x = x := by
  rw [mul_comm_z, mul_one_z]

private theorem inverse_twist (u v z : K × K)
    (hu : zm u (zc u) = (1,0)) (hv : zm v (zc v) = (1,0)) :
    zm (zc u) (zm (twist u v z) v) = z := by
  unfold twist
  rw [mul_assoc_z (zm u z) (zc v) v, mul_comm_z (zc v) v, hv, mul_one_z,
      ← mul_assoc_z, mul_comm_z (zc u) u, hu, one_mul_z]

theorem change_inj (p : Fin M → Fin N) (q : Fin N → Fin M) (hq : ∀ i, p (q i) = i)
    (u : Fin M → K × K) (hu : ∀ i, zm (u i) (zc (u i)) = (1,0))
    {A B : CM K N} (h : changeBasis p u A = changeBasis p u B) : A = B := by
  funext i j
  have he := congrFun (congrFun h (q i)) (q j)
  simp only [changeBasis, hq] at he
  rw [← inverse_twist _ _ (A i j) (hu (q i)) (hu (q j)), he,
      inverse_twist _ _ _ (hu (q i)) (hu (q j))]

private theorem twist_mul (u v w x y : K × K)
    (hw : zm w (zc w) = (1,0)) :
    twist u v (zm x y) = zm (twist u w x) (twist w v y) := by
  unfold twist
  rw [← mul_assoc_z (zm (zm u x) (zc w)) (zm w y) (zc v),
      mul_assoc_z (zm u x) (zc w) (zm w y), ← mul_assoc_z (zc w) w y,
      mul_comm_z (zc w) w, hw, one_mul_z, mul_assoc_z u x y]

private theorem twist_sub (u v x y : K × K) :
    twist u v (zs x y) = zs (twist u v x) (twist u v y) := by
  apply Prod.ext <;> simp only [twist, zs, zm, zc] <;> grind

private theorem twist_add (u v x y : K × K) :
    twist u v (za x y) = za (twist u v x) (twist u v y) := by
  apply Prod.ext <;> simp only [twist, za, zm, zc] <;> grind

private def partialSum (k : Nat) (f : Fin N → K × K) : K × K :=
  (total k (fun i => if h : i < N then (f ⟨i,h⟩).1 else 0),
   total k (fun i => if h : i < N then (f ⟨i,h⟩).2 else 0))

private theorem partialSum_step (k : Nat) (hk : k < N) (f : Fin N → K × K) :
    partialSum (k+1) f = za (partialSum k f) (f ⟨k,hk⟩) := by
  simp only [partialSum, total, za, dite_eq_left hk]

private theorem twist_sum (u v : K × K) (f : Fin N → K × K) :
    twist u v (zsum f) = zsum (fun i => twist u v (f i)) := by
  have h : ∀ k, k ≤ N →
      twist u v (partialSum k f) = partialSum k (fun i => twist u v (f i)) := by
    intro k
    induction k with
    | zero =>
      intro _
      apply Prod.ext <;> simp only [partialSum, total, twist, zm, zc] <;> grind
    | succ k ih =>
      intro hk
      rw [partialSum_step k hk, partialSum_step k hk, twist_add, ih (by omega)]
  exact h N (Nat.le_refl N)

private theorem sum_reindex (p : Fin M → Fin N) (q : Fin N → Fin M)
    (hp : ∀ i, q (p i) = i) (hq : ∀ i, p (q i) = i) (f : Fin N → K × K) :
    zsum f = zsum (fun i => f (p i)) :=
  Prod.ext (OddReindex.reindex_total p q hp hq (fun i => (f i).1))
    (OddReindex.reindex_total p q hp hq (fun i => (f i).2))

theorem change_br (p : Fin M → Fin N) (q : Fin N → Fin M)
    (hp : ∀ i, q (p i) = i) (hq : ∀ i, p (q i) = i)
    (u : Fin M → K × K) (hu : ∀ i, zm (u i) (zc (u i)) = (1,0)) (A B : CM K N) :
    changeBasis p u (cbr A B) = cbr (changeBasis p u A) (changeBasis p u B) := by
  funext i j
  unfold changeBasis cbr
  rw [sum_reindex p q hp hq, twist_sum]
  congr 1
  funext k
  rw [twist_sub, twist_mul _ _ _ _ _ (hu k), twist_mul _ _ _ _ _ (hu k)]

end OddTransport

namespace OddTransport
open OddScalar Lean.Grind
attribute [local instance] Ring.intCast
variable {K : Type} [CommRing K] {N M : Nat}

theorem incl_add (A B : MatrixK K N) :
    incl (plus A B) = cadd (incl A) (incl B) := by
  funext i j; apply Prod.ext <;> simp only [incl,plus,cadd,za] <;> grind

theorem incl_scale (a : K) (A : MatrixK K N) :
    incl (scale a A) = cscale a (incl A) := by
  funext i j; apply Prod.ext <;> simp only [incl,scale,cscale,zk] <;> grind

theorem incl_bracket (A B : MatrixK K N) :
    incl (bracket A B) = cbr (incl A) (incl B) := by
  have ht (d : Nat) (f : Nat → K) (h : ∀ i, f i = 0) : total d f = 0 := by
    induction d with
    | zero => rfl
    | succ k ih => rw [total,ih,h]; grind
  funext i j
  apply Prod.ext
  · simp only [incl,bracket,cbr,zsum,zs,zm]
    congr 1; funext k; split <;> grind
  · simp only [incl,cbr,zsum,zs,zm]
    symm; apply ht; intro k; split <;> grind

theorem cast_mul (z w : Int × Int) :
    zcast K (OddPhase.mul z w) = zm (zcast K z) (zcast K w) := by
  apply Prod.ext <;> simp only [zcast,OddPhase.mul,zm] <;> grind

theorem cast_conj (z : Int × Int) :
    zcast K (OddPhase.conj z) = zc (zcast K z) := by
  apply Prod.ext <;> simp only [zcast,OddPhase.conj,zc] <;> grind

theorem cast_unit (n : Nat) (i : Fin (OddPhaseData.M n)) :
    zm (zcast K (OddPhaseData.u n i)) (zc (zcast K (OddPhaseData.u n i))) = (1,0) := by
  rw [← cast_conj,← cast_mul,OddPhaseData.unit]
  apply Prod.ext <;> simp only [zcast] <;> grind

/-- Simultaneous transport of the two generated Lie algebras. -/
theorem closure_transport (T : CM K N → CM K M)
    (P : CM K N → Prop) (Q : MatrixK K M → Prop)
    (hz : T (fun _ _ => (0,0)) = fun _ _ => (0,0))
    (ha : ∀ A B, T (cadd A B) = cadd (T A) (T B))
    (hs : ∀ k A, T (cscale k A) = cscale k (T A))
    (hb : ∀ A B, T (cbr A B) = cbr (T A) (T B))
    (forward : ∀ A, P A → ∃ B, Q B ∧ T A = incl B)
    (backward : ∀ B, Q B → ∃ A, P A ∧ T A = incl B) :
    (∀ A, CLie P A → ∃ B, Lie Q B ∧ T A = incl B) ∧
    (∀ B, Lie Q B → ∃ A, CLie P A ∧ T A = incl B) := by
  constructor
  · intro X h
    induction h with
    | base h =>
      obtain ⟨B,hB,e⟩ := forward _ h
      exact ⟨_,.base hB,e⟩
    | zero => exact ⟨_,.zero,hz⟩
    | add _ _ h1 h2 =>
      obtain ⟨B,hB,eB⟩ := h1
      obtain ⟨C,hC,eC⟩ := h2
      exact ⟨_,.add hB hC,by rw [ha,eB,eC,incl_add]⟩
    | smul k _ h =>
      obtain ⟨B,hB,e⟩ := h
      exact ⟨_,.smul k hB,by rw [hs,e,incl_scale]⟩
    | comm _ _ h1 h2 =>
      obtain ⟨B,hB,eB⟩ := h1
      obtain ⟨C,hC,eC⟩ := h2
      exact ⟨_,.comm hB hC,by rw [hb,eB,eC,incl_bracket]⟩
  · intro X h
    induction h with
    | base h =>
      obtain ⟨B,hB,e⟩ := backward _ h
      exact ⟨_,.base hB,e⟩
    | zero => exact ⟨_,.zero,hz⟩
    | add _ _ h1 h2 =>
      obtain ⟨B,hB,eB⟩ := h1
      obtain ⟨C,hC,eC⟩ := h2
      exact ⟨_,.add hB hC,by rw [ha,eB,eC,incl_add]⟩
    | smul k _ h =>
      obtain ⟨B,hB,e⟩ := h
      exact ⟨_,.smul k hB,by rw [hs,e,incl_scale]⟩
    | comm _ _ h1 h2 =>
      obtain ⟨B,hB,eB⟩ := h1
      obtain ⟨C,hC,eC⟩ := h2
      exact ⟨_,.comm hB hC,by rw [hb,eB,eC,incl_bracket]⟩

end OddTransport

namespace OddFinal
open OddScalar Lean.Grind OddTransport OddPhaseData OddTransfer
open CliffordOdd CliffordOddStep01 CliffordOddStep18 CliffordOddStep19 OddVolume OddConcrete
attribute [local instance] Ring.intCast
variable {K : Type} [CommRing K] {n : Nat}

/-- Indices x and y encode precisely the nonempty, nonvolume masks x+1,y+1.
    The real and imaginary parts of i times compressed multiplication.
    side = false is left and side = true is right. -/
def original (K : Type) [CommRing K] (n j : Nat) (side : Bool) : CM K (N n) :=
  fun y x => zcast K (0, OddPhase.entry n j side (y.val+1) (x.val+1))

def inputs (K : Type) [CommRing K] (n : Nat) (A : CM K (N n)) : Prop :=
  ∃ j, j < n ∧ ∃ side, A = original K n j side

abbrev generated (K : Type) [CommRing K] (n : Nat) := CLie (inputs K n)

def transform (hn : 3 ≤ n) : CM K (N n) → CM K (M n) :=
  changeBasis (p hn) (fun i => zcast K (u n i))

theorem transform_inj (hn : 3 ≤ n) {A B : CM K (N n)}
    (h : transform hn A = transform hn B) : A = B :=
  change_inj (p hn) (q hn) (pq hn) _ (cast_unit n) h

theorem generators_match (hn : 3 ≤ n) (j : Nat) (side : Bool)
    (X : BlockHD (pairCount n))
    (h : ∀ a b r c, paired (n-1) j side a b r c =
      (toFullBlock (volumeEps n) X (slot a r) (slot b c), 0)) :
    transform hn (original K n j side) = incl (embed K (volumeEps n) X) := by
  funext i k
  obtain ⟨a,r,rfl⟩ := slots i
  obtain ⟨b,c,rfl⟩ := slots k
  unfold transform changeBasis twist original
  rw [← cast_conj,← cast_mul,← cast_mul,OddPhaseData.entry hn j side a b r c]
  erw [h a b r c]
  apply Prod.ext <;> simp only [zcast,incl,embed,OddScalar.liftM] <;> grind

/-- Both directions are proved for the full Lie closure, with no bound on
    commutator length. No generators beyond the 2n inputs are assumed. -/
theorem full_transport (K : Type) [CommRing K] (hn : 3 ≤ n) (ho : n%2 = 1) :
    (∀ A, generated K n A → ∃ B, WordLie K n B ∧ transform hn A = incl B) ∧
    (∀ B, WordLie K n B → ∃ A, generated K n A ∧ transform hn A = incl B) := by
  apply closure_transport (transform hn) (inputs K n) (image K (volumeEps n) (fromWords n))
    (change_zero _ _) (change_add _ _) (change_scale _ _)
    (change_br _ (q hn) (qp hn) (pq hn) _ (cast_unit n))
  · rintro _ ⟨j,hj,b,rfl⟩
    let X := generator (n-1) j b
    have hg : fromWords n X := by
      rw [words_eq hn ho]
      exact ⟨j,by omega,b,rfl⟩
    have h : ∀ a c r t, paired (n-1) j b a c r t =
        (toFullBlock (volumeEps n) X (slot a r) (slot c t), 0) := by
      intro a c r t
      have hε : oddEps (n-1+1) = volumeEps n := by
        rw [show n-1+1 = n by omega, oddEps_eq_volumeEps ho]
      rw [← hε]
      exact paired_eq (by omega) (by omega : j < n-1+1) b a c r t
    exact ⟨_,⟨X,hg,rfl⟩,generators_match hn j b X h⟩
  · rintro _ ⟨X,⟨j,hj,b,h⟩,rfl⟩
    exact ⟨_,⟨j,hj,b,rfl⟩,generators_match hn j b X h⟩

def readout (hn : 3 ≤ n) (s : Bool) (A : CM K (N n)) : PairK K (pairCount n) :=
  coords s (fun i j => (transform hn A i j).1)

theorem readout_of_incl (hn : 3 ≤ n) (s : Bool) {A : CM K (N n)}
    {B : MatrixK K (M n)} (h : transform hn A = incl B) :
    readout hn s A = coords s B := by rw [readout,h]; rfl

theorem readout_add (hn : 3 ≤ n) (s : Bool) (A B : CM K (N n)) :
    readout hn s (cadd A B) = addP (readout hn s A) (readout hn s B) := by
  unfold readout transform
  rw [change_add,← coords_add]
  rfl

theorem readout_smul (hn : 3 ≤ n) (s : Bool) (k : K) (A : CM K (N n)) :
    readout hn s (cscale k A) = mulP k (readout hn s A) := by
  unfold readout transform
  rw [change_scale,← coords_scale]
  rfl

/-- Coordinate form of Theorem 1 in odd dimension, starting from the
    untransformed word entries. The branch flag is true exactly for
    n = 3 mod 4. In the other branch the pair stands for H + iD. -/
theorem theorem1_odd (half : K) (hh : half * 2 = 1) (hn : 3 ≤ n)
    (ho : n%2 = 1) {s : Bool} (hs : s = decide (n%4 = 3)) :
    (∀ A, generated K n A → targetCond s (readout hn s A)) ∧
    (∀ Z, targetCond s Z → ∃ A, generated K n A ∧ readout hn s A = Z) ∧
    (∀ A B, generated K n A → generated K n B →
      readout hn s A = readout hn s B → A = B) ∧
    (∀ A B : CM K (N n), readout hn s (cadd A B) = addP (readout hn s A) (readout hn s B)) ∧
    (∀ k : K, ∀ A : CM K (N n), readout hn s (cscale k A) = mulP k (readout hn s A)) ∧
    (∀ A B, generated K n A → generated K n B →
      readout hn s (cbr A B) = targetBracket s (readout hn s A) (readout hn s B)) := by
  have hc := odd_branch_certificate half hh hn ho
  rw [← hs] at hc
  obtain ⟨toT,ontoT,injT,_,_,brT⟩ := hc
  obtain ⟨fwd,bwd⟩ := full_transport K hn ho
  refine ⟨?_,?_,?_,readout_add hn s,readout_smul hn s,?_⟩
  · intro A hA
    obtain ⟨B,hB,e⟩ := fwd A hA
    rw [readout_of_incl hn s e]
    exact (target_iff_cond half hh s _).mp (toT B hB)
  · intro Z hZ
    obtain ⟨B,hB,eB⟩ := ontoT Z ((target_iff_cond half hh s Z).mpr hZ)
    obtain ⟨A,hA,e⟩ := bwd B hB
    exact ⟨A,hA,(readout_of_incl hn s e).trans eB⟩
  · intro A B hA hB h
    obtain ⟨C,hC,eC⟩ := fwd A hA
    obtain ⟨D,hD,eD⟩ := fwd B hB
    rw [readout_of_incl hn s eC, readout_of_incl hn s eD] at h
    apply transform_inj hn
    rw [eC,eD,injT C D hC hD h]
  · intro A B hA hB
    obtain ⟨C,hC,eC⟩ := fwd A hA
    obtain ⟨D,hD,eD⟩ := fwd B hB
    have e : transform hn (cbr A B) = incl (bracket C D) := by
      rw [incl_bracket,← eC,← eD]
      exact change_br (p hn) (q hn) (qp hn) (pq hn) _ (cast_unit n) A B
    rw [readout_of_incl hn s e,readout_of_incl hn s eC,readout_of_incl hn s eD]
    exact brT C D hC hD

#print axioms full_transport
#print axioms theorem1_odd
end OddFinal
