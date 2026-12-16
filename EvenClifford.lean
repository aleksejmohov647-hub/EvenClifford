import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Matrix
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NoncommRing

open scoped Matrix

namespace EvenCl

/-- Бинарное слово длины `n`, индексирующее базисные элементы `e_I` алгебры `Cl(n, 0)`. -/
abbrev Word (n : ℕ) := Fin n → Bool

/-- Знак `(-1)^k` при антикоммутировании `e_i` мимо активных битов `< i`. -/
def signBefore {n : ℕ} (w : Word n) (i : Fin n) : ℝ :=
  if ((List.finRange n).filter (fun j => j < i && w j)).length % 2 = 0 then 1 else -1

/-- Знак `(-1)^k` при антикоммутировании `e_i` мимо активных битов `> i`. -/
def signAfter {n : ℕ} (w : Word n) (i : Fin n) : ℝ :=
  if ((List.finRange n).filter (fun j => i < j && w j)).length % 2 = 0 then 1 else -1

/-- Полное действие Клиффорда генератора `e_i` (слева при `b = true`, справа при `b = false`). -/
def fullAction (n : ℕ) (b : Bool) (i : Fin n) (t s : Word n) : ℝ :=
  if t = Function.update s i (!s i) then
    if b then signBefore s i else signAfter s i
  else 0

/-- Сжатое индексное множество `Ix n` (`2^n - 2` элемента: без скаляра `0` и объёма `2^n - 1`). -/
abbrev Ix (n : ℕ) := { w : Word n // (∃ i, w i = true) ∧ (∃ i, w i = false) }

/-- Сжатое действие генератора `e_i` на `Ix n`. -/
def compAction (n : ℕ) (b : Bool) (i : Fin n) : Matrix (Ix n) (Ix n) ℝ :=
  fun t s => fullAction n b i t.1 s.1

/-- Вес Хэмминга (степень) `|w|` базисного поливектора `w`. -/
def wordGrade {n : ℕ} (w : Word n) : ℕ :=
  ((List.finRange n).filter (fun i => w i)).length

/-- Знак градуировки `(-1)^{|w|}`, переводящий симметрические генераторы в кососимметрические. -/
def gradeSign {n : ℕ} (w : Word n) : ℝ :=
  if wordGrade w % 2 = 0 then 1 else -1

/-- Ортогональная инволюция градуировки `U n = diag((-1)^{|w|})`. -/
def U (n : ℕ) : Matrix (Ix n) (Ix n) ℝ :=
  Matrix.diagonal (fun s => gradeSign s.1)

/-- Вещественная подалгебра Ли `gCl n`, порождённая сжатыми левыми и правыми умножениями. -/
def gCl (n : ℕ) : LieSubalgebra ℝ (Matrix (Ix n) (Ix n) ℝ) :=
  LieSubalgebra.lieSpan ℝ (Matrix (Ix n) (Ix n) ℝ)
    { M | ∃ (b : Bool) (i : Fin n), M = compAction n b i }

/-- Ортогональная алгебра Ли `so(α, ℝ)` кососимметрических матриц (`Aᵀ = -A`). -/
def so (α : Type*) [Fintype α] [DecidableEq α] : LieSubalgebra ℝ (Matrix α α ℝ) where
  carrier := { A | Aᵀ = -A }
  zero_mem' := by simp
  add_mem' {A B} hA hB := by
    change (A + B)ᵀ = -(A + B)
    change Aᵀ = -A at hA
    change Bᵀ = -B at hB
    rw [Matrix.transpose_add, hA, hB, neg_add]
  smul_mem' c {A} hA := by
    change (c • A)ᵀ = -(c • A)
    change Aᵀ = -A at hA
    rw [Matrix.transpose_smul, hA, smul_neg]
  lie_mem' {A B} hA hB := by
    change (A * B - B * A)ᵀ = -(A * B - B * A)
    change Aᵀ = -A at hA
    change Bᵀ = -B at hB
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hA, hB]
    simp [sub_eq_add_neg]

/-- Мощность сжатого базиса `|Ix n| = 2^n - 2` при `n ≥ 1`. -/
theorem ix_card (n : ℕ) (hn : 1 ≤ n) : Fintype.card (Ix n) = 2 ^ n - 2 := by
  let p : Word n → Prop := fun w => (∃ i, w i = true) ∧ (∃ i, w i = false)
  have hword : Fintype.card (Word n) = 2 ^ n := by simp
  have hconst : Fintype.card { w : Word n // ¬ p w } = 2 := by
    let f : Bool → { w : Word n // ¬ p w } := fun b =>
      ⟨fun _ => b, by cases b <;> simp [p]⟩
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
  have hcompl := Fintype.card_subtype_compl p
  have hle : Fintype.card { w : Word n // p w } ≤ Fintype.card (Word n) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  change Fintype.card { w : Word n // p w } = 2 ^ n - 2
  omega

/-- Инволютивность переворота бита `i` на `Word n`. -/
lemma flip_eq_iff {n : ℕ} (i : Fin n) (t s : Word n) :
    t = Function.update s i (!s i) ↔ s = Function.update t i (!t i) := by
  constructor <;> rintro rfl <;> ext j <;> by_cases h : j = i <;> simp [h]

/-- Инвариантность `signBefore` относительно переворота бита `i`. -/
lemma signBefore_update {n : ℕ} (s : Word n) (i : Fin n) :
    signBefore (Function.update s i (!s i)) i = signBefore s i := by
  unfold signBefore
  have hflt : (List.finRange n).filter (fun j => j < i && Function.update s i (!s i) j) =
              (List.finRange n).filter (fun j => j < i && s j) := by
    congr 1; ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [hflt]

/-- Инвариантность `signAfter` относительно переворота бита `i`. -/
lemma signAfter_update {n : ℕ} (s : Word n) (i : Fin n) :
    signAfter (Function.update s i (!s i)) i = signAfter s i := by
  unfold signAfter
  have hflt : (List.finRange n).filter (fun j => i < j && Function.update s i (!s i) j) =
              (List.finRange n).filter (fun j => i < j && s j) := by
    congr 1; ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [hflt]

/-- Каждый сжатый генератор `compAction n b i` симметричен над `ℝ`. -/
theorem compAction_transpose (n : ℕ) (b : Bool) (i : Fin n) :
    (compAction n b i)ᵀ = compAction n b i := by
  ext t s
  simp only [Matrix.transpose_apply, compAction, fullAction]
  by_cases h : t.1 = Function.update s.1 i (!s.1 i)
  · have h' : s.1 = Function.update t.1 i (!t.1 i) := (flip_eq_iff i t.1 s.1).mp h
    rw [if_pos h', if_pos h]
    cases b <;> simp [h', signAfter_update, signBefore_update]
  · have h' : ¬ (s.1 = Function.update t.1 i (!t.1 i)) :=
      fun hs => h ((flip_eq_iff i t.1 s.1).mpr hs)
    rw [if_neg h', if_neg h]

/-- `U n` — ортогональная инволюция: `U n * U n = 1` и `(U n)ᵀ = U n`. -/
theorem U_mul_self (n : ℕ) : U n * U n = 1 := by
  ext t s
  simp only [U, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single t]
  · by_cases h : t = s
    · subst h
      simp only [↓reduceIte]
      unfold gradeSign
      split_ifs <;> norm_num
    · simp [h]
  · intro k _ hkt
    simp [Ne.symm hkt]
  · intro ht
    exact absurd (Finset.mem_univ t) ht

theorem U_transpose (n : ℕ) : (U n)ᵀ = U n := by
  simp [U]

/-- Фильтрация списка `l` не меняется при обновлении индекса `i ∉ l`. -/
lemma filter_update_of_notMem {n : ℕ} (s : Word n) (i : Fin n) (l : List (Fin n)) (hi : i ∉ l) :
    l.filter (fun j => Function.update s i (!s i) j) = l.filter (fun j => s j) := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    rw [List.mem_cons, not_or] at hi
    have hyi : y ≠ i := Ne.symm hi.1
    simp only [List.filter_cons, Function.update_of_ne hyi, ih hi.2]

/-- Переворот бита `i` меняет степень `wordGrade` на `±1`, поэтому `gradeSign` меняет знак. -/
lemma gradeSign_update {n : ℕ} (s : Word n) (i : Fin n) :
    gradeSign (Function.update s i (!s i)) = -gradeSign s := by
  have hlen : ∀ (l : List (Fin n)), i ∈ l → l.Nodup →
      (l.filter (fun j => Function.update s i (!s i) j)).length + 1 =
      (l.filter (fun j => s j)).length ∨
      (l.filter (fun j => s j)).length + 1 =
      (l.filter (fun j => Function.update s i (!s i) j)).length := by
    intro l hmem hnodup
    induction l with
    | nil => cases hmem
    | cons x xs ih =>
      rw [List.nodup_cons] at hnodup
      rcases eq_or_ne x i with rfl | hne
      · simp only [List.filter_cons, Function.update_self]
        rw [filter_update_of_notMem s x xs hnodup.1]
        cases hsx : s x
        · right; simp [hsx]
        · left; simp [hsx]
      · have hmem_xs : i ∈ xs := by
          rw [List.mem_cons] at hmem
          rcases hmem with hxi | hxs
          · exact absurd hxi.symm hne
          · exact hxs
        rcases ih hmem_xs hnodup.2 with h1 | h2
        · left
          simp only [List.filter_cons, Function.update_of_ne hne]
          cases hsx : s x <;> simp <;> omega
        · right
          simp only [List.filter_cons, Function.update_of_ne hne]
          cases hsx : s x <;> simp <;> omega
  rcases hlen (List.finRange n) (List.mem_finRange i) (List.nodup_finRange n) with h1 | h2
  · unfold gradeSign wordGrade
    split_ifs with ha hb
    · omega
    · norm_num
    · norm_num
    · omega
  · unfold gradeSign wordGrade
    split_ifs with ha hb
    · omega
    · norm_num
    · norm_num
    · omega

/-- Поэлементная формула для сопряжения диагональной матрицей `U n`. -/
lemma conj_U_apply (n : ℕ) (M : Matrix (Ix n) (Ix n) ℝ) (t s : Ix n) :
    (U n * M * (U n)ᵀ) t s = gradeSign t.1 * M t s * gradeSign s.1 := by
  rw [U_transpose]
  simp only [U, Matrix.mul_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single s]
  · rw [Finset.sum_eq_single t]
    · simp
    · intro x _ hxt
      simp [Ne.symm hxt]
    · intro ht
      exact absurd (Finset.mem_univ t) ht
  · intro y _ hys
    simp [hys]
  · intro hs
    exact absurd (Finset.mem_univ s) hs

/-- Сопряжение матрицей `U n` переводит каждый сжатый генератор в `so(Ix n)`. -/
theorem conj_generator_mem_so (n : ℕ) (b : Bool) (i : Fin n) :
    U n * compAction n b i * (U n)ᵀ ∈ so (Ix n) := by
  change (U n * compAction n b i * (U n)ᵀ)ᵀ = -(U n * compAction n b i * (U n)ᵀ)
  ext t s
  simp only [Matrix.transpose_apply, Matrix.neg_apply, conj_U_apply]
  have hsym : compAction n b i s t = compAction n b i t s :=
    congrFun (congrFun (compAction_transpose n b i) s) t
  rw [hsym]
  dsimp [compAction, fullAction]
  by_cases h : t.1 = Function.update s.1 i (!s.1 i)
  · rw [if_pos h, h, gradeSign_update]
    ring
  · rw [if_neg h]
    ring

/-- Гомоморфизм алгебр Ли сопряжения `Y ↦ U n * Y * (U n)ᵀ`. -/
def conjHom (n : ℕ) : Matrix (Ix n) (Ix n) ℝ →ₗ⁅ℝ⁆ Matrix (Ix n) (Ix n) ℝ where
  toFun Y := U n * Y * (U n)ᵀ
  map_add' X Y := by
    rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp
  map_lie' {X Y} := by
    simp only [Ring.lie_def]
    have hU : (U n)ᵀ * U n = 1 := by rw [U_transpose]; exact U_mul_self n
    calc
      U n * (X * Y - Y * X) * (U n)ᵀ
          = (U n * X * Y - U n * Y * X) * (U n)ᵀ := by
            rw [Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = U n * X * (1 * Y) * (U n)ᵀ - U n * Y * (1 * X) * (U n)ᵀ := by
            rw [Matrix.sub_mul, Matrix.one_mul, Matrix.one_mul]
      _ = U n * X * ((U n)ᵀ * U n * Y) * (U n)ᵀ - U n * Y * ((U n)ᵀ * U n * X) * (U n)ᵀ := by
            rw [hU]
      _ = (U n * X * (U n)ᵀ) * (U n * Y * (U n)ᵀ) - (U n * Y * (U n)ᵀ) * (U n * X * (U n)ᵀ) := by
            simp only [Matrix.mul_assoc]

/-- Инволютивность сопряжения `conjHom n (conjHom n Y) = Y`. -/
theorem conjHom_involutive (n : ℕ) (Y : Matrix (Ix n) (Ix n) ℝ) :
    conjHom n (conjHom n Y) = Y := by
  dsimp [conjHom]
  rw [U_transpose]
  calc
    U n * (U n * Y * U n) * U n
        = (U n * U n) * Y * (U n * U n) := by simp only [Matrix.mul_assoc]
    _ = 1 * Y * 1 := by rw [U_mul_self n]
    _ = Y := by simp

/-- Верхняя граница: `U n * gCl(n) * U nᵀ ≤ so(Ix n)` для всех `n`. -/
theorem conj_gCl_le_so (n : ℕ) : (gCl n).map (conjHom n) ≤ so (Ix n) := by
  rw [LieSubalgebra.map_le_iff_le_comap, gCl, LieSubalgebra.lieSpan_le]
  rintro M ⟨b, i, rfl⟩
  exact conj_generator_mem_so n b i

end EvenCl

