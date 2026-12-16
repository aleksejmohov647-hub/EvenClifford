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
        · right; simp
        · left; simp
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

/-- Поэлементная формула для умножения слева на `U n` (`(-1)^{|t|}` из формулы (3) статьи). -/
lemma U_mul_apply (n : ℕ) (M : Matrix (Ix n) (Ix n) ℝ) (t s : Ix n) :
    (U n * M) t s = gradeSign t.1 * M t s := by
  simp only [U, Matrix.mul_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single t]
  · simp
  · intro x _ hxt
    simp [Ne.symm hxt]
  · intro ht
    exact absurd (Finset.mem_univ t) ht

/-- Фазовое преобразование `U n * compAction n b i` переводит каждый сжатый генератор в `so(Ix n)`. -/
theorem phase_generator_mem_so (n : ℕ) (b : Bool) (i : Fin n) :
    U n * compAction n b i ∈ so (Ix n) := by
  change (U n * compAction n b i)ᵀ = -(U n * compAction n b i)
  ext t s
  simp only [Matrix.transpose_apply, Matrix.neg_apply, U_mul_apply]
  have hsym : compAction n b i s t = compAction n b i t s := by
    simpa [Matrix.transpose_apply] using (congrFun (congrFun (compAction_transpose n b i) s) t).symm
  rw [hsym]
  dsimp [compAction, fullAction]
  by_cases h : t.1 = Function.update s.1 i (!s.1 i)
  · rw [if_pos h, h, gradeSign_update]
    ring
  · rw [if_neg h]
    ring


/-- Кососимметрическая подалгебра Ли `gClSkew n`, порождённая фазовыми генераторами `A_i = U_n L_i`, `B_i = U_n R_i`. -/
def gClSkew (n : ℕ) : LieSubalgebra ℝ (Matrix (Ix n) (Ix n) ℝ) :=
  LieSubalgebra.lieSpan ℝ (Matrix (Ix n) (Ix n) ℝ)
    { M | ∃ (b : Bool) (i : Fin n), M = U n * compAction n b i }

/-- Верхняя граница: `gClSkew n ≤ so (Ix n)` для всех `n`. -/
theorem gClSkew_le_so (n : ℕ) : gClSkew n ≤ so (Ix n) := by
  rw [gClSkew, LieSubalgebra.lieSpan_le]
  rintro M ⟨b, i, rfl⟩
  exact phase_generator_mem_so n b i

/-- Элементарный кососимметрический генератор вращения `E_{u,v} - E_{v,u}` в `so(α, ℝ)`. -/
def skewElem {α : Type*} [Fintype α] [DecidableEq α] (u v : α) : Matrix α α ℝ :=
  Matrix.of fun i j => (if u = i ∧ v = j then 1 else 0) - (if v = i ∧ u = j then 1 else 0)

/-- Поэлементная формула для `skewElem u v`. -/
lemma skewElem_apply {α : Type*} [Fintype α] [DecidableEq α] (u v i j : α) :
    skewElem u v i j = (if u = i ∧ v = j then 1 else 0) - (if v = i ∧ u = j then 1 else 0) :=
  rfl

/-- Каждый элементарный генератор `skewElem u v` лежит в `so(α, ℝ)`. -/
lemma skewElem_mem_so {α : Type*} [Fintype α] [DecidableEq α] (u v : α) :
    skewElem u v ∈ so α := by
  have swap_ite : ∀ (a b c d : α),
      (if a = b ∧ c = d then (1 : ℝ) else 0) = (if c = d ∧ a = b then 1 else 0) := by
    intro a b c d
    by_cases h : a = b ∧ c = d
    · rw [if_pos h, if_pos ⟨h.2, h.1⟩]
    · rw [if_neg h, if_neg (fun h' => h ⟨h'.2, h'.1⟩)]
  change (skewElem u v)ᵀ = -skewElem u v
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, skewElem_apply]
  rw [swap_ite u j v i, swap_ite v j u i]
  ring

/-- Диагональный элементарный генератор тождественно равен нулю. -/
lemma skewElem_self {α : Type*} [Fintype α] [DecidableEq α] (u : α) :
    skewElem u u = 0 := by
  ext i j
  simp only [skewElem_apply, Matrix.zero_apply, sub_self]

/-- Любая кососимметрическая матрица в `so(α, ℝ)` раскладывается по базисным вращениям `skewElem u v`. -/
lemma so_eq_sum_skewElem {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℝ) (hA : A ∈ so α) :
    (2 : ℝ) • A = ∑ u : α, ∑ v : α, A u v • skewElem u v := by
  have hskew : ∀ i j, A j i = -A i j := by
    intro i j
    have hij := congrFun (congrFun hA i) j
    simpa [Matrix.transpose_apply] using hij
  ext i j
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, skewElem_apply]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  have hs1 : (∑ u : α, ∑ v : α, A u v * if u = i ∧ v = j then (1 : ℝ) else 0) = A i j := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro v _ hvj
        have hne : ¬ (i = i ∧ v = j) := fun h => hvj h.2
        rw [if_neg hne, mul_zero]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    · intro u _ hui
      apply Finset.sum_eq_zero
      intro v _
      have hne : ¬ (u = i ∧ v = j) := fun h => hui h.1
      rw [if_neg hne, mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hs2 : (∑ u : α, ∑ v : α, A u v * if v = i ∧ u = j then (1 : ℝ) else 0) = A j i := by
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro v _ hvi
        have hne : ¬ (v = i ∧ j = j) := fun h => hvi h.1
        rw [if_neg hne, mul_zero]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    · intro u _ huj
      apply Finset.sum_eq_zero
      intro v _
      have hne : ¬ (v = i ∧ u = j) := fun h => huj h.2
      rw [if_neg hne, mul_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [hs1, hs2, hskew i j]
  ring

/-- Критерий равенства: если все внедиагональные вращения `skewElem u v` (`u ≠ v`) принадлежат `gClSkew n`,
    то справедливо точное равенство `gClSkew n = so (Ix n)`. -/
theorem gClSkew_eq_so_of_skewElem
    (n : ℕ) (hgen : ∀ u v : Ix n, u ≠ v → skewElem u v ∈ gClSkew n) :
    gClSkew n = so (Ix n) := by
  have hall : ∀ u v : Ix n, skewElem u v ∈ gClSkew n := by
    intro u v
    by_cases huv : u = v
    · subst huv
      rw [skewElem_self]
      exact (gClSkew n).zero_mem
    · exact hgen u v huv
  apply le_antisymm (gClSkew_le_so n)
  intro A hA
  have hsum := so_eq_sum_skewElem A hA
  have hmem_sum : (∑ u : Ix n, ∑ v : Ix n, A u v • skewElem u v) ∈ (gClSkew n).toSubmodule := by
    refine Submodule.sum_mem (gClSkew n).toSubmodule fun u _ =>
      Submodule.sum_mem (gClSkew n).toSubmodule fun v _ => ?_
    exact (gClSkew n).smul_mem (A u v) (hall u v)
  rw [← hsum] at hmem_sum
  have hmem2 : (2 : ℝ) • A ∈ gClSkew n := hmem_sum
  have hhalf : ((2 : ℝ)⁻¹) • ((2 : ℝ) • A) = A := by
    rw [smul_smul]; norm_num
  rw [← hhalf]
  exact (gClSkew n).smul_mem ((2 : ℝ)⁻¹) hmem2

/-- Канонический изоморфизм алгебр Ли для равных подалгебр `L₁ = L₂`. -/
def lieEquivOfEq {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {L₁ L₂ : LieSubalgebra ℝ L} (h : L₁ = L₂) :
    L₁ ≃ₗ⁅ℝ⁆ L₂ :=
  match h with
  | rfl =>
    { toFun := id
      invFun := id
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      map_lie' := fun {_ _} => rfl }

/-- Элементарный генератор вращения, упакованный как элемент подалгебры `so(α, ℝ)`. -/
def skewElemSub {α : Type*} [Fintype α] [DecidableEq α] (u v : α) : so α :=
  ⟨skewElem u v, skewElem_mem_so u v⟩

/-- Условная форма Теоремы 1: если все внедиагональные вращения `skewElem u v` (`u ≠ v`)
    принадлежат `gClSkew n`, то `gClSkew n` изоморфна как вещественная алгебра Ли всей `so (Ix n)`. -/
def gClSkewEquivSoOfSkewElem (n : ℕ)
    (hgen : ∀ u v : Ix n, u ≠ v → skewElem u v ∈ gClSkew n) :
    gClSkew n ≃ₗ⁅ℝ⁆ so (Ix n) :=
  lieEquivOfEq (gClSkew_eq_so_of_skewElem n hgen)

/-- Размерность сжатого базиса для `Cl(4, 0)` равна `14`, что отвечает `so(14, ℝ)`. -/
theorem cl40_card : Fintype.card (Ix 4) = 14 := by
  have h := ix_card 4 (by decide)
  norm_num at h
  exact h

/-- Существование биекции сжатого базиса `Ix 4` со стандартным множеством индексов `Fin 14`. -/
theorem cl40_index_equiv : Nonempty (Ix 4 ≃ Fin 14) := by
  have h : Fintype.card (Ix 4) = Fintype.card (Fin 14) := by
    rw [cl40_card, Fintype.card_fin]
  exact ⟨Fintype.equivOfCardEq h⟩

/-- Допустимый знак `s ∈ {1, -1}` из раздела 2 статьи. -/
def IsSign (s : ℝ) : Prop :=
  s = 1 ∨ s = -1

lemma IsSign.one : IsSign 1 := Or.inl rfl

lemma IsSign.neg_one : IsSign (-1) := Or.inr rfl

lemma IsSign.neg {s : ℝ} (hs : IsSign s) : IsSign (-s) := by
  rcases hs with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl (by norm_num)

lemma IsSign.mul_self {s : ℝ} (hs : IsSign s) : s * s = 1 := by
  rcases hs with rfl | rfl <;> norm_num

lemma IsSign.mul {s t : ℝ} (hs : IsSign s) (ht : IsSign t) : IsSign (s * t) := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> norm_num [IsSign]

lemma IsSign.ne_zero {s : ℝ} (hs : IsSign s) : s ≠ 0 := by
  rcases hs with rfl | rfl <;> norm_num

lemma IsSign.ne_neg_self {s : ℝ} (hs : IsSign s) : -s ≠ s := by
  rcases hs with rfl | rfl <;> norm_num

lemma IsSign.inv_eq_self {s : ℝ} (hs : IsSign s) : s⁻¹ = s := by
  rcases hs with rfl | rfl <;> norm_num

lemma gradeSign_compWord_of_even {n : ℕ} (hn : n % 2 = 0) (w : Word n) :
    gradeSign (compWord w) = gradeSign w := by
  have hsum := wordGrade_add_compWord w
  unfold gradeSign
  split_ifs with h1 h2
  · rfl
  · omega
  · omega
  · rfl

def compIx {n : ℕ} (x : Ix n) : Ix n :=
  ⟨compWord x.1,
    let ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := x.2
    ⟨⟨j, by simp [compWord, hj]⟩, ⟨i, by simp [compWord, hi]⟩⟩⟩

lemma compIx_involutive {n : ℕ} : Function.Involutive (@compIx n) :=
  fun x => Subtype.ext (compWord_compWord x.1)

@[simp]
lemma compIx_compIx {n : ℕ} (x : Ix n) : compIx (compIx x) = x :=
  compIx_involutive x

lemma compIx_eq_iff {n : ℕ} (x y : Ix n) : compIx x = y ↔ x = compIx y := by
  constructor <;> rintro rfl <;> exact (compIx_compIx _).symm

lemma compIx_injective {n : ℕ} : Function.Injective (@compIx n) :=
  compIx_involutive.injective

def compIxEquiv (n : ℕ) : Equiv.Perm (Ix n) :=
  { toFun := compIx
    invFun := compIx
    left_inv := compIx_involutive
    right_inv := compIx_involutive }

@[simp]
lemma compIxEquiv_apply {n : ℕ} (x : Ix n) : compIxEquiv n x = compIx x :=
  rfl

@[simp]
lemma compIxEquiv_symm {n : ℕ} : (compIxEquiv n).symm = compIxEquiv n :=
  rfl

end EvenCl




