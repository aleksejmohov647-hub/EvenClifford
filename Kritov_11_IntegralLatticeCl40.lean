/-
  Kritov_11_IntegralLatticeCl40.lean — Step 1.1
  Base matrices on Fin 14, O(1) Grid14 cache, and Cl(4, 0) generators A_j, B_j.
-/

namespace IntegralLatticeCl40

abbrev Idx := Fin 14
abbrev Mat14 := Idx → Idx → Int

def matAdd (X Y : Mat14) : Mat14 := fun i j => X i j + Y i j
def matSub (X Y : Mat14) : Mat14 := fun i j => X i j - Y i j
def matSmul (c : Int) (X : Mat14) : Mat14 := fun i j => c * X i j

def sum14 (f : Idx → Int) : Int :=
  f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ +
  f ⟨4, by decide⟩ + f ⟨5, by decide⟩ + f ⟨6, by decide⟩ + f ⟨7, by decide⟩ +
  f ⟨8, by decide⟩ + f ⟨9, by decide⟩ + f ⟨10, by decide⟩ + f ⟨11, by decide⟩ +
  f ⟨12, by decide⟩ + f ⟨13, by decide⟩

def matMul (X Y : Mat14) : Mat14 := fun i j =>
  sum14 (fun k => X i k * Y k j)

def matComm (X Y : Mat14) : Mat14 :=
  matSub (matMul X Y) (matMul Y X)

def F (u v : Idx) : Mat14 := fun i j =>
  if u = v then 0
  else if i = u && j = v then 1
  else if i = v && j = u then -1
  else 0

structure Row14 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
  c5 : Int
  c6 : Int
  c7 : Int
  c8 : Int
  c9 : Int
  c10 : Int
  c11 : Int
  c12 : Int
  c13 : Int

def Row14.get (r : Row14) (j : Idx) : Int :=
  match j.val with
  | 0 => r.c0
  | 1 => r.c1
  | 2 => r.c2
  | 3 => r.c3
  | 4 => r.c4
  | 5 => r.c5
  | 6 => r.c6
  | 7 => r.c7
  | 8 => r.c8
  | 9 => r.c9
  | 10 => r.c10
  | 11 => r.c11
  | 12 => r.c12
  | _ => r.c13

structure Grid14 where
  r0 : Row14
  r1 : Row14
  r2 : Row14
  r3 : Row14
  r4 : Row14
  r5 : Row14
  r6 : Row14
  r7 : Row14
  r8 : Row14
  r9 : Row14
  r10 : Row14
  r11 : Row14
  r12 : Row14
  r13 : Row14

def Grid14.get (g : Grid14) (i j : Idx) : Int :=
  let row := match i.val with
    | 0 => g.r0
    | 1 => g.r1
    | 2 => g.r2
    | 3 => g.r3
    | 4 => g.r4
    | 5 => g.r5
    | 6 => g.r6
    | 7 => g.r7
    | 8 => g.r8
    | 9 => g.r9
    | 10 => g.r10
    | 11 => g.r11
    | 12 => g.r12
    | _ => g.r13
  row.get j

def packRow (M : Mat14) (i : Idx) : Row14 :=
  { c0 := M i ⟨0, by decide⟩, c1 := M i ⟨1, by decide⟩, c2 := M i ⟨2, by decide⟩,
    c3 := M i ⟨3, by decide⟩, c4 := M i ⟨4, by decide⟩, c5 := M i ⟨5, by decide⟩,
    c6 := M i ⟨6, by decide⟩, c7 := M i ⟨7, by decide⟩, c8 := M i ⟨8, by decide⟩,
    c9 := M i ⟨9, by decide⟩, c10 := M i ⟨10, by decide⟩, c11 := M i ⟨11, by decide⟩,
    c12 := M i ⟨12, by decide⟩, c13 := M i ⟨13, by decide⟩ }

def packGrid (M : Mat14) : Grid14 :=
  { r0 := packRow M ⟨0, by decide⟩, r1 := packRow M ⟨1, by decide⟩,
    r2 := packRow M ⟨2, by decide⟩, r3 := packRow M ⟨3, by decide⟩,
    r4 := packRow M ⟨4, by decide⟩, r5 := packRow M ⟨5, by decide⟩,
    r6 := packRow M ⟨6, by decide⟩, r7 := packRow M ⟨7, by decide⟩,
    r8 := packRow M ⟨8, by decide⟩, r9 := packRow M ⟨9, by decide⟩,
    r10 := packRow M ⟨10, by decide⟩, r11 := packRow M ⟨11, by decide⟩,
    r12 := packRow M ⟨12, by decide⟩, r13 := packRow M ⟨13, by decide⟩ }

def popcount4 (m : Nat) : Nat :=
  (m &&& 1) + ((m >>> 1) &&& 1) + ((m >>> 2) &&& 1) + ((m >>> 3) &&& 1)

def clSign (a b : Nat) : Int :=
  let swaps :=
    ((b &&& 1) * popcount4 (a >>> 1)) +
    (((b >>> 1) &&& 1) * popcount4 (a >>> 2)) +
    (((b >>> 2) &&& 1) * popcount4 (a >>> 3))
  if swaps % 2 == 0 then 1 else -1

def phaseFactor (mc : Nat) : Int :=
  if popcount4 mc % 2 == 1 then 1 else -1

def genA_raw (j : Fin 4) : Mat14 := fun row col =>
  let bCol := col.val + 1
  let bRow := row.val + 1
  let bitJ := 1 <<< j.val
  let bProd := bitJ ^^^ bCol
  if bProd == bRow then phaseFactor bCol * clSign bitJ bCol else 0

def genB_raw (j : Fin 4) : Mat14 := fun row col =>
  let bCol := col.val + 1
  let bRow := row.val + 1
  let bitJ := 1 <<< j.val
  let bProd := bCol ^^^ bitJ
  if bProd == bRow then phaseFactor bCol * clSign bCol bitJ else 0

def A0_grid : Grid14 := packGrid (genA_raw ⟨0, by decide⟩)
def A1_grid : Grid14 := packGrid (genA_raw ⟨1, by decide⟩)
def A2_grid : Grid14 := packGrid (genA_raw ⟨2, by decide⟩)
def A3_grid : Grid14 := packGrid (genA_raw ⟨3, by decide⟩)

def B0_grid : Grid14 := packGrid (genB_raw ⟨0, by decide⟩)
def B1_grid : Grid14 := packGrid (genB_raw ⟨1, by decide⟩)
def B2_grid : Grid14 := packGrid (genB_raw ⟨2, by decide⟩)
def B3_grid : Grid14 := packGrid (genB_raw ⟨3, by decide⟩)

def A0 : Mat14 := A0_grid.get
def A1 : Mat14 := A1_grid.get
def A2 : Mat14 := A2_grid.get
def A3 : Mat14 := A3_grid.get

def B0 : Mat14 := B0_grid.get
def B1 : Mat14 := B1_grid.get
def B2 : Mat14 := B2_grid.get
def B3 : Mat14 := B3_grid.get
/-! ### Step 1.2: 5-Generator Reduction & Short 4*F(0,13) in InLieSpan5 -/

inductive InLieSpan5 : Mat14 → Prop where
  | genA0 : InLieSpan5 A0
  | genA1 : InLieSpan5 A1
  | genA2 : InLieSpan5 A2
  | genA3 : InLieSpan5 A3
  | genB0 : InLieSpan5 B0
  | add {X Y : Mat14} : InLieSpan5 X → InLieSpan5 Y → InLieSpan5 (matAdd X Y)
  | sub {X Y : Mat14} : InLieSpan5 X → InLieSpan5 Y → InLieSpan5 (matSub X Y)
  | smul (c : Int) {X : Mat14} : InLieSpan5 X → InLieSpan5 (matSmul c X)
  | comm {X Y : Mat14} : InLieSpan5 X → InLieSpan5 Y → InLieSpan5 (matComm X Y)
  | congr {X Y : Mat14} : (∀ i j, X i j = Y i j) → InLieSpan5 X → InLieSpan5 Y

def D1_g : Grid14 := packGrid (matComm A1 A0)
def D2_g : Grid14 := packGrid (matComm A2 A0)
def D3_g : Grid14 := packGrid (matComm A3 A0)
def D1 : Mat14 := D1_g.get
def D2 : Mat14 := D2_g.get
def D3 : Mat14 := D3_g.get

def B0D1_g : Grid14 := packGrid (matComm B0 D1)
def B0D2_g : Grid14 := packGrid (matComm B0 D2)
def B0D3_g : Grid14 := packGrid (matComm B0 D3)
def B0D1 : Mat14 := B0D1_g.get
def B0D2 : Mat14 := B0D2_g.get
def B0D3 : Mat14 := B0D3_g.get

def nested (Ak Dj : Mat14) : Mat14 :=
  matComm Ak (matComm B0 (matComm Ak Dj))

def A2D1_g : Grid14 := packGrid (matComm A2 D1)
def A2D1 : Mat14 := A2D1_g.get
def B0A2D1_g : Grid14 := packGrid (matComm B0 A2D1)
def B0A2D1 : Mat14 := B0A2D1_g.get
def N21_g : Grid14 := packGrid (matComm A2 B0A2D1)
def N21 : Mat14 := N21_g.get

def A3D1_g : Grid14 := packGrid (matComm A3 D1)
def A3D1 : Mat14 := A3D1_g.get
def B0A3D1_g : Grid14 := packGrid (matComm B0 A3D1)
def B0A3D1 : Mat14 := B0A3D1_g.get
def N31_g : Grid14 := packGrid (matComm A3 B0A3D1)
def N31 : Mat14 := N31_g.get

theorem A2D1_eq : ∀ i j : Idx, matComm A2 D1 i j = A2D1 i j := by decide
theorem B0A2D1_eq : ∀ i j : Idx, matComm B0 A2D1 i j = B0A2D1 i j := by decide
theorem N21_eq : ∀ i j : Idx, matComm A2 B0A2D1 i j = N21 i j := by decide

theorem A3D1_eq : ∀ i j : Idx, matComm A3 D1 i j = A3D1 i j := by decide
theorem B0A3D1_eq : ∀ i j : Idx, matComm B0 A3D1 i j = B0A3D1 i j := by decide
theorem N31_eq : ∀ i j : Idx, matComm A3 B0A3D1 i j = N31 i j := by decide

theorem B1_from_5gen : ∀ i j : Idx, matAdd B0D1 (matAdd N21 N31) i j = B1 i j := by decide
theorem D1_eq : ∀ i j : Idx, matComm A1 A0 i j = D1 i j := by decide
theorem B0D1_eq : ∀ i j : Idx, matComm B0 D1 i j = B0D1 i j := by decide

theorem B1_in_L5 : InLieSpan5 B1 := by
  have hD1 : InLieSpan5 D1 := InLieSpan5.congr D1_eq (InLieSpan5.comm InLieSpan5.genA1 InLieSpan5.genA0)
  have hB0D1 : InLieSpan5 B0D1 := InLieSpan5.congr B0D1_eq (InLieSpan5.comm InLieSpan5.genB0 hD1)
  have h21 : InLieSpan5 N21 := InLieSpan5.congr N21_eq (InLieSpan5.comm InLieSpan5.genA2
    (InLieSpan5.congr B0A2D1_eq (InLieSpan5.comm InLieSpan5.genB0
      (InLieSpan5.congr A2D1_eq (InLieSpan5.comm InLieSpan5.genA2 hD1)))))
  have h31 : InLieSpan5 N31 := InLieSpan5.congr N31_eq (InLieSpan5.comm InLieSpan5.genA3
    (InLieSpan5.congr B0A3D1_eq (InLieSpan5.comm InLieSpan5.genB0
      (InLieSpan5.congr A3D1_eq (InLieSpan5.comm InLieSpan5.genA3 hD1)))))
  exact InLieSpan5.congr B1_from_5gen (InLieSpan5.add hB0D1 (InLieSpan5.add h21 h31))
def A1D2_g : Grid14 := packGrid (matComm A1 D2)
def A1D2 : Mat14 := A1D2_g.get
def B0A1D2_g : Grid14 := packGrid (matComm B0 A1D2)
def B0A1D2 : Mat14 := B0A1D2_g.get
def N12_g : Grid14 := packGrid (matComm A1 B0A1D2)
def N12 : Mat14 := N12_g.get

def A3D2_g : Grid14 := packGrid (matComm A3 D2)
def A3D2 : Mat14 := A3D2_g.get
def B0A3D2_g : Grid14 := packGrid (matComm B0 A3D2)
def B0A3D2 : Mat14 := B0A3D2_g.get
def N32_g : Grid14 := packGrid (matComm A3 B0A3D2)
def N32 : Mat14 := N32_g.get

theorem D2_eq : ∀ i j : Idx, matComm A2 A0 i j = D2 i j := by decide
theorem B0D2_eq : ∀ i j : Idx, matComm B0 D2 i j = B0D2 i j := by decide
theorem A1D2_eq : ∀ i j : Idx, matComm A1 D2 i j = A1D2 i j := by decide
theorem B0A1D2_eq : ∀ i j : Idx, matComm B0 A1D2 i j = B0A1D2 i j := by decide
theorem N12_eq : ∀ i j : Idx, matComm A1 B0A1D2 i j = N12 i j := by decide
theorem A3D2_eq : ∀ i j : Idx, matComm A3 D2 i j = A3D2 i j := by decide
theorem B0A3D2_eq : ∀ i j : Idx, matComm B0 A3D2 i j = B0A3D2 i j := by decide
theorem N32_eq : ∀ i j : Idx, matComm A3 B0A3D2 i j = N32 i j := by decide
theorem B2_from_5gen : ∀ i j : Idx, matAdd B0D2 (matAdd N12 N32) i j = B2 i j := by decide

theorem B2_in_L5 : InLieSpan5 B2 := by
  have hD2 : InLieSpan5 D2 := InLieSpan5.congr D2_eq (InLieSpan5.comm InLieSpan5.genA2 InLieSpan5.genA0)
  have hB0D2 : InLieSpan5 B0D2 := InLieSpan5.congr B0D2_eq (InLieSpan5.comm InLieSpan5.genB0 hD2)
  have h12 : InLieSpan5 N12 := InLieSpan5.congr N12_eq (InLieSpan5.comm InLieSpan5.genA1
    (InLieSpan5.congr B0A1D2_eq (InLieSpan5.comm InLieSpan5.genB0
      (InLieSpan5.congr A1D2_eq (InLieSpan5.comm InLieSpan5.genA1 hD2)))))
  have h32 : InLieSpan5 N32 := InLieSpan5.congr N32_eq (InLieSpan5.comm InLieSpan5.genA3
    (InLieSpan5.congr B0A3D2_eq (InLieSpan5.comm InLieSpan5.genB0
      (InLieSpan5.congr A3D2_eq (InLieSpan5.comm InLieSpan5.genA3 hD2)))))
  exact InLieSpan5.congr B2_from_5gen (InLieSpan5.add hB0D2 (InLieSpan5.add h12 h32))

def A1D3_g : Grid14 := packGrid (matComm A1 D3)
def A1D3 : Mat14 := A1D3_g.get
def B0A1D3_g : Grid14 := packGrid (matComm B0 A1D3)
def B0A1D3 : Mat14 := B0A1D3_g.get
def N13_g : Grid14 := packGrid (matComm A1 B0A1D3)
def N13 : Mat14 := N13_g.get

def A2D3_g : Grid14 := packGrid (matComm A2 D3)
def A2D3 : Mat14 := A2D3_g.get
def B0A2D3_g : Grid14 := packGrid (matComm B0 A2D3)
def B0A2D3 : Mat14 := B0A2D3_g.get
def N23_g : Grid14 := packGrid (matComm A2 B0A2D3)
def N23 : Mat14 := N23_g.get

theorem D3_eq : ∀ i j : Idx, matComm A3 A0 i j = D3 i j := by decide
theorem B0D3_eq : ∀ i j : Idx, matComm B0 D3 i j = B0D3 i j := by decide
theorem A1D3_eq : ∀ i j : Idx, matComm A1 D3 i j = A1D3 i j := by decide
theorem B0A1D3_eq : ∀ i j : Idx, matComm B0 A1D3 i j = B0A1D3 i j := by decide
theorem N13_eq : ∀ i j : Idx, matComm A1 B0A1D3 i j = N13 i j := by decide
theorem A2D3_eq : ∀ i j : Idx, matComm A2 D3 i j = A2D3 i j := by decide
theorem B0A2D3_eq : ∀ i j : Idx, matComm B0 A2D3 i j = B0A2D3 i j := by decide
theorem N23_eq : ∀ i j : Idx, matComm A2 B0A2D3 i j = N23 i j := by decide
theorem B3_from_5gen : ∀ i j : Idx, matAdd B0D3 (matAdd N13 N23) i j = B3 i j := by decide

theorem B3_in_L5 : InLieSpan5 B3 := by
  have hD3 : InLieSpan5 D3 := InLieSpan5.congr D3_eq (InLieSpan5.comm InLieSpan5.genA3 InLieSpan5.genA0)
  have hB0D3 : InLieSpan5 B0D3 := InLieSpan5.congr B0D3_eq (InLieSpan5.comm InLieSpan5.genB0 hD3)
  have h13 : InLieSpan5 N13 := InLieSpan5.congr N13_eq (InLieSpan5.comm InLieSpan5.genA1
    (InLieSpan5.congr B0A1D3_eq (InLieSpan5.comm InLieSpan5.genB0
      (InLieSpan5.congr A1D3_eq (InLieSpan5.comm InLieSpan5.genA1 hD3)))))
  have h23 : InLieSpan5 N23 := InLieSpan5.congr N23_eq (InLieSpan5.comm InLieSpan5.genA2
    (InLieSpan5.congr B0A2D3_eq (InLieSpan5.comm InLieSpan5.genB0
      (InLieSpan5.congr A2D3_eq (InLieSpan5.comm InLieSpan5.genA2 hD3)))))
  exact InLieSpan5.congr B3_from_5gen (InLieSpan5.add hB0D3 (InLieSpan5.add h13 h23))
def F013 : Mat14 := fun r c =>
  if r.val == 0 && c.val == 13 then 1
  else if r.val == 13 && c.val == 0 then -1
  else 0

def A2A1_g : Grid14 := packGrid (matComm A2 A1)
def A2A1 : Mat14 := A2A1_g.get
def A3A2A1_g : Grid14 := packGrid (matComm A3 A2A1)
def A3A2A1 : Mat14 := A3A2A1_g.get
def X013_g : Grid14 := packGrid (matComm B1 A3A2A1)
def X013 : Mat14 := X013_g.get

def A0X_g : Grid14 := packGrid (matComm A0 X013)
def A0X : Mat14 := A0X_g.get
def T1_013_g : Grid14 := packGrid (matComm A0X A1)
def T1_013 : Mat14 := T1_013_g.get

def B0X_g : Grid14 := packGrid (matComm B0 X013)
def B0X : Mat14 := B0X_g.get
def T2_013_g : Grid14 := packGrid (matComm B0X B1)
def T2_013 : Mat14 := T2_013_g.get

theorem A2A1_eq : ∀ i j : Idx, matComm A2 A1 i j = A2A1 i j := by decide
theorem A3A2A1_eq : ∀ i j : Idx, matComm A3 A2A1 i j = A3A2A1 i j := by decide
theorem X013_eq : ∀ i j : Idx, matComm B1 A3A2A1 i j = X013 i j := by decide
theorem A0X_eq : ∀ i j : Idx, matComm A0 X013 i j = A0X i j := by decide
set_option maxRecDepth 2000000 in
theorem T1_013_eq : ∀ i j : Idx, matComm A0X A1 i j = T1_013 i j := by decide
theorem B0X_eq : ∀ i j : Idx, matComm B0 X013 i j = B0X i j := by decide
set_option maxRecDepth 2000000 in
theorem T2_013_eq : ∀ i j : Idx, matComm B0X B1 i j = T2_013 i j := by decide
set_option maxRecDepth 2000000 in

theorem four_F013_formula : ∀ i j : Idx,
    matAdd T1_013 T2_013 i j = 4 * F013 i j := by decide

theorem four_F013_in_L5 : InLieSpan5 (fun i j => 4 * F013 i j) := by
  have hX : InLieSpan5 X013 := InLieSpan5.congr X013_eq (InLieSpan5.comm B1_in_L5
    (InLieSpan5.congr A3A2A1_eq (InLieSpan5.comm InLieSpan5.genA3
      (InLieSpan5.congr A2A1_eq (InLieSpan5.comm InLieSpan5.genA2 InLieSpan5.genA1)))))
  have hT1 : InLieSpan5 T1_013 := InLieSpan5.congr T1_013_eq (InLieSpan5.comm
    (InLieSpan5.congr A0X_eq (InLieSpan5.comm InLieSpan5.genA0 hX)) InLieSpan5.genA1)
  have hT2 : InLieSpan5 T2_013 := InLieSpan5.congr T2_013_eq (InLieSpan5.comm
    (InLieSpan5.congr B0X_eq (InLieSpan5.comm InLieSpan5.genB0 hX)) B1_in_L5)
  exact InLieSpan5.congr four_F013_formula (InLieSpan5.add hT1 hT2)

end IntegralLatticeCl40
