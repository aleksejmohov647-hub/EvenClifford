namespace EvenClifford01a

def sumNat : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, f => sumNat k f + f k

theorem sumNat_congr : ∀ (k : Nat) (f g : Nat → Int),
    (∀ m, m < k → f m = g m) → sumNat k f = sumNat k g
  | 0, _, _, _ => rfl
  | k + 1, f, g, h => by
    unfold sumNat
    rw [sumNat_congr k f g (fun m hm => h m (Nat.lt_succ_of_lt hm)), h k (Nat.lt_succ_self k)]

theorem sumNat_add : ∀ (k : Nat) (f g : Nat → Int),
    sumNat k (fun m => f m + g m) = sumNat k f + sumNat k g
  | 0, _, _ => rfl
  | k + 1, f, g => by unfold sumNat; rw [sumNat_add k f g]; dsimp only; omega

theorem sumNat_smul : ∀ (k : Nat) (c : Int) (f : Nat → Int),
    sumNat k (fun m => c * f m) = c * sumNat k f
  | 0, _, _ => by simp [sumNat]
  | k + 1, c, f => by unfold sumNat; rw [sumNat_smul k c f]; dsimp only; rw [Int.mul_add]

theorem sumNat_single (k target : Nat) (f : Nat → Int)
    (ht : target < k) (hzero : ∀ m, m < k → m ≠ target → f m = 0) :
    sumNat k f = f target := by
 induction  k with
  | zero => exact absurd ht (Nat.not_lt_zero target)
  | succ n ih =>
    unfold sumNat
    by_cases hnt : n = target
    · subst hnt
      have hsum0 : ∀ r, (∀ m, m < r → f m = 0) → sumNat r f = 0 := by
        intro r; induction r with
        | zero => intro _; rfl
        | succ m' ihm =>
          intro hr; unfold sumNat
          rw [ihm (fun x hx => hr x (Nat.lt_succ_of_lt hx)), hr m' (Nat.lt_succ_self m')]; rfl
      rw [hsum0 n (fun m hm => hzero m (Nat.lt_succ_of_lt hm) (Nat.ne_of_lt hm)), Int.zero_add]
    · have ht' : target < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp ht) (Ne.symm hnt)
      rw [ih ht' (fun m hm hne => hzero m (Nat.lt_succ_of_lt hm) hne), hzero n (Nat.lt_succ_self n) hnt, Int.add_zero]

abbrev Mat (N : Nat) := Fin N → Fin N → Int
def matAdd {N : Nat} (A B : Mat N) : Mat N := fun i j => A i j + B i j
def matSub {N : Nat} (A B : Mat N) : Mat N := fun i j => A i j - B i j
def matSmul {N : Nat} (c : Int) (A : Mat N) : Mat N := fun i j => c * A i j
def matMul {N : Nat} (A B : Mat N) : Mat N := fun i j =>
  sumNat N (fun k => if hk : k < N then A i ⟨k, hk⟩ * B ⟨k, hk⟩ j else 0)
def bracket {N : Nat} (A B : Mat N) : Mat N := matSub (matMul A B) (matMul B A)
def b2i (b : Bool) : Int := if b then 1 else 0
theorem bool_and_false (b : Bool) : (b && false) = false := by cases b <;> rfl
theorem nat_beq_self : ∀ n, Nat.beq n n = true

  | 0 => rfl | k + 1 => nat_beq_self k
theorem nat_eq_of_beq_true : ∀ {m n}, Nat.beq m n = true → m = n

  | 0, 0, _ => rfl | 0, _ + 1, h => by cases h | _ + 1, 0, h => by cases h
  | m + 1, n + 1, h => congrArg Nat.succ (nat_eq_of_beq_true h)
theorem fin_beq_true {N : Nat} {a b : Fin N} (h : a = b) : (a == b) = true := by subst h; exact nat_beq_self a.val
theorem fin_beq_false {N : Nat} {a b : Fin N} (h : a ≠ b) : (a == b) = false := by
  change Nat.beq a.val b.val = false; cases hb : Nat.beq a.val b.val
  · rfl
  · exact absurd (Fin.ext (nat_eq_of_beq_true hb)) h
theorem fin_bne_true {N : Nat} {a b : Fin N} (h : a ≠ b) : (a != b) = true := by change (!(a == b)) = true; rw [fin_beq_false h]; rfl

def F {N : Nat} (u v : Fin N) : Mat N := fun i j =>
  b2i ((u != v) && (u == i) && (v == j)) - b2i ((u != v) && (v == i) && (u == j))

theorem F_skew {N : Nat} (u v i j : Fin N) : F u v j i = - F u v i j := by
  unfold F
  by_cases huv : u = v
  · subst huv; omega
  · rw [fin_bne_true huv]
    by_cases hui : u = i <;> by_cases hvj : v = j <;> by_cases huj : u = j <;> by_cases hvi : v = i
    all_goals try (subst hui)
    all_goals try (subst hvj)
    all_goals try (subst huj)
    all_goals try (subst hvi)
    all_goals simp_all [fin_beq_false, b2i]

theorem matMul_F_adj {N : Nat} (a b c i j : Fin N) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    matMul (F a b) (F b c) i j = b2i ((a == i) && (c == j)) := by
  unfold matMul
  have hsingle : sumNat N (fun m => if hm : m < N then F a b i ⟨m, hm⟩ * F b c ⟨m, hm⟩ j else 0) =
      (if hm : b.val < N then F a b i ⟨b.val, hm⟩ * F b c ⟨b.val, hm⟩ j else 0) := by
    apply sumNat_single N b.val _ b.isLt; intro m hm hmb; rw [dite_eq_left hm]
    have hmb_fin : b ≠ ⟨m, hm⟩ := fun h => hmb (congrArg Fin.val h).symm
    by_cases ham : a = ⟨m, hm⟩
    · have h2 : F b c ⟨m, hm⟩ j = 0 := by
        unfold F; rw [fin_bne_true hbc, fin_beq_false hmb_fin, fin_beq_false (fun h => hac (ham.trans h.symm))]; rfl
      rw [h2, Int.mul_zero]
    · have h1 : F a b i ⟨m, hm⟩ = 0 := by
        unfold F; rw [fin_bne_true hab, fin_beq_false ham, fin_beq_false hmb_fin, bool_and_false, bool_and_false]; rfl
      rw [h1, Int.zero_mul]
  rw [hsingle, dite_eq_left b.isLt, Fin.eta b]
  unfold F
  rw [fin_bne_true hab, fin_bne_true hbc]
  rw [fin_beq_true rfl]
  rw [fin_beq_false hab, fin_beq_false (Ne.symm hbc), bool_and_false]
  cases (a == i) <;> cases (c == j) <;> rfl

theorem bracket_F_adj {N : Nat} (a b c i j : Fin N) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    bracket (F a b) (F b c) i j = F a c i j := by
  unfold bracket matSub
  have hrev : matMul (F b c) (F a b) i j = matMul (F a b) (F b c) j i := by
    unfold matMul; apply sumNat_congr; intro m hm
    rw [dite_eq_left hm, dite_eq_left hm, F_skew b c i ⟨m, hm⟩, F_skew a b ⟨m, hm⟩ j, Int.neg_mul_neg, Int.mul_comm]
  rw [hrev, matMul_F_adj a b c i j hab hbc hac, matMul_F_adj a b c j i hab hbc hac]
  unfold F; rw [fin_bne_true hac]
  by_cases hai : a = i <;> by_cases hcj : c = j <;> by_cases hci : c = i <;> by_cases haj : a = j
  all_goals try (subst hai)
  all_goals try (subst hcj)
  all_goals try (subst hci)
  all_goals try (subst haj)
  all_goals simp_all [fin_beq_false, b2i]
  all_goals omega


theorem bracket_F_disjoint {N : Nat} (a b c d i j : Fin N)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    bracket (F a b) (F c d) i j = 0 := by
  have hm0 : ∀ (u v p q : Fin N), u ≠ p → u ≠ q → v ≠ p → v ≠ q → matMul (F u v) (F p q) i j = 0 := by
    intro u v p q hup huq hvp hvq; unfold matMul
    suffices ∀ r, sumNat r (fun m => if hm : m < N then F u v i ⟨m, hm⟩ * F p q ⟨m, hm⟩ j else 0) = 0 from this N
    intro r; induction r with
    | zero => rfl
    | succ m ih =>
      unfold sumNat; rw [ih, Int.zero_add]; dsimp only; split
      · rename_i hm
        by_cases hmu : ⟨m, hm⟩ = u
        · have h2 : F p q ⟨m, hm⟩ j = 0 := by
            unfold F; rw [fin_beq_false (fun h => hup (h.trans hmu).symm), fin_beq_false (fun h => huq (h.trans hmu).symm)]
            cases (p != q) <;> rfl
          rw [h2, Int.mul_zero]
        · by_cases hmv : ⟨m, hm⟩ = v
          · have h2 : F p q ⟨m, hm⟩ j = 0 := by
              unfold F; rw [fin_beq_false (fun h => hvp (h.trans hmv).symm), fin_beq_false (fun h => hvq (h.trans hmv).symm)]
              cases (p != q) <;> rfl
            rw [h2, Int.mul_zero]
          · have h1 : F u v i ⟨m, hm⟩ = 0 := by
              unfold F; rw [fin_beq_false (Ne.symm hmv), fin_beq_false (Ne.symm hmu), bool_and_false, bool_and_false]; rfl
            rw [h1, Int.zero_mul]
      · rfl
  unfold bracket matSub
  rw [hm0 a b c d hac had hbc hbd, hm0 c d a b hac.symm hbc.symm had.symm hbd.symm]; rfl

theorem bracket_add_left {N : Nat} (A B C : Mat N) (i j : Fin N) :
    bracket (matAdd A B) C i j = bracket A C i j + bracket B C i j := by
  unfold bracket matSub matAdd matMul
  have h1 : sumNat N (fun k => if hk : k < N then (A i ⟨k, hk⟩ + B i ⟨k, hk⟩) * C ⟨k, hk⟩ j else 0) =
            sumNat N (fun k => (if hk : k < N then A i ⟨k, hk⟩ * C ⟨k, hk⟩ j else 0) +
                               (if hk : k < N then B i ⟨k, hk⟩ * C ⟨k, hk⟩ j else 0)) := by
    apply sumNat_congr; intro m hm; rw [dite_eq_left hm, dite_eq_left hm, dite_eq_left hm, Int.add_mul]
  have h2 : sumNat N (fun k => if hk : k < N then C i ⟨k, hk⟩ * (A ⟨k, hk⟩ j + B ⟨k, hk⟩ j) else 0) =
            sumNat N (fun k => (if hk : k < N then C i ⟨k, hk⟩ * A ⟨k, hk⟩ j else 0) +
                               (if hk : k < N then C i ⟨k, hk⟩ * B ⟨k, hk⟩ j else 0)) := by
    apply sumNat_congr; intro m hm; rw [dite_eq_left hm, dite_eq_left hm, dite_eq_left hm, Int.mul_add]
  rw [h1, h2, sumNat_add, sumNat_add]; omega

theorem bracket_add_right {N : Nat} (A B C : Mat N) (i j : Fin N) :
    bracket A (matAdd B C) i j = bracket A B i j + bracket A C i j := by
  unfold bracket matSub matAdd matMul
  have h1 : sumNat N (fun k => if hk : k < N then A i ⟨k, hk⟩ * (B ⟨k, hk⟩ j + C ⟨k, hk⟩ j) else 0) =
            sumNat N (fun k => (if hk : k < N then A i ⟨k, hk⟩ * B ⟨k, hk⟩ j else 0) +
                               (if hk : k < N then A i ⟨k, hk⟩ * C ⟨k, hk⟩ j else 0)) := by
    apply sumNat_congr; intro m hm; rw [dite_eq_left hm, dite_eq_left hm, dite_eq_left hm, Int.mul_add]
  have h2 : sumNat N (fun k => if hk : k < N then (B i ⟨k, hk⟩ + C i ⟨k, hk⟩) * A ⟨k, hk⟩ j else 0) =
            sumNat N (fun k => (if hk : k < N then B i ⟨k, hk⟩ * A ⟨k, hk⟩ j else 0) +
                               (if hk : k < N then C i ⟨k, hk⟩ * A ⟨k, hk⟩ j else 0)) := by
    apply sumNat_congr; intro m hm; rw [dite_eq_left hm, dite_eq_left hm, dite_eq_left hm, Int.add_mul]
  rw [h1, h2, sumNat_add, sumNat_add]; omega

theorem bracket_smul_left {N : Nat} (c : Int) (A B : Mat N) (i j : Fin N) :
    bracket (matSmul c A) B i j = c * bracket A B i j := by
  unfold bracket matSub matSmul matMul
  have h1 : sumNat N (fun k => if hk : k < N then (c * A i ⟨k, hk⟩) * B ⟨k, hk⟩ j else 0) =
            sumNat N (fun k => c * (if hk : k < N then A i ⟨k, hk⟩ * B ⟨k, hk⟩ j else 0)) := by
    apply sumNat_congr; intro m hm; rw [dite_eq_left hm, dite_eq_left hm, Int.mul_assoc]
  have h2 : sumNat N (fun k => if hk : k < N then B i ⟨k, hk⟩ * (c * A ⟨k, hk⟩ j) else 0) =
            sumNat N (fun k => c * (if hk : k < N then B i ⟨k, hk⟩ * A ⟨k, hk⟩ j else 0)) := by
    apply sumNat_congr; intro m hm
    rw [dite_eq_left hm, dite_eq_left hm, ← Int.mul_assoc, Int.mul_comm (B i ⟨m, hm⟩) c, Int.mul_assoc]
  rw [h1, h2, sumNat_smul, sumNat_smul, Int.mul_sub]

theorem bracket_smul_right {N : Nat} (c : Int) (A B : Mat N) (i j : Fin N) :
    bracket A (matSmul c B) i j = c * bracket A B i j := by
  unfold bracket matSub matSmul matMul
  have h1 : sumNat N (fun k => if hk : k < N then A i ⟨k, hk⟩ * (c * B ⟨k, hk⟩ j) else 0) =
            sumNat N (fun k => c * (if hk : k < N then A i ⟨k, hk⟩ * B ⟨k, hk⟩ j else 0)) := by
    apply sumNat_congr; intro m hm
    rw [dite_eq_left hm, dite_eq_left hm, ← Int.mul_assoc, Int.mul_comm (A i ⟨m, hm⟩) c, Int.mul_assoc]
  have h2 : sumNat N (fun k => if hk : k < N then (c * B i ⟨k, hk⟩) * A ⟨k, hk⟩ j else 0) =
            sumNat N (fun k => c * (if hk : k < N then B i ⟨k, hk⟩ * A ⟨k, hk⟩ j else 0)) := by
    apply sumNat_congr; intro m hm; rw [dite_eq_left hm, dite_eq_left hm, Int.mul_assoc]
  rw [h1, h2, sumNat_smul, sumNat_smul, Int.mul_sub]

def comp {N : Nat} (x : Fin N) : Fin N := ⟨N - 1 - x.val, by omega⟩
theorem comp_comp {N : Nat} (x : Fin N) : comp (comp x) = x := by ext; simp [comp]; omega
theorem comp_inj {N : Nat} {x y : Fin N} (h : comp x = comp y) : x = y := by
  have := congrArg comp h; rwa [comp_comp, comp_comp] at this
theorem comp_ne_self {N : Nat} (hEven : N % 2 = 0) (x : Fin N) : comp x ≠ x := by
  intro h; have hv := congrArg Fin.val h; simp [comp] at hv; omega

def H {N : Nat} (s : Int) (x y : Fin N) : Mat N := matAdd (F x y) (matSmul s (F (comp x) (comp y)))

theorem bracket_H_path {N : Nat} (hEven : N % 2 = 0) (s t : Int) (x y z : Fin N)
    (hxy : x ≠ y) (hxyc : x ≠ comp y) (hyz : y ≠ z) (hyzc : y ≠ comp z) (hxz : x ≠ z) (hxzc : x ≠ comp z) (i j : Fin N) :
    bracket (H s x y) (H t y z) i j = H (s * t) x z i j := by
  have hcxy : comp x ≠ comp y := fun h => hxy (comp_inj h)
  have hcyz : comp y ≠ comp z := fun h => hyz (comp_inj h)
  have hcxz : comp x ≠ comp z := fun h => hxz (comp_inj h)
  have hxy_c : comp x ≠ y := fun h => by
    have h' := congrArg comp h; rw [comp_comp] at h'; exact hxyc h'
  have hxz_c : comp x ≠ z := fun h => by
    have h' := congrArg comp h; rw [comp_comp] at h'; exact hxzc h'
  have hyz_c : comp y ≠ z := fun h => by
    have h' := congrArg comp h; rw [comp_comp] at h'; exact hyzc h'
  have hy_cy : y ≠ comp y := (comp_ne_self hEven y).symm
  unfold H
  rw [bracket_add_left, bracket_add_right, bracket_add_right,
      bracket_smul_right, bracket_smul_left, bracket_smul_left, bracket_smul_right,
      bracket_F_adj x y z i j hxy hyz hxz,
      bracket_F_disjoint x y (comp y) (comp z) i j hxyc hxzc hy_cy hyzc,
      bracket_F_disjoint (comp x) (comp y) y z i j hxy_c hxz_c hy_cy.symm hyz_c,
      bracket_F_adj (comp x) (comp y) (comp z) i j hcxy hcyz hcxz]
  unfold matAdd matSmul
  rw [Int.mul_assoc]
  omega

theorem H_plus_add_H_minus {N : Nat} (x y i j : Fin N) :
    matAdd (H 1 x y) (H (-1) x y) i j = matSmul 2 (F x y) i j := by
  unfold H matAdd matSmul
  omega

/-- Eq. (4) coefficient identity: `[H_s(x, y), H_t(y, comp x)] = (1 - s*t) K_x + (t - s) K_y`
    isolated at `(s, t) = (1, -1)` and `(s, t) = (-1, 1)` to yield exact `4 * K_x`. -/
theorem four_Kx_from_H_coeffs (Kx Ky : Int) :
    ((1 - 1 * (-1)) * Kx + ((-1) - 1) * Ky) +
    ((1 - (-1) * 1) * Kx + (1 - (-1)) * Ky) = 4 * Kx := by
  omega

/-- Elementary complementary rotation `K_0 = F_{0, 2m - 1}` for arbitrary `m >= 1`. -/
def K0 (m : Nat) : Mat (2 * m) := fun i j =>
  if i.val = 0 ∧ j.val = 2 * m - 1 then 1
  else if i.val = 2 * m - 1 ∧ j.val = 0 then -1
  else 0

/-- Complement-pair trace `tau(X) = sum_{u < m} X_{u, 2m - 1 - u}` for arbitrary `m`. -/
def tauM (m : Nat) (X : Mat (2 * m)) : Int :=
  sumNat m (fun u => if hu : u < 2 * m then X ⟨u, hu⟩ ⟨2 * m - 1 - u, by omega⟩ else 0)

def TauMod4M (m : Nat) (X : Mat (2 * m)) : Prop := tauM m X % 4 = 0

theorem tauM_add (m : Nat) (X Y : Mat (2 * m)) :
    tauM m (matAdd X Y) = tauM m X + tauM m Y := by
  unfold tauM matAdd
  have h : sumNat m (fun u => if hu : u < 2 * m then X ⟨u, hu⟩ ⟨2 * m - 1 - u, by omega⟩ + Y ⟨u, hu⟩ ⟨2 * m - 1 - u, by omega⟩ else 0) =
      sumNat m (fun u => (if hu : u < 2 * m then X ⟨u, hu⟩ ⟨2 * m - 1 - u, by omega⟩ else 0) +
                         (if hu : u < 2 * m then Y ⟨u, hu⟩ ⟨2 * m - 1 - u, by omega⟩ else 0)) := by
    apply sumNat_congr; intro u hu; have hu2 : u < 2 * m := by omega
    rw [dite_eq_left hu2, dite_eq_left hu2, dite_eq_left hu2]
  rw [h, sumNat_add]

theorem tauM_smul (m : Nat) (c : Int) (X : Mat (2 * m)) :
    tauM m (matSmul c X) = c * tauM m X := by
  unfold tauM matSmul
  have h : sumNat m (fun u => if hu : u < 2 * m then c * X ⟨u, hu⟩ ⟨2 * m - 1 - u, by omega⟩ else 0) =
      sumNat m (fun u => c * (if hu : u < 2 * m then X ⟨u, hu⟩ ⟨2 * m - 1 - u, by omega⟩ else 0)) := by
    apply sumNat_congr; intro u hu; have hu2 : u < 2 * m := by omega
    rw [dite_eq_left hu2, dite_eq_left hu2]
  rw [h, sumNat_smul]

/-- For every `m >= 1` (all even `n >= 4`), `tauM m (2 * K_0) = 2`,
    which fails `tau(X) ≡ 0 (mod 4)` and excludes `2 * K_0` from `L_n`. -/
theorem two_K0_fails_tauM (m : Nat) (hm : 1 ≤ m) :
    ¬ TauMod4M m (matSmul 2 (K0 m)) := by
  unfold TauMod4M tauM matSmul K0
  have hsingle :
      sumNat m (fun u => if hu : u < 2 * m then
        2 * (if u = 0 ∧ 2 * m - 1 - u = 2 * m - 1 then (1 : Int)
             else if u = 2 * m - 1 ∧ 2 * m - 1 - u = 0 then -1 else 0) else 0) = 2 := by
    rw [sumNat_single m 0 _ (by omega)]
    · have h0 : (0 : Nat) < 2 * m := by omega
      rw [dite_eq_left h0]
      split
      · omega
      · next hnot =>
        exfalso; apply hnot; exact ⟨rfl, by omega⟩
    · intro u hu hu0
      have hu2 : u < 2 * m := by omega
      rw [dite_eq_left hu2]
      split
      · next h1 => omega
      · split
        · next h2 => omega
        · rfl
  rw [hsingle]
  omega


theorem F_antisymm {N : Nat} (u v i j : Fin N) : F v u i j = - F u v i j := by
  unfold F
  by_cases huv : u = v
  · subst huv; omega
  · rw [fin_bne_true (Ne.symm huv), fin_bne_true huv]
    by_cases hui : u = i <;> by_cases hvj : v = j <;> by_cases huj : u = j <;> by_cases hvi : v = i
    all_goals try (subst hui)
    all_goals try (subst hvj)
    all_goals try (subst huj)
    all_goals try (subst hvi)
    all_goals simp_all [fin_beq_false, b2i]
    all_goals omega

/-- Базисный антидиагональный элемент `K_x = F_{x, comp x}` для произвольной чётной размерности `N`. -/
def K {N : Nat} (x : Fin N) : Mat N := F x (comp x)

theorem bracket_antisymm {N : Nat} (A B : Mat N) (i j : Fin N) :
    bracket A B i j = - bracket B A i j := by
  unfold bracket matSub; omega

/-- Перекрёстная скобка `[F_{x, y}, F_{comp y, x}] = K_y` при `⟨x⟩ ≠ ⟨y⟩`. -/
theorem bracket_F_cross1 {N : Nat} (hEven : N % 2 = 0) (x y : Fin N)
    (hxy : x ≠ y) (hxyc : x ≠ comp y) (i j : Fin N) :
    bracket (F x y) (F (comp y) x) i j = K y i j := by
  have hy_cy : y ≠ comp y := (comp_ne_self hEven y).symm
  rw [bracket_antisymm, bracket_F_adj (comp y) x y i j hxyc.symm hxy hy_cy.symm]
  unfold K; rw [F_antisymm y (comp y) i j]; omega

/-- Перекрёстная скобка `[F_{comp x, comp y}, F_{y, comp x}] = - K_y` при `⟨x⟩ ≠ ⟨y⟩`. -/
theorem bracket_F_cross2 {N : Nat} (hEven : N % 2 = 0) (x y : Fin N)
    (hxy : x ≠ y) (hxyc : x ≠ comp y) (i j : Fin N) :
    bracket (F (comp x) (comp y)) (F y (comp x)) i j = - K y i j := by
  have hy_cy : y ≠ comp y := (comp_ne_self hEven y).symm
  have hcxy : comp x ≠ comp y := fun h => hxy (comp_inj h)
  have hxy_c : comp x ≠ y := fun h => by
    have h' := congrArg comp h; rw [comp_comp] at h'; exact hxyc h'
  rw [bracket_antisymm, bracket_F_adj y (comp x) (comp y) i j hxy_c.symm hcxy hy_cy]
  unfold K; omega

/-- Уравнение (4) в матричной форме:
    `[H_s(x, y), H_t(y, comp x)] = (1 - s * t) K_x + (t - s) K_y`
    при условии, что `x, y, comp x, comp y` попарно различны. -/
theorem bracket_H_opp {N : Nat} (hEven : N % 2 = 0) (s t : Int) (x y : Fin N)
    (hxy : x ≠ y) (hxyc : x ≠ comp y) (i j : Fin N) :
    bracket (H s x y) (H t y (comp x)) i j =
      matAdd (matSmul (1 - s * t) (K x)) (matSmul (t - s) (K y)) i j := by
  have hx_cx : x ≠ comp x := (comp_ne_self hEven x).symm
  have hcxy : comp x ≠ comp y := fun h => hxy (comp_inj h)
  have hxy_c : comp x ≠ y := fun h => by
    have h' := congrArg comp h; rw [comp_comp] at h'; exact hxyc h'
  unfold H
  rw [comp_comp x]
  rw [bracket_add_left, bracket_add_right, bracket_add_right,
      bracket_smul_right, bracket_smul_left, bracket_smul_left, bracket_smul_right,
      bracket_F_adj x y (comp x) i j hxy hxy_c.symm hx_cx,
      bracket_F_cross1 hEven x y hxy hxyc i j,
      bracket_F_cross2 hEven x y hxy hxyc i j,
      bracket_F_adj (comp x) (comp y) x i j hcxy hxyc.symm hx_cx.symm]
  unfold K matAdd matSmul
  rw [F_antisymm x (comp x) i j]
  have h1 : (1 - s * t) * F x (comp x) i j = F x (comp x) i j + s * (t * -F x (comp x) i j) := by
    rw [Int.sub_mul, Int.one_mul, Int.mul_assoc, Int.mul_neg, Int.mul_neg]; omega
  have h2 : (t - s) * F y (comp y) i j = t * F y (comp y) i j + s * -F y (comp y) i j := by
    rw [Int.sub_mul, Int.mul_neg]; omega
  rw [h1, h2]
  omega

/-- Матричный вывод точного элемента `4 * K_x` из суммы двух скобок при `(s, t) = (1, -1)` и `(-1, 1)`. -/
theorem four_K_from_H_brackets {N : Nat} (hEven : N % 2 = 0) (x y : Fin N)
    (hxy : x ≠ y) (hxyc : x ≠ comp y) (i j : Fin N) :
    matAdd
      (bracket (H 1 x y) (H (-1) y (comp x)))
      (bracket (H (-1) x y) (H 1 y (comp x))) i j =
    matSmul 4 (K x) i j := by
  unfold matAdd
  rw [bracket_H_opp hEven 1 (-1) x y hxy hxyc i j,
      bracket_H_opp hEven (-1) 1 x y hxy hxyc i j]
  unfold matAdd matSmul
  omega

/-- Кососимметричность матрицы. -/
def IsSkew {N : Nat} (X : Mat N) : Prop := ∀ i j, X j i = - X i j

/-- Отражательная чётность относительно инволюции `comp` (`σ ∈ {1, -1}`). -/
def HasCompParity {N : Nat} (σ : Int) (X : Mat N) : Prop :=
  ∀ i j, X (comp i) (comp j) = σ * X i j

/-- Если кососимметричная матрица `C` имеет чётную отражательную симметрию `C (comp i) (comp j) = C i j`,
    то все её антидиагональные элементы равны нулю и `tauM m C = 0`. -/
theorem tauM_eq_zero_of_skew_even (m : Nat) (C : Mat (2 * m))
    (hSkew : IsSkew C) (hEven : HasCompParity 1 C) :
    tauM m C = 0 := by
  unfold tauM
  suffices ∀ r, sumNat r (fun u => if hu : u < 2 * m then C ⟨u, hu⟩ ⟨2 * m - 1 - u, by omega⟩ else 0) = 0 from this m
  intro r; induction r with
  | zero => rfl
  | succ k ih =>
    unfold sumNat; rw [ih, Int.zero_add]; dsimp only; split
    · rename_i hk
      have h1 := hEven ⟨k, hk⟩ ⟨2 * m - 1 - k, by omega⟩
      have h2 := hSkew ⟨k, hk⟩ ⟨2 * m - 1 - k, by omega⟩
      have hc1 : comp (⟨k, hk⟩ : Fin (2 * m)) = ⟨2 * m - 1 - k, by omega⟩ := rfl
      have hc2 : comp (⟨2 * m - 1 - k, by omega⟩ : Fin (2 * m)) = ⟨k, hk⟩ := by
        ext; simp [comp]; omega
      rw [hc1, hc2, Int.one_mul] at h1
      omega
    · rfl

/-- Если `u ≠ comp v`, то антидиагональные элементы `F u v k (2m - 1 - k)` равны нулю. -/
theorem F_antidiag_zero (m : Nat) (u v : Fin (2 * m)) (hvcu : v ≠ comp u)
    (k : Nat) (hk : k < 2 * m) :
    F u v ⟨k, hk⟩ ⟨2 * m - 1 - k, by omega⟩ = 0 := by
  unfold F
  have h1 : b2i ((u != v) && (u == (⟨k, hk⟩ : Fin (2 * m))) && (v == ⟨2 * m - 1 - k, by omega⟩)) = 0 := by
    by_cases hu : u = ⟨k, hk⟩
    · have hv : v ≠ ⟨2 * m - 1 - k, by omega⟩ := by intro h; apply hvcu; rw [hu, h]; ext; simp [comp]
      rw [fin_beq_false hv, bool_and_false]; rfl
    · rw [fin_beq_false hu, bool_and_false]; rfl
  have h2 : b2i ((u != v) && (v == (⟨k, hk⟩ : Fin (2 * m))) && (u == ⟨2 * m - 1 - k, by omega⟩)) = 0 := by
    by_cases hv : v = ⟨k, hk⟩
    · have hu : u ≠ ⟨2 * m - 1 - k, by omega⟩ := by intro h; apply hvcu; rw [hv, h]; ext; simp [comp]; omega
      rw [fin_beq_false hu, bool_and_false]; rfl
    · rw [fin_beq_false hv, bool_and_false]; rfl
  rw [h1, h2]; rfl

/-- На всех парных вращениях `H s x y` с `y ≠ comp x` след `tauM` тождественно равен нулю. -/
theorem tauM_H_eq_zero (m : Nat) (s : Int) (x y : Fin (2 * m))
    (hycx : y ≠ comp x) :
    tauM m (H s x y) = 0 := by
  have hcycx : comp y ≠ comp (comp x) := fun h => hycx (comp_inj h)
  unfold tauM H matAdd matSmul
  suffices ∀ r, sumNat r (fun u => if hu : u < 2 * m then
      F x y ⟨u, hu⟩ ⟨2 * m - 1 - u, by omega⟩ +
      s * F (comp x) (comp y) ⟨u, hu⟩ ⟨2 * m - 1 - u, by omega⟩ else 0) = 0 from this m
  intro r; induction r with
  | zero => rfl
  | succ k ih =>
    unfold sumNat; rw [ih, Int.zero_add]; dsimp only; split
    · rename_i hk
      rw [F_antidiag_zero m x y hycx k hk, F_antidiag_zero m (comp x) (comp y) hcycx k hk]
      omega
    · rfl

/-- Единичная матрица размера `N × N`. -/
def matOne (N : Nat) : Mat N := fun i j => if i = j then 1 else 0

/-- Антикоммутатор `{A, B} = A * B + B * A`. -/
def anticommutator {N : Nat} (A B : Mat N) : Mat N := matAdd (matMul A B) (matMul B A)

/-- Предикат: набор из `k` матриц порождает представление алгебры Клиффорда `Cl(k, 0)`. -/
def IsCliffordRep {N k : Nat} (Gamma : Fin k → Mat N) : Prop :=
  ∀ a b : Fin k, ∀ i j : Fin N,
    anticommutator (Gamma a) (Gamma b) i j =
      if a = b then matSmul 2 (matOne N) i j else 0

/-- Связь чётной подалгебры `Cl^0(k, 0)` с коммутаторами:
    произведение двух различных генераторов Клиффорда пропорционально их скобке Ли
    `2 * (Γ_a * Γ_b) = [Γ_a, Γ_b]` (без деления на 2). -/
theorem clifford_even_is_bracket {N k : Nat} (Gamma : Fin k → Mat N)
    (hCl : IsCliffordRep Gamma) (a b : Fin k) (hab : a ≠ b) (i j : Fin N) :
    matSmul 2 (matMul (Gamma a) (Gamma b)) i j = bracket (Gamma a) (Gamma b) i j := by
  have hanti := hCl a b i j
  split at hanti
  · contradiction
  · unfold anticommutator matAdd at hanti
    unfold bracket matSub matSmul
    omega

/-- Главный сертификат модуля `EvenClifford_01a_SumBase` для произвольного чётного `N = 2 * m` (`m >= 1`):
    1. Связь чётной подалгебры Клиффорда со скобками Ли: `2 * (Γ_a * Γ_b) = [Γ_a, Γ_b]`.
    2. Композиция парных вращений вдоль путей: `[H_s(x, y), H_t(y, z)] = H_{s*t}(x, z)` (Eq. 2).
    3. Выделение некомплементарных вращений без деления на 2: `H_+(x, y) + H_-(x, y) = 2 * F_{x, y}`.
    4. Формула для комплементарных концов и точный множитель 4:
       `[H_1(x, y), H_{-1}(y, comp x)] + [H_{-1}(x, y), H_1(y, comp x)] = 4 * K_x` (Eq. 4).
    5. Зануление следа `tauM` на парных генераторах `H_s(x, y)` (`y ≠ comp x`) и на чётных кососимметрических матрицах.
    6. Нижняя граница для всех `m >= 1` (всех чётных `n >= 4`): `tauM(2 * K_0) = 2 \not\equiv 0 (mod 4)`. -/
theorem even_clifford_theorem1_algebraic_certificate (m : Nat) (hm : 1 ≤ m) :
    (∀ (N k : Nat) (Gamma : Fin k → Mat N), IsCliffordRep Gamma →
      ∀ a b : Fin k, a ≠ b → ∀ i j,
      matSmul 2 (matMul (Gamma a) (Gamma b)) i j = bracket (Gamma a) (Gamma b) i j) ∧
    (∀ (s t : Int) (x y z : Fin (2 * m)),
      x ≠ y → x ≠ comp y → y ≠ z → y ≠ comp z → x ≠ z → x ≠ comp z →
      ∀ i j, bracket (H s x y) (H t y z) i j = H (s * t) x z i j) ∧
    (∀ (x y i j : Fin (2 * m)),
      matAdd (H 1 x y) (H (-1) x y) i j = matSmul 2 (F x y) i j) ∧
    (∀ (x y : Fin (2 * m)),
      x ≠ y → x ≠ comp y →
      ∀ i j, matAdd (bracket (H 1 x y) (H (-1) y (comp x)))
                    (bracket (H (-1) x y) (H 1 y (comp x))) i j = matSmul 4 (K x) i j) ∧
    (∀ (s : Int) (x y : Fin (2 * m)), y ≠ comp x → tauM m (H s x y) = 0) ∧
    (¬ TauMod4M m (matSmul 2 (K0 m))) :=
  ⟨fun N k Gamma hCl a b hab i j =>
     clifford_even_is_bracket Gamma hCl a b hab i j,
   fun s t x y z hxy hxyc hyz hyzc hxz hxzc i j =>
     bracket_H_path (by omega) s t x y z hxy hxyc hyz hyzc hxz hxzc i j,
   fun x y i j =>
     H_plus_add_H_minus x y i j,
   fun x y hxy hxyc i j =>
     four_K_from_H_brackets (by omega) x y hxy hxyc i j,
   fun s x y hycx =>
     tauM_H_eq_zero m s x y hycx,
   two_K0_fails_tauM m hm⟩

/-- Усиленный инвариант решётки `L_n` для чётной размерности `2 * m`:
    1) `X = Xp + Xm`, где `Xp` имеет чётность `+1`, а `Xm` — чётность `-1`;
    2) обе компоненты кососимметричны;
    3) антидиагональные элементы `Xm` чётны (`Xm u (comp u) % 2 = 0`);
    4) антидиагональный след `tauM m Xm` делится на 4. -/
def InLatticeInv (m : Nat) (X : Mat (2 * m)) : Prop :=
  ∃ (Xp Xm : Mat (2 * m)),
    (∀ i j, X i j = Xp i j + Xm i j) ∧
    IsSkew Xp ∧ IsSkew Xm ∧
    HasCompParity 1 Xp ∧ HasCompParity (-1) Xm ∧
    (∀ u : Fin (2 * m), Xm u (comp u) % 2 = 0) ∧
    TauMod4M m Xm

/-- Из инварианта `InLatticeInv m X` следует, что `tauM m X % 4 = 0` (`TauMod4M m X`),
    поскольку симметричная часть `Xp` даёт нулевой вклад (`tauM_eq_zero_of_skew_even`). -/
theorem tauMod4M_of_inLatticeInv (m : Nat) (X : Mat (2 * m))
    (hInv : InLatticeInv m X) :
    TauMod4M m X := by
  rcases hInv with ⟨Xp, Xm, hdecomp, hSkewP, _, hParP, _, _, hTauM⟩
  have hXeq : X = matAdd Xp Xm := by
    funext i j
    exact hdecomp i j
  unfold TauMod4M at hTauM ⊢
  rw [hXeq, tauM_add, tauM_eq_zero_of_skew_even m Xp hSkewP hParP, Int.zero_add]
  exact hTauM

/-- Симметрия элементарного генератора относительно инволюции `comp`. -/
theorem F_comp_symm {N : Nat} (a b i j : Fin N) :
    F a b (comp i) (comp j) = F (comp a) (comp b) i j := by
  unfold F
  have h1 : ∀ u : Fin N, (u == comp i) = (comp u == i) := by
    intro u; by_cases hu : u = comp i
    · subst hu; rw [comp_comp, fin_beq_true rfl, fin_beq_true rfl]
    · rw [fin_beq_false hu, fin_beq_false (fun h => hu (by rw [← h, comp_comp]))]
  have h2 : ∀ v : Fin N, (v == comp j) = (comp v == j) := by
    intro v; by_cases hv : v = comp j
    · subst hv; rw [comp_comp, fin_beq_true rfl, fin_beq_true rfl]
    · rw [fin_beq_false hv, fin_beq_false (fun h => hv (by rw [← h, comp_comp]))]
  have h3 : (a != b) = (comp a != comp b) := by
    by_cases hab : a = b
    · subst hab; change (!(a == a)) = (!(comp a == comp a)); rw [fin_beq_true rfl, fin_beq_true rfl]
    · rw [fin_bne_true hab, fin_bne_true (fun h => hab (comp_inj h))]
  rw [h1 a, h2 b, h1 b, h2 a, h3]

/-- Базовые свойства матрицы `H s x y` при `s ∈ {1, -1}`: кососимметричность и отражательная чётность. -/
theorem H_skew_and_parity {N : Nat} (s : Int) (hs : s * s = 1) (x y : Fin N) :
    IsSkew (H s x y) ∧ HasCompParity s (H s x y) := by
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · unfold H matAdd matSmul
    rw [F_skew x y i j, F_skew (comp x) (comp y) i j, Int.mul_neg]; omega
  · unfold H matAdd matSmul
    rw [F_comp_symm x y i j, F_comp_symm (comp x) (comp y) i j, comp_comp x, comp_comp y]
    rw [Int.mul_add, ← Int.mul_assoc s s, hs, Int.one_mul, Int.add_comm]

/-- База индукции (чётный знак): генератор `H 1 x y` принадлежит инварианту `InLatticeInv m`. -/
theorem inLatticeInv_H_plus (m : Nat) (x y : Fin (2 * m)) :
    InLatticeInv m (H 1 x y) := by
  have ⟨hSkew, hPar⟩ := H_skew_and_parity 1 rfl x y
  refine ⟨H 1 x y, fun _ _ => 0, fun i j => (Int.add_zero _).symm, hSkew, ?_, hPar, ?_, ?_, ?_⟩
  · intro i j; rfl
  · intro i j; rfl
  · intro u; rfl
  · unfold TauMod4M tauM
    suffices ∀ r, sumNat r (fun u => if _ : u < 2 * m then (0 : Int) else 0) = 0 by
      rw [this m]; rfl
    intro r; induction r with
    | zero => rfl
    | succ k ih => unfold sumNat; rw [ih]; dsimp only; split <;> rfl

/-- На антидиагонали `(u, comp u)` генератор `H s x y` равен нулю при `y ≠ comp x`. -/
theorem H_antidiag_zero {N : Nat} (s : Int) (x y : Fin N)
    (hycx : y ≠ comp x) (u : Fin N) :
    H s x y u (comp u) = 0 := by
  have hF : ∀ a b : Fin N, b ≠ comp a → F a b u (comp u) = 0 := by
    intro a b hba; unfold F
    have h1 : ((a != b) && (a == u) && (b == comp u)) = false := by
      by_cases hau : a = u
      · subst hau; simp [fin_beq_false hba]
      · simp [fin_beq_false hau]
    have h2 : ((a != b) && (b == u) && (a == comp u)) = false := by
      by_cases hbu : b = u
      · subst hbu; have hau : a ≠ comp b := fun h => hba (by rw [h, comp_comp])
        simp [fin_beq_false hau]
      · simp [fin_beq_false hbu]
    rw [h1, h2]; rfl
  unfold H matAdd matSmul
  rw [hF x y hycx, hF (comp x) (comp y) (fun h => hycx (comp_inj h))]
  omega


/-- База индукции (нечётный знак): генератор `H (-1) x y` (при `y ≠ comp x`) удовлетворяет `InLatticeInv m`. -/
theorem inLatticeInv_H_minus (m : Nat) (x y : Fin (2 * m)) (hycx : y ≠ comp x) :
    InLatticeInv m (H (-1) x y) := by
  have ⟨hSkew, hPar⟩ := H_skew_and_parity (-1) rfl x y
  refine ⟨fun _ _ => 0, H (-1) x y, fun i j => (Int.zero_add _).symm, ?_, hSkew, ?_, hPar, ?_, ?_⟩
  · intro i j; rfl
  · intro i j; rfl
  · intro u; rw [H_antidiag_zero (-1) x y hycx u]; rfl
  · unfold TauMod4M tauM
    suffices ∀ r, sumNat r (fun u => if hu : u < 2 * m then
        H (-1) x y ⟨u, hu⟩ ⟨2 * m - 1 - u, by omega⟩ else 0) = 0 by rw [this m]; rfl
    intro r; induction r with
    | zero => rfl
    | succ k ih =>
      unfold sumNat; rw [ih]; dsimp only; split
      · rename_i hk
        have hcomp : (⟨2 * m - 1 - k, by omega⟩ : Fin (2 * m)) = comp ⟨k, hk⟩ := by
          ext; simp [comp]
        rw [hcomp, H_antidiag_zero (-1) x y hycx ⟨k, hk⟩]; rfl
      · rfl

/-- Кососимметричность и отражательная чётность сохраняются при сложении матриц. -/
theorem skew_and_parity_add {N : Nat} {σ : Int} {A B : Mat N}
    (hAs : IsSkew A) (hBs : IsSkew B)
    (hAp : HasCompParity σ A) (hBp : HasCompParity σ B) :
    IsSkew (matAdd A B) ∧ HasCompParity σ (matAdd A B) := by
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · unfold matAdd; rw [hAs i j, hBs i j]; omega
  · unfold matAdd; rw [hAp i j, hBp i j, Int.mul_add]

/-- Замкнутость инварианта `InLatticeInv m` относительно сложения матриц. -/
theorem inLatticeInv_add (m : Nat) (A B : Mat (2 * m))
    (hA : InLatticeInv m A) (hB : InLatticeInv m B) :
    InLatticeInv m (matAdd A B) := by
  rcases hA with ⟨Ap, Am, hAd, hAsP, hAsM, hApP, hApM, hAeM, hAtM⟩
  rcases hB with ⟨Bp, Bm, hBd, hBsP, hBsM, hBpP, hBpM, hBeM, hBtM⟩
  have ⟨hP_s, hP_p⟩ := skew_and_parity_add hAsP hBsP hApP hBpP
  have ⟨hM_s, hM_p⟩ := skew_and_parity_add hAsM hBsM hApM hBpM
  refine ⟨matAdd Ap Bp, matAdd Am Bm, fun i j => ?_, hP_s, hM_s, hP_p, hM_p, fun u => ?_, ?_⟩
  · unfold matAdd; rw [hAd i j, hBd i j]; omega
  · unfold matAdd; have h1 := hAeM u; have h2 := hBeM u; omega
  · unfold TauMod4M at hAtM hBtM ⊢
    rw [tauM_add]; omega

/-- Кососимметричность и отражательная чётность сохраняются при умножении на целое число. -/
theorem skew_and_parity_smul {N : Nat} {σ : Int} (c : Int) {A : Mat N}
    (hAs : IsSkew A) (hAp : HasCompParity σ A) :
    IsSkew (matSmul c A) ∧ HasCompParity σ (matSmul c A) := by
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · unfold matSmul; rw [hAs i j, Int.mul_neg]
  · unfold matSmul; rw [hAp i j, ← Int.mul_assoc, Int.mul_comm c σ, Int.mul_assoc]

/-- Замкнутость инварианта `InLatticeInv m` относительно умножения на целое число и разности. -/
theorem inLatticeInv_smul (m : Nat) (c : Int) (A : Mat (2 * m))
    (hA : InLatticeInv m A) :
    InLatticeInv m (matSmul c A) := by
  rcases hA with ⟨Ap, Am, hAd, hAsP, hAsM, hApP, hApM, hAeM, hAtM⟩
  have ⟨hP_s, hP_p⟩ := skew_and_parity_smul c hAsP hApP
  have ⟨hM_s, hM_p⟩ := skew_and_parity_smul c hAsM hApM
  refine ⟨matSmul c Ap, matSmul c Am, fun i j => ?_, hP_s, hM_s, hP_p, hM_p, fun u => ?_, ?_⟩
  · unfold matSmul; rw [hAd i j, Int.mul_add]
  · unfold matSmul; rw [Int.mul_emod, hAeM u, Int.mul_zero, Int.zero_emod]
  · unfold TauMod4M at hAtM ⊢
    rw [tauM_smul, Int.mul_emod, hAtM, Int.mul_zero, Int.zero_emod]

theorem inLatticeInv_sub (m : Nat) (A B : Mat (2 * m))
    (hA : InLatticeInv m A) (hB : InLatticeInv m B) :
    InLatticeInv m (matSub A B) := by
  have hSub : matSub A B = matAdd A (matSmul (-1) B) := by
    funext i j; unfold matSub matAdd matSmul; omega
  rw [hSub]
  exact inLatticeInv_add m A (matSmul (-1) B) hA (inLatticeInv_smul m (-1) B hB)

/-- Вспомогательное тождество: сумма произведения транспонированных элементов. -/
theorem sumNat_mul_symm {N : Nat} (A B : Mat N) (i j : Fin N)
    (hAs : IsSkew A) (hBs : IsSkew B) (r : Nat) :
    sumNat r (fun k => if hk : k < N then A j ⟨k, hk⟩ * B ⟨k, hk⟩ i else 0) =
    sumNat r (fun k => if hk : k < N then B i ⟨k, hk⟩ * A ⟨k, hk⟩ j else 0) := by
  induction r with
  | zero => rfl
  | succ k ih =>
    unfold sumNat; rw [ih]; dsimp only; split
    · rename_i hk
      rw [hAs j ⟨k, hk⟩, hBs ⟨k, hk⟩ i, Int.neg_mul_neg, Int.mul_comm]
    · rfl

/-- Коммутатор двух кососимметрических матриц кососимметричен. -/
theorem bracket_isSkew {N : Nat} {A B : Mat N}
    (hAs : IsSkew A) (hBs : IsSkew B) :
    IsSkew (bracket A B) := by
  intro i j
  unfold bracket matSub matMul
  rw [sumNat_mul_symm A B i j hAs hBs N, sumNat_mul_symm B A i j hBs hAs N]
  omega

/-- Вспомогательное тождество: выделение первого слагаемого суммы `sumNat (r + 1) f`. -/
theorem sumNat_succ_shift (f : Nat → Int) (r : Nat) :
    sumNat (r + 1) f = f 0 + sumNat r (fun k => f (k + 1)) := by
  induction r with
  | zero => unfold sumNat; unfold sumNat; rw [Int.zero_add, Int.add_zero]
  | succ k ih =>
    unfold sumNat
    rw [ih, Int.add_assoc]

/-- Разворот порядка суммирования: `sumNat r (fun k => f (r - 1 - k)) = sumNat r f`. -/
theorem sumNat_rev (f : Nat → Int) (r : Nat) :
    sumNat r (fun k => f (r - 1 - k)) = sumNat r f := by
  induction r with
  | zero => rfl
  | succ k ih =>
    rw [sumNat_succ_shift (fun j => f (k + 1 - 1 - j)) k]
    have h0 : f (k + 1 - 1 - 0) = f k := congrArg f (by omega)
    have hsh : (fun j => f (k + 1 - 1 - (j + 1))) = (fun j => f (k - 1 - j)) :=
      funext fun j => congrArg f (by omega)
    rw [h0, hsh, ih, Int.add_comm]
    rfl

/-- Вспомогательное тождество для произведения матриц с отражательной чётностью `σA, σB`:
    сумма по отражённым индексам равна произведению на `σA * σB`. -/
theorem sumNat_mul_comp {N : Nat} (σA σB : Int) (A B : Mat N) (i j : Fin N)
    (hAp : HasCompParity σA A) (hBp : HasCompParity σB B) (r : Nat) :
    sumNat r (fun k => if hk : k < N then
        A (comp i) (comp ⟨k, hk⟩) * B (comp ⟨k, hk⟩) (comp j) else 0) =
    (σA * σB) * sumNat r (fun k => if hk : k < N then A i ⟨k, hk⟩ * B ⟨k, hk⟩ j else 0) := by
  induction r with
  | zero => unfold sumNat; rw [Int.mul_zero]
  | succ k ih =>
    unfold sumNat; rw [ih]; dsimp only; split
    · rename_i hk
      rw [hAp i ⟨k, hk⟩, hBp ⟨k, hk⟩ j, Int.mul_add]
      have hmul : (σA * A i ⟨k, hk⟩) * (σB * B ⟨k, hk⟩ j) =
          (σA * σB) * (A i ⟨k, hk⟩ * B ⟨k, hk⟩ j) := by
        rw [Int.mul_assoc, Int.mul_left_comm (A i ⟨k, hk⟩) σB, ← Int.mul_assoc]
      rw [hmul]
    · rw [Int.mul_add, Int.mul_zero]

/-- Отражательная чётность произведения и коммутатора матриц равна `σA * σB`. -/
theorem matMul_hasCompParity {N : Nat} {σA σB : Int} {A B : Mat N}
    (hAp : HasCompParity σA A) (hBp : HasCompParity σB B) :
    HasCompParity (σA * σB) (matMul A B) := by
  intro i j
  unfold matMul
  let f : Nat → Int := fun k => if hk : k < N then A (comp i) ⟨k, hk⟩ * B ⟨k, hk⟩ (comp j) else 0
  let g : Nat → Int := fun k => if hk : k < N then
      A (comp i) (comp ⟨k, hk⟩) * B (comp ⟨k, hk⟩) (comp j) else 0
  have hfg : ∀ k, k < N → f (N - 1 - k) = g k := by
    intro k hk
    have hk1 : N - 1 - k < N := by omega
    dsimp only [f, g]
    simp only [hk1, hk, ↓reduceDIte]

    have hcomp : comp ⟨k, hk⟩ = ⟨N - 1 - k, hk1⟩ := by ext; simp [comp]
    rw [hcomp]
  have hsum_eq : ∀ m, m ≤ N → sumNat m (fun k => f (N - 1 - k)) = sumNat m g := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [sumNat]
      rw [ih (by omega), hfg m (by omega)]
  have hrev : sumNat N f = sumNat N g := by
    rw [← sumNat_rev f N]
    exact hsum_eq N (Nat.le_refl N)
  change sumNat N f = _
  rw [hrev, sumNat_mul_comp σA σB A B i j hAp hBp N]

theorem bracket_hasCompParity {N : Nat} {σA σB : Int} {A B : Mat N}
    (hAp : HasCompParity σA A) (hBp : HasCompParity σB B) :
    HasCompParity (σA * σB) (bracket A B) := by
  intro i j
  have h1 := matMul_hasCompParity hAp hBp i j
  have h2 := matMul_hasCompParity hBp hAp i j
  unfold bracket matSub
  rw [h1, h2, Int.mul_comm σB σA, Int.mul_sub]

/-- Антидиагональный элемент произведения `A * B` при противоположных чётностях (`+1` и `-1`):
    `(A * B)_{u, comp u} = - (B * A)_{u, comp u}`, откуда `[A, B]_{u, comp u} = 2 * (A * B)_{u, comp u}`
    (всегда чётно). -/
theorem matMul_antidiag_opp {N : Nat} (A B : Mat N) (u : Fin N)
    (hAs : IsSkew A) (hBs : IsSkew B)
    (hAp : HasCompParity 1 A) (hBp : HasCompParity (-1) B) :
    matMul A B u (comp u) = - matMul B A u (comp u) := by
  have h1 := matMul_hasCompParity hAp hBp u (comp u)
  rw [comp_comp u, Int.one_mul] at h1
  have h2 := bracket_isSkew hAs hBs u (comp u)
  unfold bracket matSub at h2
  have h3 := sumNat_mul_symm A B u (comp u) hAs hBs N
  have h4 := sumNat_mul_symm B A u (comp u) hBs hAs N
  change sumNat N (fun k => if hk : k < N then A u ⟨k, hk⟩ * B ⟨k, hk⟩ (comp u) else 0) =
         - sumNat N (fun k => if hk : k < N then B u ⟨k, hk⟩ * A ⟨k, hk⟩ (comp u) else 0)
  have hBA_comp : matMul B A (comp u) u = matMul A B u (comp u) := by
    unfold matMul; exact h4
  have hAB_comp : matMul A B (comp u) u = matMul B A u (comp u) := by
    unfold matMul; exact h3
  have hdiff : matMul A B (comp u) u - matMul B A (comp u) u =
               - (matMul A B u (comp u) - matMul B A u (comp u)) := by
    rw [hAB_comp, hBA_comp]; omega
  unfold matMul at h1 hdiff
  omega

/-- Антидиагональ смешанного коммутатора: `[A, B]_{u, comp u} = 2 * (A * B)_{u, comp u}`. -/
theorem bracket_antidiag_opp {N : Nat} (A B : Mat N) (u : Fin N)
    (hAs : IsSkew A) (hBs : IsSkew B)
    (hAp : HasCompParity 1 A) (hBp : HasCompParity (-1) B) :
    bracket A B u (comp u) = 2 * matMul A B u (comp u) := by
  have h := matMul_antidiag_opp A B u hAs hBs hAp hBp
  unfold bracket matSub
  omega

/-- След по антидиагонали для смешанного коммутатора равен `2 * tauM m (A * B)`. -/
theorem tauM_bracket_opp (m : Nat) (A B : Mat (2 * m))
    (hAs : IsSkew A) (hBs : IsSkew B)
    (hAp : HasCompParity 1 A) (hBp : HasCompParity (-1) B) :
    tauM m (bracket A B) = 2 * tauM m (matMul A B) := by
  unfold tauM
  suffices ∀ r, sumNat r (fun u => if hu : u < 2 * m then
      bracket A B ⟨u, hu⟩ ⟨2 * m - 1 - u, by omega⟩ else 0) =
    2 * sumNat r (fun u => if hu : u < 2 * m then
      matMul A B ⟨u, hu⟩ ⟨2 * m - 1 - u, by omega⟩ else 0) from this m
  intro r; induction r with
  | zero => unfold sumNat; rw [Int.mul_zero]
  | succ k ih =>
    unfold sumNat; rw [ih, Int.mul_add]; dsimp only; split
    · rename_i hk
      have hcomp : (⟨2 * m - 1 - k, by omega⟩ : Fin (2 * m)) = comp ⟨k, hk⟩ := by
        ext; simp [comp]
      rw [hcomp, bracket_antidiag_opp A B ⟨k, hk⟩ hAs hBs hAp hBp]
    · rw [Int.mul_zero]

/-- Тождества для слагаемых `T(u, k) = A_{u, k} * B_{k, comp u}`:
    1) антисимметрия на верхней половине: `T(v, u) = - T(u, v)` и `T(u, u) = 0`;
    2) симметрия на нижней половине: `T(v, comp u) = T(u, comp v)` и `T(u, comp u) = 0`. -/
theorem term_antidiag_identities {N : Nat} (A B : Mat N) (u v : Fin N)
    (hAs : IsSkew A) (hBs : IsSkew B)
    (hAp : HasCompParity 1 A) (hBp : HasCompParity (-1) B) :
    (A v u * B u (comp v) = - (A u v * B v (comp u))) ∧
    (A u u * B u (comp u) = 0) ∧
    (A v (comp u) * B (comp u) (comp v) = A u (comp v) * B (comp v) (comp u)) ∧
    (A u (comp u) * B (comp u) (comp u) = 0) := by
  have hB1 : B u (comp v) = B v (comp u) := by
    calc B u (comp v)
      _ = - B (comp v) u := hBs (comp v) u
      _ = - B (comp v) (comp (comp u)) := by rw [comp_comp u]
      _ = - ((-1) * B v (comp u)) := by rw [hBp v (comp u)]
      _ = B v (comp u) := by omega
  have h1 : A v u * B u (comp v) = - (A u v * B v (comp u)) := by
    calc A v u * B u (comp v)
      _ = (- A u v) * B v (comp u) := by rw [hAs u v, hB1]
      _ = - (A u v * B v (comp u)) := Int.neg_mul _ _
  have h2 : A u u * B u (comp u) = 0 := by
    have h := hAs u u
    have hu : A u u = 0 := by omega
    rw [hu, Int.zero_mul]
  have h3 : A v (comp u) * B (comp u) (comp v) = A u (comp v) * B (comp v) (comp u) := by
    have hA1 : A v (comp u) = - A u (comp v) := by
      calc A v (comp u)
        _ = A (comp (comp v)) (comp u) := by rw [comp_comp v]
        _ = 1 * A (comp v) u := hAp (comp v) u
        _ = 1 * (- A u (comp v)) := by rw [hAs u (comp v)]
        _ = - A u (comp v) := by omega
    calc A v (comp u) * B (comp u) (comp v)
      _ = (- A u (comp v)) * (- B (comp v) (comp u)) := by rw [hA1, hBs (comp v) (comp u)]
      _ = A u (comp v) * B (comp v) (comp u) := Int.neg_mul_neg _ _
  have h4 : A u (comp u) * B (comp u) (comp u) = 0 := by
    have h := hBs (comp u) (comp u)
    have hcu : B (comp u) (comp u) = 0 := by omega
    rw [hcu, Int.mul_zero]
  exact ⟨h1, h2, h3, h4⟩


/-- Двойная сумма по квадрату `r × r`:
    если `g v u = - g u v` и `g u u = 0`, то сумма равна `0`;
    если `g v u = g u v` и `g u u = 0`, то сумма чётна (`% 2 = 0`). -/
theorem double_sumNat_parity (g : Nat → Nat → Int) (r : Nat) :
    ((∀ u v, g v u = - g u v) → (∀ u, g u u = 0) →
      sumNat r (fun u => sumNat r (fun v => g u v)) = 0) ∧
    ((∀ u v, g v u = g u v) → (∀ u, g u u = 0) →
      sumNat r (fun u => sumNat r (fun v => g u v)) % 2 = 0) := by
  induction r with
  | zero => refine ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | succ k ih =>
    have hrow : ∀ m, sumNat m (fun u => sumNat k (fun v => g u v) + g u k) =
        sumNat m (fun u => sumNat k (fun v => g u v)) + sumNat m (fun u => g u k) := by
      intro m
      induction m with
      | zero => rfl
      | succ j ihj =>
        simp only [sumNat]
        rw [ihj]
        omega
    have hsplit : sumNat (k + 1) (fun u => sumNat (k + 1) (fun v => g u v)) =
        sumNat k (fun u => sumNat k (fun v => g u v)) +
        sumNat k (fun u => g u k) + sumNat k (fun v => g k v) + g k k := by
      calc sumNat (k + 1) (fun u => sumNat (k + 1) (fun v => g u v))
        _ = sumNat k (fun u => sumNat (k + 1) (fun v => g u v)) +
            sumNat (k + 1) (fun v => g k v) := by simp only [sumNat]
        _ = sumNat k (fun u => sumNat k (fun v => g u v) + g u k) +
            (sumNat k (fun v => g k v) + g k k) := by simp only [sumNat]
        _ = (sumNat k (fun u => sumNat k (fun v => g u v)) + sumNat k (fun u => g u k)) +
            (sumNat k (fun v => g k v) + g k k) := by rw [hrow k]
        _ = sumNat k (fun u => sumNat k (fun v => g u v)) +
            sumNat k (fun u => g u k) + sumNat k (fun v => g k v) + g k k := by omega
    refine ⟨fun hanti hdiag => ?_, fun hsym hdiag => ?_⟩
    · rw [hsplit, ih.1 hanti hdiag, hdiag k]
      have hcol_aux : ∀ m, sumNat m (fun v => g k v) = - sumNat m (fun u => g u k) := by
        intro m
        induction m with
        | zero => rfl
        | succ j ihj =>
          simp only [sumNat]
          rw [ihj, hanti j k]
          omega
      rw [hcol_aux k]
      omega
    · rw [hsplit, hdiag k]
      have h1 := ih.2 hsym hdiag
      have hcol_aux : ∀ m, sumNat m (fun v => g k v) = sumNat m (fun u => g u k) := by
        intro m
        induction m with
        | zero => rfl
        | succ j ihj =>
          simp only [sumNat]
          rw [ihj, hsym j k]
      rw [hcol_aux k]
      omega

/-- Разбиение суммы на отрезке `[0, 2 * m)` на верхнюю половину `[0, m)`
    и отражённую нижнюю половину `2 * m - 1 - v` (`v < m`). -/
theorem sumNat_two_mul_split (f : Nat → Int) (m : Nat) :
    sumNat (2 * m) f = sumNat m f + sumNat m (fun v => f (2 * m - 1 - v)) := by
  have hadd : ∀ a b, sumNat (a + b) f = sumNat a f + sumNat b (fun v => f (a + v)) := by
    intro a b; induction b with
    | zero => unfold sumNat; rw [Nat.add_zero, Int.add_zero]
    | succ k ih =>
      have h1 : a + (k + 1) = (a + k) + 1 := by omega
      rw [h1]; simp only [sumNat]; rw [ih]; omega
  have hcongr : ∀ {g₁ g₂ : Nat → Int} {n : Nat},
      (∀ v, v < n → g₁ v = g₂ v) → sumNat n g₁ = sumNat n g₂ := by
    intro g₁ g₂ n
    induction n with
    | zero => intro _; rfl
    | succ k ih =>
      intro h
      simp only [sumNat]
      rw [ih (fun i hi => h i (by omega)), h k (by omega)]
  have h2m : 2 * m = m + m := by omega
  rw [h2m, hadd m m]
  congr 1
  rw [← sumNat_rev (fun v => f (m + v)) m]
  exact hcongr (fun v hv => congrArg f (by omega))

/-- След антидиагонального произведения `tauM m (A * B)` чётен, а след смешанного коммутатора
    `tauM m [A, B]` делится на 4 (`TauMod4M m (bracket A B)`). -/
theorem tauM_bracket_opp_mod4 (m : Nat) (A B : Mat (2 * m))
    (hAs : IsSkew A) (hBs : IsSkew B)
    (hAp : HasCompParity 1 A) (hBp : HasCompParity (-1) B) :
    TauMod4M m (bracket A B) := by
  have heven : tauM m (matMul A B) % 2 = 0 := by
    let g1 : Nat → Nat → Int := fun u v =>
      if hu : u < m then if hv : v < m then
        A ⟨u, by omega⟩ ⟨v, by omega⟩ * B ⟨v, by omega⟩ (comp ⟨u, by omega⟩)
      else 0 else 0
    let g2 : Nat → Nat → Int := fun u v =>
      if hu : u < m then if hv : v < m then
        A ⟨u, by omega⟩ (comp ⟨v, by omega⟩) * B (comp ⟨v, by omega⟩) (comp ⟨u, by omega⟩)
      else 0 else 0
    have hsplit_tau : tauM m (matMul A B) =
        sumNat m (fun u => sumNat m (g1 u)) + sumNat m (fun u => sumNat m (g2 u)) := by
      unfold tauM matMul
      have hrow : ∀ r, r ≤ m →
          sumNat r (fun u => if hu : u < 2 * m then
            sumNat (2 * m) (fun k => if hk : k < 2 * m then
              A ⟨u, hu⟩ ⟨k, hk⟩ * B ⟨k, hk⟩ ⟨2 * m - 1 - u, by omega⟩ else 0) else 0) =
          sumNat r (fun u => sumNat m (g1 u)) + sumNat r (fun u => sumNat m (g2 u)) := by
        intro r hr; induction r with
        | zero => rfl
        | succ k ih =>
          simp only [sumNat]; rw [ih (by omega), dite_eq_left (by omega)]
          rw [sumNat_two_mul_split _ m]
          have hs1 : sumNat m (fun v => if hv : v < 2 * m then
              A ⟨k, by omega⟩ ⟨v, hv⟩ * B ⟨v, hv⟩ ⟨2 * m - 1 - k, by omega⟩ else 0) =
              sumNat m (g1 k) := by
            suffices ∀ j, j ≤ m → sumNat j (fun v => if hv : v < 2 * m then
                A ⟨k, by omega⟩ ⟨v, hv⟩ * B ⟨v, hv⟩ ⟨2 * m - 1 - k, by omega⟩ else 0) =
                sumNat j (g1 k) from this m (Nat.le_refl m)
            intro j hj; induction j with
            | zero => rfl
            | succ l ihl =>
              simp only [sumNat]; rw [ihl (by omega), dite_eq_left (by omega)]
              dsimp only [g1]; rw [dite_eq_left (by omega), dite_eq_left (by omega)]
              have hc : (⟨2 * m - 1 - k, by omega⟩ : Fin (2 * m)) = comp ⟨k, by omega⟩ := rfl
              rw [hc]
          have hs2 : sumNat m (fun v => if hv : 2 * m - 1 - v < 2 * m then
              A ⟨k, by omega⟩ ⟨2 * m - 1 - v, hv⟩ * B ⟨2 * m - 1 - v, hv⟩ ⟨2 * m - 1 - k, by omega⟩ else 0) =
              sumNat m (g2 k) := by
            suffices ∀ j, j ≤ m → sumNat j (fun v => if hv : 2 * m - 1 - v < 2 * m then
                A ⟨k, by omega⟩ ⟨2 * m - 1 - v, hv⟩ * B ⟨2 * m - 1 - v, hv⟩ ⟨2 * m - 1 - k, by omega⟩ else 0) =
                sumNat j (g2 k) from this m (Nat.le_refl m)
            intro j hj; induction j with
            | zero => rfl
            | succ l ihl =>
              simp only [sumNat]; rw [ihl (by omega), dite_eq_left (by omega)]
              dsimp only [g2]; rw [dite_eq_left (by omega), dite_eq_left (by omega)]
              have hc1 : (⟨2 * m - 1 - l, by omega⟩ : Fin (2 * m)) = comp ⟨l, by omega⟩ := rfl
              have hc2 : (⟨2 * m - 1 - k, by omega⟩ : Fin (2 * m)) = comp ⟨k, by omega⟩ := rfl
              rw [hc1, hc2]
          rw [hs1, hs2]; omega
      exact hrow m (Nat.le_refl m)
    have hg1_zero : sumNat m (fun u => sumNat m (g1 u)) = 0 := by
      refine (double_sumNat_parity g1 m).1 (fun u v => ?_) (fun u => ?_)
      · dsimp only [g1]
        by_cases hu : u < m <;> by_cases hv : v < m
        · rw [dite_eq_left hv, dite_eq_left hu, dite_eq_left hu, dite_eq_left hv]
          exact (term_antidiag_identities A B ⟨u, by omega⟩ ⟨v, by omega⟩ hAs hBs hAp hBp).1
        · simp [hu, hv]
        · simp [hu, hv]
        · simp [hu, hv]
      · dsimp only [g1]; by_cases hu : u < m
        · rw [dite_eq_left hu, dite_eq_left hu]
          exact (term_antidiag_identities A B ⟨u, by omega⟩ ⟨u, by omega⟩ hAs hBs hAp hBp).2.1
        · simp [hu]
    have hg2_even : sumNat m (fun u => sumNat m (g2 u)) % 2 = 0 := by
      refine (double_sumNat_parity g2 m).2 (fun u v => ?_) (fun u => ?_)
      · dsimp only [g2]
        by_cases hu : u < m <;> by_cases hv : v < m
        · rw [dite_eq_left hv, dite_eq_left hu, dite_eq_left hu, dite_eq_left hv]
          exact (term_antidiag_identities A B ⟨u, by omega⟩ ⟨v, by omega⟩ hAs hBs hAp hBp).2.2.1
        · simp [hu, hv]
        · simp [hu, hv]
        · simp [hu, hv]
      · dsimp only [g2]; by_cases hu : u < m
        · rw [dite_eq_left hu, dite_eq_left hu]
          exact (term_antidiag_identities A B ⟨u, by omega⟩ ⟨u, by omega⟩ hAs hBs hAp hBp).2.2.2
        · simp [hu]
    rw [hsplit_tau, hg1_zero, Int.zero_add]
    exact hg2_even
  unfold TauMod4M
  rw [tauM_bracket_opp m A B hAs hBs hAp hBp]
  omega

/-- Главная теорема замкнутости: инвариант `InLatticeInv m` сохраняется при взятии
    коммутатора Ли `[A, B]` для любой чётной размерности `2 * m`. -/
theorem inLatticeInv_bracket (m : Nat) (A B : Mat (2 * m))
    (hA : InLatticeInv m A) (hB : InLatticeInv m B) :
    InLatticeInv m (bracket A B) := by
  rcases hA with ⟨Ap, Am, hAd, hAsP, hAsM, hApP, hApM, _, _⟩
  rcases hB with ⟨Bp, Bm, hBd, hBsP, hBsM, hBpP, hBpM, _, _⟩
  have hAeq : A = matAdd Ap Am := by funext i j; exact hAd i j
  have hBeq : B = matAdd Bp Bm := by funext i j; exact hBd i j
  have hbilin : ∀ i j, bracket A B i j =
      matAdd (bracket Ap Bp) (bracket Am Bm) i j +
      matAdd (bracket Ap Bm) (bracket Am Bp) i j := by
    intro i j; rw [hAeq, hBeq, bracket_add_left, bracket_add_right, bracket_add_right]
    unfold matAdd; omega
  have hP1 := bracket_hasCompParity hApP hBpP; rw [Int.one_mul] at hP1
  have hP2 := bracket_hasCompParity hApM hBpM
  have hP2_one : HasCompParity 1 (bracket Am Bm) := by
    intro i j; have h := hP2 i j; omega
  have hM1 := bracket_hasCompParity hApP hBpM; rw [Int.one_mul] at hM1
  have hM2 := bracket_hasCompParity hApM hBpP; rw [Int.mul_one] at hM2
  have ⟨hP_s, hP_p⟩ := skew_and_parity_add
    (bracket_isSkew hAsP hBsP) (bracket_isSkew hAsM hBsM) hP1 hP2_one
  have ⟨hM_s, hM_p⟩ := skew_and_parity_add
    (bracket_isSkew hAsP hBsM) (bracket_isSkew hAsM hBsP) hM1 hM2
  have hskew_mat : bracket Am Bp = matSmul (-1) (bracket Bp Am) := by
    funext i j; unfold bracket matSub matSmul; dsimp only; omega
  refine ⟨matAdd (bracket Ap Bp) (bracket Am Bm),
          matAdd (bracket Ap Bm) (bracket Am Bp),
          hbilin, hP_s, hM_s, hP_p, hM_p, fun u => ?_, ?_⟩
  · unfold matAdd
    have h1 := bracket_antidiag_opp Ap Bm u hAsP hBsM hApP hBpM
    have h2 : bracket Am Bp u (comp u) = - 2 * matMul Bp Am u (comp u) := by
      have hopp := bracket_antidiag_opp Bp Am u hBsP hAsM hBpP hApM
      have hneg : bracket Am Bp u (comp u) = - bracket Bp Am u (comp u) := by
        rw [hskew_mat]; unfold matSmul; omega
      omega
    omega
  · unfold TauMod4M at *
    rw [tauM_add]
    have ht1 : TauMod4M m (bracket Ap Bm) := tauM_bracket_opp_mod4 m Ap Bm hAsP hBsM hApP hBpM
    have ht2 : TauMod4M m (bracket Am Bp) := by
      have hopp : TauMod4M m (bracket Bp Am) := tauM_bracket_opp_mod4 m Bp Am hBsP hAsM hBpP hApM
      unfold TauMod4M at hopp ⊢
      rw [hskew_mat, tauM_smul]; omega
    unfold TauMod4M at ht1 ht2; omega

/-- Связь базисного элемента `F_{0, 2m - 1}` с матрицей `K0 m`. -/
theorem F_zero_last_eq_K0 (m : Nat) (hm : 1 ≤ m) :
    F (⟨0, by omega⟩ : Fin (2 * m)) ⟨2 * m - 1, by omega⟩ = K0 m := by
  funext i j
  unfold F K0 b2i
  have hne : (⟨0, by omega⟩ : Fin (2 * m)) ≠ ⟨2 * m - 1, by omega⟩ := by
    intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
  rw [fin_bne_true hne]
  have hbeq : ∀ (a b : Fin (2 * m)), (a == b) = decide (a.val = b.val) := by
    intro a b
    by_cases hab : a.val = b.val
    · rw [fin_beq_true (Fin.ext hab), decide_eq_true hab]
    · rw [fin_beq_false (fun h => hab (congrArg Fin.val h)), decide_eq_false hab]
  rw [hbeq, hbeq, hbeq, hbeq]
  simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
  all_goals try split
  all_goals try split
  all_goals try split
  all_goals try split
  all_goals omega

/-- Итоговый сертификат для произвольной чётной размерности `2 * m` (`m ≥ 1`):
    ни одна матрица `X`, удовлетворяющая инварианту `InLatticeInv m` (в частности, ни один
    элемент целочисленной решётки Ли `L_n`), не может равняться удвоенному антидиагональному
    генератору `2 * K_0 = 2 * F_{0, 2m - 1}`. -/
theorem two_K0_not_in_lattice_even (m : Nat) (hm : 1 ≤ m) (X : Mat (2 * m))
    (hInv : InLatticeInv m X) :
    X ≠ matSmul 2 (F ⟨0, by omega⟩ ⟨2 * m - 1, by omega⟩) := by
  intro heq
  have hMod4 : TauMod4M m X := tauMod4M_of_inLatticeInv m X hInv
  rw [heq, F_zero_last_eq_K0 m hm] at hMod4
  exact two_K0_fails_tauM m hm hMod4

/-- Индуктивное определение целочисленной решётки Ли `L_H(m)`, порождённой
    некомплементарными парными вращениями `H 1 x y` и `H (-1) x y` (`y ≠ comp x`). -/
inductive InGeneratedLattice (m : Nat) : Mat (2 * m) → Prop where
  | gen_plus (x y : Fin (2 * m)) (hycx : y ≠ comp x) :
      InGeneratedLattice m (H 1 x y)
  | gen_minus (x y : Fin (2 * m)) (hycx : y ≠ comp x) :
      InGeneratedLattice m (H (-1) x y)
  | add {A B : Mat (2 * m)} :
      InGeneratedLattice m A → InGeneratedLattice m B → InGeneratedLattice m (matAdd A B)
  | smul (c : Int) {A : Mat (2 * m)} :
      InGeneratedLattice m A → InGeneratedLattice m (matSmul c A)
  | bracket {A B : Mat (2 * m)} :
      InGeneratedLattice m A → InGeneratedLattice m B → InGeneratedLattice m (bracket A B)

/-- Вся порождённая решётка `InGeneratedLattice m` содержится в инварианте `InLatticeInv m`. -/
theorem inGeneratedLattice_subset_inv (m : Nat) {X : Mat (2 * m)}
    (hGen : InGeneratedLattice m X) : InLatticeInv m X := by
  induction hGen with
  | gen_plus x y _ => exact inLatticeInv_H_plus m x y
  | gen_minus x y hycx => exact inLatticeInv_H_minus m x y hycx
  | add _ _ ihA ihB => exact inLatticeInv_add m _ _ ihA ihB
  | smul c _ ihA => exact inLatticeInv_smul m c _ ihA
  | bracket _ _ ihA ihB => exact inLatticeInv_bracket m _ _ ihA ihB

/-- Верхняя граница для решётки `InGeneratedLattice m` при `m ≥ 2` (размерность `2 * m ≥ 4`):
    элемент `4 * K_0 = 4 * F_{0, 2m - 1}` конструктивно принадлежит порождённой решётке Ли. -/
theorem four_K0_in_generated_lattice (m : Nat) (hm : 2 ≤ m) :
    InGeneratedLattice m (matSmul 4 (F ⟨0, by omega⟩ ⟨2 * m - 1, by omega⟩)) := by
  let x : Fin (2 * m) := ⟨0, by omega⟩
  let y : Fin (2 * m) := ⟨1, by omega⟩
  have hxy : x ≠ y := by intro h; have hv := congrArg Fin.val h; dsimp [x, y] at hv; omega
  have hxyc : x ≠ comp y := by
    intro h; have hv := congrArg Fin.val h; dsimp [x, y, comp] at hv; omega
  have hycx : y ≠ comp x := fun h => by
    have h' := congrArg comp h; rw [comp_comp] at h'; exact hxyc h'.symm
  have hyccx : comp x ≠ comp y := fun h => hxy (comp_inj h)
  have h1 : InGeneratedLattice m (H 1 x y) := InGeneratedLattice.gen_plus x y hycx
  have h2 : InGeneratedLattice m (H (-1) y (comp x)) := InGeneratedLattice.gen_minus y (comp x) hyccx
  have h3 : InGeneratedLattice m (H (-1) x y) := InGeneratedLattice.gen_minus x y hycx
  have h4 : InGeneratedLattice m (H 1 y (comp x)) := InGeneratedLattice.gen_plus y (comp x) hyccx
  have hsum : InGeneratedLattice m
      (matAdd (bracket (H 1 x y) (H (-1) y (comp x)))
              (bracket (H (-1) x y) (H 1 y (comp x)))) :=
    InGeneratedLattice.add (InGeneratedLattice.bracket h1 h2) (InGeneratedLattice.bracket h3 h4)
  have heq : matAdd (bracket (H 1 x y) (H (-1) y (comp x)))
                    (bracket (H (-1) x y) (H 1 y (comp x))) =
             matSmul 4 (F ⟨0, by omega⟩ ⟨2 * m - 1, by omega⟩) := by
    funext i j
    exact four_K_from_H_brackets (by omega : (2 * m) % 2 = 0) x y hxy hxyc i j
  rwa [← heq]

/-- Строгая нижняя граница и неделимость на 2 во всех чётных размерностях `2 * m` (`m ≥ 1`):
    1) `2 * K_0` не принадлежит порождённой решётке Ли `InGeneratedLattice m`;
    2) ни один элемент `X ∈ InGeneratedLattice m` не удовлетворяет `2 * X = 4 * K_0`. -/
theorem two_K0_not_in_generated_lattice (m : Nat) (hm : 1 ≤ m) {X : Mat (2 * m)}
    (hGen : InGeneratedLattice m X) :
    X ≠ matSmul 2 (F ⟨0, by omega⟩ ⟨2 * m - 1, by omega⟩) :=
  two_K0_not_in_lattice_even m hm X (inGeneratedLattice_subset_inv m hGen)

theorem four_K0_not_divisible_by_two_in_lattice (m : Nat) (hm : 1 ≤ m) {X : Mat (2 * m)}
    (hGen : InGeneratedLattice m X) :
    matSmul 2 X ≠ matSmul 4 (F ⟨0, by omega⟩ ⟨2 * m - 1, by omega⟩) := by
  intro h2
  apply two_K0_not_in_generated_lattice m hm hGen
  funext i j
  have hij := congrFun (congrFun h2 i) j
  unfold matSmul at hij ⊢
  omega

/-- Симметричность матрицы (`X^T = X`). -/
def IsSymm {N : Nat} (X : Mat N) : Prop := ∀ i j, X j i = X i j

/-- Коммутатор двух симметрических матриц кососимметричен. -/
theorem bracket_isSkew_of_symm {N : Nat} {A B : Mat N}
    (hAs : IsSymm A) (hBs : IsSymm B) :
    IsSkew (bracket A B) := by
  intro i j
  unfold bracket matSub matMul
  have h1 : sumNat N (fun k => if hk : k < N then A j ⟨k, hk⟩ * B ⟨k, hk⟩ i else 0) =
            sumNat N (fun k => if hk : k < N then B i ⟨k, hk⟩ * A ⟨k, hk⟩ j else 0) := by
    apply sumNat_congr; intro k hk
    rw [dite_eq_left hk, dite_eq_left hk, hAs j ⟨k, hk⟩, hBs ⟨k, hk⟩ i, Int.mul_comm]
  have h2 : sumNat N (fun k => if hk : k < N then B j ⟨k, hk⟩ * A ⟨k, hk⟩ i else 0) =
            sumNat N (fun k => if hk : k < N then A i ⟨k, hk⟩ * B ⟨k, hk⟩ j else 0) := by
    apply sumNat_congr; intro k hk
    rw [dite_eq_left hk, dite_eq_left hk, hBs j ⟨k, hk⟩, hAs ⟨k, hk⟩ i, Int.mul_comm]
  rw [h1, h2]
  omega

/-- Индуктивное замыкание произвольного списка генераторов `Gens` относительно
    сложения, умножения на целое число и скобки Ли (`Z`-алгебра Ли `L(Gens)`). -/
inductive InLieLatticeFrom (m : Nat) (Gens : List (Mat (2 * m))) : Mat (2 * m) → Prop where
  | mem {X : Mat (2 * m)} : X ∈ Gens → InLieLatticeFrom m Gens X
  | add {A B : Mat (2 * m)} :
      InLieLatticeFrom m Gens A → InLieLatticeFrom m Gens B →
      InLieLatticeFrom m Gens (matAdd A B)
  | smul (c : Int) {A : Mat (2 * m)} :
      InLieLatticeFrom m Gens A → InLieLatticeFrom m Gens (matSmul c A)
  | bracket {A B : Mat (2 * m)} :
      InLieLatticeFrom m Gens A → InLieLatticeFrom m Gens B →
      InLieLatticeFrom m Gens (bracket A B)

/-- Если все исходные генераторы из `Gens` удовлетворяют инварианту `InLatticeInv m`,
    то вся порождённая ими целочисленная алгебра Ли `L(Gens)` удовлетворяет `InLatticeInv m`,
    не содержит `2 * K_0` и не допускает деления `4 * K_0` на 2. -/
theorem inLieLatticeFrom_subset_inv (m : Nat) (Gens : List (Mat (2 * m)))
    (hGens : ∀ G ∈ Gens, InLatticeInv m G) {X : Mat (2 * m)}
    (hL : InLieLatticeFrom m Gens X) : InLatticeInv m X := by
  induction hL with
  | mem h => exact hGens _ h
  | add _ _ ihA ihB => exact inLatticeInv_add m _ _ ihA ihB
  | smul c _ ihA => exact inLatticeInv_smul m c _ ihA
  | bracket _ _ ihA ihB => exact inLatticeInv_bracket m _ _ ihA ihB

theorem two_K0_not_in_lieLatticeFrom (m : Nat) (hm : 1 ≤ m) (Gens : List (Mat (2 * m)))
    (hGens : ∀ G ∈ Gens, InLatticeInv m G) {X : Mat (2 * m)}
    (hL : InLieLatticeFrom m Gens X) :
    X ≠ matSmul 2 (F ⟨0, by omega⟩ ⟨2 * m - 1, by omega⟩) :=
  two_K0_not_in_lattice_even m hm X (inLieLatticeFrom_subset_inv m Gens hGens hL)

/-- Критерий для коммутаторов симметрических генераторов Клиффорда `A, B`
    в чётном отражательном секторе (`σA * σB = 1`). -/
theorem clifford_bracket_even_parity_inLatticeInv (m : Nat) (A B : Mat (2 * m))
    (hAs : IsSymm A) (hBs : IsSymm B)
    (σA σB : Int) (hAp : HasCompParity σA A) (hBp : HasCompParity σB B)
    (hProd : σA * σB = 1) :
    InLatticeInv m (bracket A B) := by
  have hSkew : IsSkew (bracket A B) := bracket_isSkew_of_symm hAs hBs
  have hPar0 := bracket_hasCompParity hAp hBp
  have hPar : HasCompParity 1 (bracket A B) := by
    intro i j; have h := hPar0 i j; rw [hProd] at h; exact h
  refine ⟨bracket A B, fun _ _ => 0, fun i j => (Int.add_zero _).symm, hSkew, ?_, hPar, ?_, ?_, ?_⟩
  · intro i j; rfl
  · intro i j; rfl
  · intro u; rfl
  · unfold TauMod4M tauM
    suffices ∀ r, sumNat r (fun u => if _ : u < 2 * m then (0 : Int) else 0) = 0 by
      rw [this m]; rfl
    intro r; induction r with
    | zero => rfl
    | succ k ih => unfold sumNat; rw [ih]; dsimp only; split <;> rfl

/-- Критерий для коммутаторов симметрических антикоммутирующих генераторов Клиффорда `A, B`
    в нечётном отражательном секторе (`σA * σB = -1`):
    из антикоммутативности `A * B + B * A = 0` следует `[A, B] = 2 * (A * B)`, поэтому
    достаточно, чтобы антидиагональный след произведения `tauM m (A * B)` был чётным. -/
theorem clifford_bracket_odd_parity_inLatticeInv (m : Nat) (A B : Mat (2 * m))
    (hAs : IsSymm A) (hBs : IsSymm B)
    (hAnti : ∀ i j, anticommutator A B i j = 0)
    (σA σB : Int) (hAp : HasCompParity σA A) (hBp : HasCompParity σB B)
    (hProd : σA * σB = -1)
    (hTauEven : tauM m (matMul A B) % 2 = 0) :
    InLatticeInv m (bracket A B) := by
  have hSkew : IsSkew (bracket A B) := bracket_isSkew_of_symm hAs hBs
  have hPar0 := bracket_hasCompParity hAp hBp
  have hPar : HasCompParity (-1) (bracket A B) := by
    intro i j; have h := hPar0 i j; rw [hProd] at h; exact h
  have hBr2 : ∀ i j, bracket A B i j = 2 * matMul A B i j := by
    intro i j
    have ha := hAnti i j
    unfold anticommutator matAdd at ha
    unfold bracket matSub
    omega
  refine ⟨fun _ _ => 0, bracket A B, fun i j => (Int.zero_add _).symm, ?_, hSkew, ?_, hPar, ?_, ?_⟩
  · intro i j; rfl
  · intro i j; rfl
  · intro u; rw [hBr2 u (comp u)]; omega
  · unfold TauMod4M
    have hTauEq : tauM m (bracket A B) = 2 * tauM m (matMul A B) := by
      unfold tauM
      have hcongr : ∀ r, sumNat r (fun u => if hu : u < 2 * m then
          bracket A B ⟨u, hu⟩ ⟨2 * m - 1 - u, by omega⟩ else 0) =
          sumNat r (fun u => 2 * (if hu : u < 2 * m then
          matMul A B ⟨u, hu⟩ ⟨2 * m - 1 - u, by omega⟩ else 0)) := by
        intro r; induction r with
        | zero => rfl
        | succ k ih =>
          unfold sumNat; rw [ih]; dsimp only; split
          · rename_i hk; rw [hBr2 ⟨k, hk⟩ ⟨2 * m - 1 - k, by omega⟩]
          · rw [Int.mul_zero]
      rw [hcongr m, sumNat_smul]
    rw [hTauEq]
    omega

/-- Вычислимая проверка равенства матриц размера `N × N` (для редукции `decide`). -/
def matEqBool {N : Nat} (A B : Mat N) : Bool :=
  (List.finRange N).all fun i => (List.finRange N).all fun j => A i j == B i j

theorem mat_eq_of_matEqBool {N : Nat} {A B : Mat N} (h : matEqBool A B = true) : A = B := by
  funext i j
  unfold matEqBool at h
  rw [List.all_eq_true] at h
  have hi := h i (List.mem_finRange i)
  rw [List.all_eq_true] at hi
  have hj := hi j (List.mem_finRange j)
  exact beq_iff_eq.mp hj

/-- Тензорное произведение Кронекера `(A ⊗ B)` на `2 × 2` матрицу справа (`Mat M → Mat 2 → Mat (M * 2)`). -/
def kron2 {M : Nat} (A : Mat M) (B : Mat 2) : Mat (M * 2) := fun i j =>
  A ⟨i.val / 2, Nat.div_lt_of_lt_mul (Nat.mul_comm M 2 ▸ i.isLt)⟩
    ⟨j.val / 2, Nat.div_lt_of_lt_mul (Nat.mul_comm M 2 ▸ j.isLt)⟩ *
  B ⟨i.val % 2, Nat.mod_lt i.val (by decide)⟩
    ⟨j.val % 2, Nat.mod_lt j.val (by decide)⟩

/-- Базовые вещественные `2 × 2` матрицы Паули: `I2`, `σx` (`pauliX`), `σz` (`pauliZ`). -/
def pauliI : Mat 2 := fun i j => if i.val = j.val then 1 else 0
def pauliX : Mat 2 := fun i j => if i.val + j.val = 1 then 1 else 0
def pauliZ : Mat 2 := fun i j => if i.val = j.val then (if i.val = 0 then 1 else -1) else 0

/-- Четыре канонических 16-мерных (`m = 8`) генератора `Cl(4, 0)` на `Z^{16}`. -/
def gamma0 : Mat 16 := kron2 (kron2 (kron2 pauliX pauliI) pauliI) pauliI
def gamma1 : Mat 16 := kron2 (kron2 (kron2 pauliZ pauliX) pauliI) pauliI
def gamma2 : Mat 16 := kron2 (kron2 (kron2 pauliZ pauliZ) pauliX) pauliI
def gamma3 : Mat 16 := kron2 (kron2 (kron2 pauliZ pauliZ) pauliZ) pauliX

def gammaCl40 (a : Fin 4) : Mat 16 :=
  match a.val with
  | 0 => gamma0
  | 1 => gamma1
  | 2 => gamma2
  | _ => gamma3

/-- Разбиение проверки `IsCliffordRep gammaCl40` на 16 независимых атомарных вычислений `decide`. -/
theorem gammaCl40_isCliffordRep : IsCliffordRep gammaCl40 := by
  have h00 : matEqBool (anticommutator gamma0 gamma0) (matSmul 2 (matOne 16)) = true := by decide
  have h01 : matEqBool (anticommutator gamma0 gamma1) (fun _ _ => 0) = true := by decide
  have h02 : matEqBool (anticommutator gamma0 gamma2) (fun _ _ => 0) = true := by decide
  have h03 : matEqBool (anticommutator gamma0 gamma3) (fun _ _ => 0) = true := by decide
  have h10 : matEqBool (anticommutator gamma1 gamma0) (fun _ _ => 0) = true := by decide
  have h11 : matEqBool (anticommutator gamma1 gamma1) (matSmul 2 (matOne 16)) = true := by decide
  have h12 : matEqBool (anticommutator gamma1 gamma2) (fun _ _ => 0) = true := by decide
  have h13 : matEqBool (anticommutator gamma1 gamma3) (fun _ _ => 0) = true := by decide
  have h20 : matEqBool (anticommutator gamma2 gamma0) (fun _ _ => 0) = true := by decide
  have h21 : matEqBool (anticommutator gamma2 gamma1) (fun _ _ => 0) = true := by decide
  have h22 : matEqBool (anticommutator gamma2 gamma2) (matSmul 2 (matOne 16)) = true := by decide
  have h23 : matEqBool (anticommutator gamma2 gamma3) (fun _ _ => 0) = true := by decide
  have h30 : matEqBool (anticommutator gamma3 gamma0) (fun _ _ => 0) = true := by decide
  have h31 : matEqBool (anticommutator gamma3 gamma1) (fun _ _ => 0) = true := by decide
  have h32 : matEqBool (anticommutator gamma3 gamma2) (fun _ _ => 0) = true := by decide
  have h33 : matEqBool (anticommutator gamma3 gamma3) (matSmul 2 (matOne 16)) = true := by decide
  intro ⟨a, ha⟩ ⟨b, hb⟩ i j
  match a, b with
  | 0, 0 => exact congrFun (congrFun (mat_eq_of_matEqBool h00) i) j
  | 0, 1 => exact congrFun (congrFun (mat_eq_of_matEqBool h01) i) j
  | 0, 2 => exact congrFun (congrFun (mat_eq_of_matEqBool h02) i) j
  | 0, 3 => exact congrFun (congrFun (mat_eq_of_matEqBool h03) i) j
  | 1, 0 => exact congrFun (congrFun (mat_eq_of_matEqBool h10) i) j
  | 1, 1 => exact congrFun (congrFun (mat_eq_of_matEqBool h11) i) j
  | 1, 2 => exact congrFun (congrFun (mat_eq_of_matEqBool h12) i) j
  | 1, 3 => exact congrFun (congrFun (mat_eq_of_matEqBool h13) i) j
  | 2, 0 => exact congrFun (congrFun (mat_eq_of_matEqBool h20) i) j
  | 2, 1 => exact congrFun (congrFun (mat_eq_of_matEqBool h21) i) j
  | 2, 2 => exact congrFun (congrFun (mat_eq_of_matEqBool h22) i) j
  | 2, 3 => exact congrFun (congrFun (mat_eq_of_matEqBool h23) i) j
  | 3, 0 => exact congrFun (congrFun (mat_eq_of_matEqBool h30) i) j
  | 3, 1 => exact congrFun (congrFun (mat_eq_of_matEqBool h31) i) j
  | 3, 2 => exact congrFun (congrFun (mat_eq_of_matEqBool h32) i) j
  | 3, 3 => exact congrFun (congrFun (mat_eq_of_matEqBool h33) i) j
  | _ + 4, _ => omega
  | _, _ + 4 => omega

/-- Все 4 генератора `gammaCl40` симметричны (`Γ_a^T = Γ_a`). -/
theorem gammaCl40_isSymm (a : Fin 4) : IsSymm (gammaCl40 a) := by
  have hs0 : matEqBool (fun i j => gamma0 j i) gamma0 = true := by decide
  have hs1 : matEqBool (fun i j => gamma1 j i) gamma1 = true := by decide
  have hs2 : matEqBool (fun i j => gamma2 j i) gamma2 = true := by decide
  have hs3 : matEqBool (fun i j => gamma3 j i) gamma3 = true := by decide
  rcases a with ⟨a, ha⟩
  intro i j
  match a with
  | 0 => exact congrFun (congrFun (mat_eq_of_matEqBool hs0) i) j
  | 1 => exact congrFun (congrFun (mat_eq_of_matEqBool hs1) i) j
  | 2 => exact congrFun (congrFun (mat_eq_of_matEqBool hs2) i) j
  | 3 => exact congrFun (congrFun (mat_eq_of_matEqBool hs3) i) j
  | _ + 4 => omega

/-- Отражательная чётность генераторов `gammaCl40`: `σ = (1, -1, 1, -1)`. -/
def gammaCl40Parity (a : Fin 4) : Int :=
  match a.val with
  | 0 => 1
  | 1 => -1
  | 2 => 1
  | _ => -1

theorem gammaCl40_hasCompParity (a : Fin 4) :
    HasCompParity (gammaCl40Parity a) (gammaCl40 a) := by
  have hp0 : matEqBool (fun i j => gamma0 (comp i) (comp j)) (matSmul 1 gamma0) = true := by decide
  have hp1 : matEqBool (fun i j => gamma1 (comp i) (comp j)) (matSmul (-1) gamma1) = true := by decide
  have hp2 : matEqBool (fun i j => gamma2 (comp i) (comp j)) (matSmul 1 gamma2) = true := by decide
  have hp3 : matEqBool (fun i j => gamma3 (comp i) (comp j)) (matSmul (-1) gamma3) = true := by decide
  rcases a with ⟨a, ha⟩
  intro i j
  match a with
  | 0 => exact congrFun (congrFun (mat_eq_of_matEqBool hp0) i) j
  | 1 => exact congrFun (congrFun (mat_eq_of_matEqBool hp1) i) j
  | 2 => exact congrFun (congrFun (mat_eq_of_matEqBool hp2) i) j
  | 3 => exact congrFun (congrFun (mat_eq_of_matEqBool hp3) i) j
  | _ + 4 => omega

/-- Кососимметрические тривекторы `T_{abc} = 2 * Γ_a * Γ_b * Γ_c` (`a < b < c`)
    представления `Cl(4, 0)` на `Z^{16}`. -/
def trivec012 : Mat 16 := matSmul 2 (matMul (matMul gamma0 gamma1) gamma2)
def trivec013 : Mat 16 := matSmul 2 (matMul (matMul gamma0 gamma1) gamma3)
def trivec023 : Mat 16 := matSmul 2 (matMul (matMul gamma0 gamma2) gamma3)
def trivec123 : Mat 16 := matSmul 2 (matMul (matMul gamma1 gamma2) gamma3)

theorem trivec012_inLatticeInv : InLatticeInv 8 trivec012 := by
  have hs : matEqBool (fun i j => trivec012 j i) (matSmul (-1) trivec012) = true := by decide
  have hp : matEqBool (fun i j => trivec012 (comp i) (comp j)) (matSmul (-1) trivec012) = true := by decide
  have ha : (List.finRange 16).all (fun u => trivec012 u (comp u) % 2 == 0) = true := by decide
  have ht : (tauM 8 trivec012 % 4 == 0) = true := by decide
  refine ⟨fun _ _ => 0, trivec012, fun i j => (Int.zero_add _).symm,
    fun _ _ => rfl, ?_, fun _ _ => rfl, ?_, ?_, beq_iff_eq.mp ht⟩
  · intro i j; have h := congrFun (congrFun (mat_eq_of_matEqBool hs) i) j; unfold matSmul at h; omega
  · intro i j; exact congrFun (congrFun (mat_eq_of_matEqBool hp) i) j
  · intro u; rw [List.all_eq_true] at ha; exact beq_iff_eq.mp (ha u (List.mem_finRange u))

theorem trivec013_inLatticeInv : InLatticeInv 8 trivec013 := by
  have hs : matEqBool (fun i j => trivec013 j i) (matSmul (-1) trivec013) = true := by decide
  have hp : matEqBool (fun i j => trivec013 (comp i) (comp j)) (matSmul 1 trivec013) = true := by decide
  refine ⟨trivec013, fun _ _ => 0, fun i j => (Int.add_zero _).symm,
    ?_, fun _ _ => rfl, ?_, fun _ _ => rfl, fun _ => rfl, rfl⟩
  · intro i j; have h := congrFun (congrFun (mat_eq_of_matEqBool hs) i) j; unfold matSmul at h; omega
  · intro i j; exact congrFun (congrFun (mat_eq_of_matEqBool hp) i) j

theorem trivec023_inLatticeInv : InLatticeInv 8 trivec023 := by
  have hs : matEqBool (fun i j => trivec023 j i) (matSmul (-1) trivec023) = true := by decide
  have hp : matEqBool (fun i j => trivec023 (comp i) (comp j)) (matSmul (-1) trivec023) = true := by decide
  have ha : (List.finRange 16).all (fun u => trivec023 u (comp u) % 2 == 0) = true := by decide
  have ht : (tauM 8 trivec023 % 4 == 0) = true := by decide
  refine ⟨fun _ _ => 0, trivec023, fun i j => (Int.zero_add _).symm,
    fun _ _ => rfl, ?_, fun _ _ => rfl, ?_, ?_, beq_iff_eq.mp ht⟩
  · intro i j; have h := congrFun (congrFun (mat_eq_of_matEqBool hs) i) j; unfold matSmul at h; omega
  · intro i j; exact congrFun (congrFun (mat_eq_of_matEqBool hp) i) j
  · intro u; rw [List.all_eq_true] at ha; exact beq_iff_eq.mp (ha u (List.mem_finRange u))

theorem trivec123_inLatticeInv : InLatticeInv 8 trivec123 := by
  have hs : matEqBool (fun i j => trivec123 j i) (matSmul (-1) trivec123) = true := by decide
  have hp : matEqBool (fun i j => trivec123 (comp i) (comp j)) (matSmul 1 trivec123) = true := by decide
  refine ⟨trivec123, fun _ _ => 0, fun i j => (Int.add_zero _).symm,
    ?_, fun _ _ => rfl, ?_, fun _ _ => rfl, fun _ => rfl, rfl⟩
  · intro i j; have h := congrFun (congrFun (mat_eq_of_matEqBool hs) i) j; unfold matSmul at h; omega
  · intro i j; exact congrFun (congrFun (mat_eq_of_matEqBool hp) i) j

/-- Полный набор из 10 кососимметрических базисных генераторов целочисленной решётки Ли
    `so(5) ⊂ Cl(4, 0)` на `Z^{16}`: 6 бивекторов `[Γ_a, Γ_b]` и 4 тривектора `2 * Γ_a * Γ_b * Γ_c`. -/
def cl40LieGens : List (Mat 16) :=
  [ bracket gamma0 gamma1,
    bracket gamma0 gamma2,
    bracket gamma0 gamma3,
    bracket gamma1 gamma2,
    bracket gamma1 gamma3,
    bracket gamma2 gamma3,
    trivec012,
    trivec013,
    trivec023,
    trivec123 ]

/-- Все 10 генераторов `cl40LieGens` удовлетворяют инварианту `InLatticeInv 8`. -/
theorem cl40LieGens_inLatticeInv :
    ∀ G ∈ cl40LieGens, InLatticeInv 8 G := by
  have h01_tau : (tauM 8 (matMul gamma0 gamma1) % 2 == 0) = true := by decide
  have h03_tau : (tauM 8 (matMul gamma0 gamma3) % 2 == 0) = true := by decide
  have h12_tau : (tauM 8 (matMul gamma1 gamma2) % 2 == 0) = true := by decide
  have h23_tau : (tauM 8 (matMul gamma2 gamma3) % 2 == 0) = true := by decide
  let i0 : Fin 4 := ⟨0, by omega⟩
  let i1 : Fin 4 := ⟨1, by omega⟩
  let i2 : Fin 4 := ⟨2, by omega⟩
  let i3 : Fin 4 := ⟨3, by omega⟩
  have h01 : InLatticeInv 8 (bracket gamma0 gamma1) :=
    clifford_bracket_odd_parity_inLatticeInv 8 gamma0 gamma1
      (gammaCl40_isSymm i0) (gammaCl40_isSymm i1)
      (fun i j => gammaCl40_isCliffordRep i0 i1 i j)
      1 (-1) (gammaCl40_hasCompParity i0) (gammaCl40_hasCompParity i1) rfl
      (beq_iff_eq.mp h01_tau)
  have h02 : InLatticeInv 8 (bracket gamma0 gamma2) :=
    clifford_bracket_even_parity_inLatticeInv 8 gamma0 gamma2
      (gammaCl40_isSymm i0) (gammaCl40_isSymm i2)
      1 1 (gammaCl40_hasCompParity i0) (gammaCl40_hasCompParity i2) rfl
  have h03 : InLatticeInv 8 (bracket gamma0 gamma3) :=
    clifford_bracket_odd_parity_inLatticeInv 8 gamma0 gamma3
      (gammaCl40_isSymm i0) (gammaCl40_isSymm i3)
      (fun i j => gammaCl40_isCliffordRep i0 i3 i j)
      1 (-1) (gammaCl40_hasCompParity i0) (gammaCl40_hasCompParity i3) rfl
      (beq_iff_eq.mp h03_tau)
  have h12 : InLatticeInv 8 (bracket gamma1 gamma2) :=
    clifford_bracket_odd_parity_inLatticeInv 8 gamma1 gamma2
      (gammaCl40_isSymm i1) (gammaCl40_isSymm i2)
      (fun i j => gammaCl40_isCliffordRep i1 i2 i j)
      (-1) 1 (gammaCl40_hasCompParity i1) (gammaCl40_hasCompParity i2) rfl
      (beq_iff_eq.mp h12_tau)
  have h13 : InLatticeInv 8 (bracket gamma1 gamma3) :=
    clifford_bracket_even_parity_inLatticeInv 8 gamma1 gamma3
      (gammaCl40_isSymm i1) (gammaCl40_isSymm i3)
      (-1) (-1) (gammaCl40_hasCompParity i1) (gammaCl40_hasCompParity i3) rfl
  have h23 : InLatticeInv 8 (bracket gamma2 gamma3) :=
    clifford_bracket_odd_parity_inLatticeInv 8 gamma2 gamma3
      (gammaCl40_isSymm i2) (gammaCl40_isSymm i3)
      (fun i j => gammaCl40_isCliffordRep i2 i3 i j)
      1 (-1) (gammaCl40_hasCompParity i2) (gammaCl40_hasCompParity i3) rfl
      (beq_iff_eq.mp h23_tau)
  intro G hG
  simp only [cl40LieGens, List.mem_cons, List.not_mem_nil, or_false] at hG
  rcases hG with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h01
  · exact h02
  · exact h03
  · exact h12
  · exact h13
  · exact h23
  · exact trivec012_inLatticeInv
  · exact trivec013_inLatticeInv
  · exact trivec023_inLatticeInv
  · exact trivec123_inLatticeInv

/-- Итоговый полный сертификат для целочисленной решётки Ли `L(Cl(4, 0))` на `Z^{16}`:
    для любого элемента `X` из `Z`-алгебры Ли, порождённой бивекторами `[Γ_a, Γ_b]`
    и тривекторами `2 * Γ_a * Γ_b * Γ_c` канонического представления `Cl(4, 0)`:
    1) `X ≠ 2 * F_{0, 15}`;
    2) `2 * X ≠ 4 * F_{0, 15}` (неделимость `4 * K_0` на 2 в решётке Ли `Cl(4, 0)`). -/
theorem cl40_lie_lattice_lower_bound {X : Mat 16}
    (hL : InLieLatticeFrom 8 cl40LieGens X) :
    X ≠ matSmul 2 (F ⟨0, by omega⟩ ⟨15, by omega⟩) ∧
    matSmul 2 X ≠ matSmul 4 (F ⟨0, by omega⟩ ⟨15, by omega⟩) := by
  have hInv : InLatticeInv 8 X :=
    inLieLatticeFrom_subset_inv 8 cl40LieGens cl40LieGens_inLatticeInv hL
  have hNot2 : X ≠ matSmul 2 (F ⟨0, by omega⟩ ⟨15, by omega⟩) :=
    two_K0_not_in_lattice_even 8 (by omega) X hInv
  refine ⟨hNot2, fun h2 => hNot2 ?_⟩
  funext i j
  have hij := congrFun (congrFun h2 i) j
  unfold matSmul at hij ⊢
  omega

/-- Для любой некомплементарной пары `(x, y)` (`y ≠ comp x`) удвоенный элементарный
    генератор `2 * F_{x, y}` принадлежит порождённой решётке Ли `InGeneratedLattice m`. -/
theorem two_F_in_generated_lattice (m : Nat) (x y : Fin (2 * m)) (hycx : y ≠ comp x) :
    InGeneratedLattice m (matSmul 2 (F x y)) := by
  have h1 : InGeneratedLattice m (H 1 x y) := InGeneratedLattice.gen_plus x y hycx
  have h2 : InGeneratedLattice m (H (-1) x y) := InGeneratedLattice.gen_minus x y hycx
  have hsum : InGeneratedLattice m (matAdd (H 1 x y) (H (-1) x y)) :=
    InGeneratedLattice.add h1 h2
  have heq : matAdd (H 1 x y) (H (-1) x y) = matSmul 2 (F x y) := by
    funext i j
    exact H_plus_add_H_minus x y i j
  rwa [← heq]

/-- Вспомогательная лемма существования трансверсальной вершины: при `m ≥ 2` (`2 * m ≥ 4`)
    для любого `x : Fin (2 * m)` существует `y : Fin (2 * m)` такой, что `x ≠ y` и `x ≠ comp y`. -/
theorem exists_transverse_vertex (m : Nat) (hm : 2 ≤ m) (x : Fin (2 * m)) :
    ∃ y : Fin (2 * m), x ≠ y ∧ x ≠ comp y := by
  let v0 : Fin (2 * m) := ⟨0, by omega⟩
  let v1 : Fin (2 * m) := ⟨1, by omega⟩
  by_cases h0 : x = v0
  · refine ⟨v1, ?_, ?_⟩
    · intro h; have hv := congrArg Fin.val (h0.symm.trans h); dsimp [v0, v1] at hv; omega
    · intro h; have hv := congrArg Fin.val (h0.symm.trans h); dsimp [v0, v1, comp] at hv; omega
  · by_cases h0c : x = comp v0
    · refine ⟨v1, ?_, ?_⟩
      · intro h; have hv := congrArg Fin.val (h0c.symm.trans h); dsimp [v0, v1, comp] at hv; omega
      · intro h; have hv := congrArg Fin.val (h0c.symm.trans h); dsimp [v0, v1, comp] at hv; omega
    · exact ⟨v0, h0, h0c⟩

/-- Для любого `m ≥ 2` и любой вершины `x : Fin (2 * m)` комплементарный элемент
    `4 * K_x = 4 * F_{x, comp x}` принадлежит порождённой решётке Ли `InGeneratedLattice m`. -/
theorem four_Kx_in_generated_lattice (m : Nat) (hm : 2 ≤ m) (x : Fin (2 * m)) :
    InGeneratedLattice m (matSmul 4 (K x)) := by
  rcases exists_transverse_vertex m hm x with ⟨y, hxy, hxyc⟩
  have hycx : y ≠ comp x := fun h => by
    have h' := congrArg comp h; rw [comp_comp] at h'; exact hxyc h'.symm
  have hyccx : comp x ≠ comp y := fun h => hxy (comp_inj h)
  have h1 : InGeneratedLattice m (H 1 x y) := InGeneratedLattice.gen_plus x y hycx
  have h2 : InGeneratedLattice m (H (-1) y (comp x)) := InGeneratedLattice.gen_minus y (comp x) hyccx
  have h3 : InGeneratedLattice m (H (-1) x y) := InGeneratedLattice.gen_minus x y hycx
  have h4 : InGeneratedLattice m (H 1 y (comp x)) := InGeneratedLattice.gen_plus y (comp x) hyccx
  have hsum : InGeneratedLattice m
      (matAdd (bracket (H 1 x y) (H (-1) y (comp x)))
              (bracket (H (-1) x y) (H 1 y (comp x)))) :=
    InGeneratedLattice.add (InGeneratedLattice.bracket h1 h2) (InGeneratedLattice.bracket h3 h4)
  have heq : matAdd (bracket (H 1 x y) (H (-1) y (comp x)))
                    (bracket (H (-1) x y) (H 1 y (comp x))) =
             matSmul 4 (K x) := by
    funext i j
    exact four_K_from_H_brackets (by omega : (2 * m) % 2 = 0) x y hxy hxyc i j
  rwa [← heq]

/-- Отражательная симметрия парного генератора по вершинам:
    `H s (comp x) (comp y) = s * H s x y` при `s * s = 1`. -/
theorem H_comp_comp {N : Nat} (s : Int) (hs : s * s = 1) (x y : Fin N) (i j : Fin N) :
    H s (comp x) (comp y) i j = matSmul s (H s x y) i j := by
  unfold H matAdd matSmul
  rw [comp_comp x, comp_comp y, Int.mul_add, ← Int.mul_assoc s s, hs, Int.one_mul, Int.add_comm]

/-- Антисимметрия парного генератора по вершинам: `H s y x = - H s x y`. -/
theorem H_swap {N : Nat} (s : Int) (x y : Fin N) (i j : Fin N) :
    H s y x i j = - H s x y i j := by
  unfold H matAdd matSmul
  rw [F_antisymm x y i j, F_antisymm (comp x) (comp y) i j, Int.mul_neg]
  omega

/-- Индуктивный предикат решётки Ли `StarSpanningLattice m`, порождённой только
    рёбрами остовного дерева (звезды) `H 1 0 v` и `H (-1) 0 v` (`v ≠ 0`, `v ≠ comp 0`). -/
inductive StarSpanningLattice (m : Nat) (hm : 1 ≤ m) : Mat (2 * m) → Prop where
  | star_plus (v : Fin (2 * m)) (hv0 : v ≠ ⟨0, by omega⟩) (hv0c : v ≠ comp ⟨0, by omega⟩) :
      StarSpanningLattice m hm (H 1 ⟨0, by omega⟩ v)
  | star_minus (v : Fin (2 * m)) (hv0 : v ≠ ⟨0, by omega⟩) (hv0c : v ≠ comp ⟨0, by omega⟩) :
      StarSpanningLattice m hm (H (-1) ⟨0, by omega⟩ v)
  | add {A B : Mat (2 * m)} :
      StarSpanningLattice m hm A → StarSpanningLattice m hm B → StarSpanningLattice m hm (matAdd A B)
  | smul (c : Int) {A : Mat (2 * m)} :
      StarSpanningLattice m hm A → StarSpanningLattice m hm (matSmul c A)
  | bracket {A B : Mat (2 * m)} :
      StarSpanningLattice m hm A → StarSpanningLattice m hm B → StarSpanningLattice m hm (bracket A B)

/-- Вся решётка `StarSpanningLattice m` вложена в `InGeneratedLattice m`. -/
theorem starSpanning_subset_generated (m : Nat) (hm : 1 ≤ m) {X : Mat (2 * m)}
    (hS : StarSpanningLattice m hm X) : InGeneratedLattice m X := by
  induction hS with
  | star_plus v _ hv0c => exact InGeneratedLattice.gen_plus ⟨0, by omega⟩ v hv0c
  | star_minus v _ hv0c => exact InGeneratedLattice.gen_minus ⟨0, by omega⟩ v hv0c
  | add _ _ ihA ihB => exact InGeneratedLattice.add ihA ihB
  | smul c _ ihA => exact InGeneratedLattice.smul c ihA
  | bracket _ _ ihA ihB => exact InGeneratedLattice.bracket ihA ihB

/-- Любой некомплементарный генератор `H s x y` (`s ∈ {1, -1}`, `y ≠ comp x`)
    выводится из рёбер остовной звезды `StarSpanningLattice m` (при `m ≥ 2`). -/
theorem H_in_starSpanning (m : Nat) (hm : 2 ≤ m) (s : Int) (hs : s = 1 ∨ s = -1)
    (x y : Fin (2 * m)) (hycx : y ≠ comp x) :
    StarSpanningLattice m (by omega) (H s x y) := by
  let r0 : Fin (2 * m) := ⟨0, by omega⟩
  have hstar : ∀ (t : Int), (t = 1 ∨ t = -1) → ∀ (v : Fin (2 * m)),
      v ≠ r0 → v ≠ comp r0 → StarSpanningLattice m (by omega) (H t r0 v) := by
    intro t ht v hv0 hv0c
    rcases ht with rfl | rfl
    · exact StarSpanningLattice.star_plus v hv0 hv0c
    · exact StarSpanningLattice.star_minus v hv0 hv0c
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> rfl
  have hxyc : x ≠ comp y := fun h => hycx (by rw [h, comp_comp])
  by_cases hxy : x = y
  · subst hxy
    have hzero : H s x x = matSmul 0 (H 1 r0 ⟨1, by omega⟩) := by
      funext i j; unfold H matAdd matSmul F
      have h1 : (x != x) = false := by change (!(x == x)) = false; rw [fin_beq_true rfl]; rfl
      have h2 : (comp x != comp x) = false := by
        change (!(comp x == comp x)) = false; rw [fin_beq_true rfl]; rfl
      rw [h1, h2]; unfold b2i; simp
    rw [hzero]
    apply StarSpanningLattice.smul 0
    apply StarSpanningLattice.star_plus
    · intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
    · intro h; have hv := congrArg Fin.val h; dsimp [comp] at hv; omega
  · by_cases hx0 : x = r0
    · subst hx0
      exact hstar s hs y (Ne.symm hxy) hycx
    · by_cases hy0 : y = r0
      · subst hy0
        have hswap : H s x r0 = matSmul (-1) (H s r0 x) := by
          funext i j; rw [H_swap s r0 x i j]; unfold matSmul; omega
        rw [hswap]
        exact StarSpanningLattice.smul (-1) (hstar s hs x hx0 hxyc)
      · by_cases hx0c : x = comp r0
        · have hcy_0 : comp y ≠ r0 := by
            intro h
            have h1 : comp (comp y) = comp r0 := congrArg comp h
            rw [comp_comp y, ← hx0c] at h1
            exact hxy h1.symm
          have hcy_c0 : comp y ≠ comp r0 := by
            intro h
            have h1 : comp (comp y) = comp (comp r0) := congrArg comp h
            rw [comp_comp y, comp_comp r0] at h1
            exact hy0 h1
          have hrefl : H s x y = matSmul s (H s r0 (comp y)) := by
            funext i j
            have hc := H_comp_comp s hss r0 (comp y) i j
            rw [comp_comp y, ← hx0c] at hc
            exact hc
          rw [hrefl]
          exact StarSpanningLattice.smul s (hstar s hs (comp y) hcy_0 hcy_c0)
        · by_cases hy0c : y = comp r0
          · have hcx_0 : comp x ≠ r0 := by
              intro h
              have h1 : comp (comp x) = comp r0 := congrArg comp h
              rw [comp_comp x, ← hy0c] at h1
              exact hxy h1
            have hcx_c0 : comp x ≠ comp r0 := by
              intro h
              have h1 : comp (comp x) = comp (comp r0) := congrArg comp h
              rw [comp_comp x, comp_comp r0] at h1
              exact hx0 h1
            have hrefl : H s x y = matSmul s (H s (comp x) r0) := by
              funext i j
              have hc := H_comp_comp s hss (comp x) r0 i j
              rw [comp_comp x, ← hy0c] at hc
              exact hc
            have hswap : H s (comp x) r0 = matSmul (-1) (H s r0 (comp x)) := by
              funext i j; rw [H_swap s r0 (comp x) i j]; unfold matSmul; omega
            rw [hrefl, hswap]
            exact StarSpanningLattice.smul s
              (StarSpanningLattice.smul (-1) (hstar s hs (comp x) hcx_0 hcx_c0))
          · have hx_r0 : StarSpanningLattice m (by omega) (H s x r0) := by
              have hswap : H s x r0 = matSmul (-1) (H s r0 x) := by
                funext i j; rw [H_swap s r0 x i j]; unfold matSmul; omega
              rw [hswap]
              exact StarSpanningLattice.smul (-1) (hstar s hs x hx0 hx0c)
            have hr0_y : StarSpanningLattice m (by omega) (H 1 r0 y) :=
              hstar 1 (Or.inl rfl) y hy0 hy0c
            have hr0_ne_cy : r0 ≠ comp y := by
              intro h
              apply hy0c
              rw [← comp_comp y, ← h]
            have hpath : bracket (H s x r0) (H 1 r0 y) = H s x y := by
              funext i j
              have hp := bracket_H_path (by omega : (2 * m) % 2 = 0) s 1 x r0 y
                hx0 hx0c (fun h => hy0 h.symm) hr0_ne_cy hxy hxyc i j
              rw [Int.mul_one] at hp
              exact hp
            rw [← hpath]
            exact StarSpanningLattice.bracket hx_r0 hr0_y

/-- Главная теорема остовного дерева: при `m ≥ 2` вся целочисленная решётка Ли
    `InGeneratedLattice m` совпадает с решёткой `StarSpanningLattice m`, порождённой
    одной остовной звездой вокруг вершины `0`. -/
theorem inGeneratedLattice_iff_starSpanning (m : Nat) (hm : 2 ≤ m) (X : Mat (2 * m)) :
    InGeneratedLattice m X ↔ StarSpanningLattice m (by omega) X := by
  refine ⟨fun hG => ?_, fun hS => starSpanning_subset_generated m (by omega) hS⟩
  induction hG with
  | gen_plus x y hycx => exact H_in_starSpanning m hm 1 (Or.inl rfl) x y hycx
  | gen_minus x y hycx => exact H_in_starSpanning m hm (-1) (Or.inr rfl) x y hycx
  | add _ _ ihA ihB => exact StarSpanningLattice.add ihA ihB
  | smul c _ ihA => exact StarSpanningLattice.smul c ihA
  | bracket _ _ ihA ihB => exact StarSpanningLattice.bracket ihA ihB

end EvenClifford01a
