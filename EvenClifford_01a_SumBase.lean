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
  induction k with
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

end EvenClifford01a

