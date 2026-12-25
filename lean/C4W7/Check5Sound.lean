import C4W7.Check5Core

/-!
# Full Formal Soundness of `C4W7.Check5Core` (`C4W7.Check5Sound`)

Proves end-to-end kernel soundness of the pure-kernel `check5` DAG verifier (`check5All`)
against the physical 7-column gravity Connect-Four semantics (`C4W7.Game`) for both fixed
even height (`fixedH = true`, `H = cap`) and universal even height (`fixedH = false`,
`H ≥ cap + 2`, `H % 2 = 0`).

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero Mathlib.
-/

namespace C4W7.Check5Sound

open C4W7 C4W7.ShiftRule C4W7.PackTree C4W7.Check5Core

/-! ## Section 1: Low-Level `Nat` Bitwise & Field-Packing Lemmas -/

private theorem nat_ble_true {a b : Nat} (h : Nat.ble a b = true) : a ≤ b :=
  Nat.le_of_ble_eq_true h

private theorem nat_ble_false {a b : Nat} (h : Nat.ble a b = false) : b < a :=
  Nat.lt_of_not_le (fun hle => by rw [Nat.ble_eq_true_of_le hle] at h; cases h)

private theorem testBit_pow2_sub_one' (n i : Nat) :
    (Nat.sub (Nat.shiftLeft 1 n) 1).testBit i = decide (i < n) := by
  have h1 : Nat.shiftLeft 1 n = 2 ^ n := by
    change 1 <<< n = 2 ^ n
    rw [Nat.shiftLeft_eq, Nat.one_mul]
  have h2 : Nat.sub (2 ^ n) 1 = 2 ^ n - 1 := rfl
  rw [h1, h2]
  exact Nat.testBit_two_pow_sub_one n i

private theorem testBit_pow2 (n i : Nat) :
    (Nat.shiftLeft 1 n).testBit i = decide (i = n) := by
  rw [testBit_shiftLeft]
  by_cases hle : n ≤ i
  · simp only [hle, decide_true, Bool.true_and]
    by_cases heq : i = n
    · subst heq; simp
    · cases hsub : i - n with
      | zero => omega
      | succ k => simp [Nat.testBit_succ, heq]
  · have hne : i ≠ n := by omega
    simp [hle, hne]

private theorem testBit_mask_pow2 (k n i : Nat) (hk : k = 2 ^ n - 1) :
    k.testBit i = decide (i < n) := by
  rw [hk]; exact Nat.testBit_two_pow_sub_one n i

private theorem testBit_mask19 (i : Nat) : mask19.testBit i = decide (i < 19) :=
  testBit_mask_pow2 mask19 19 i rfl

private theorem testBit_mask42 (i : Nat) : mask42.testBit i = decide (i < 42) :=
  testBit_mask_pow2 mask42 42 i rfl

private theorem testBit_mask133 (i : Nat) : mask133.testBit i = decide (i < 133) :=
  testBit_mask_pow2 mask133 133 i rfl

private theorem testBit_mask175 (i : Nat) : mask175.testBit i = decide (i < 175) :=
  testBit_mask_pow2 mask175 175 i rfl

private theorem testBit_3 (i : Nat) : (3 : Nat).testBit i = decide (i < 2) :=
  testBit_mask_pow2 3 2 i rfl

private theorem testBit_15 (i : Nat) : (15 : Nat).testBit i = decide (i < 4) :=
  testBit_mask_pow2 15 4 i rfl

private theorem testBit_63 (i : Nat) : (63 : Nat).testBit i = decide (i < 6) :=
  testBit_mask_pow2 63 6 i rfl

private theorem testBit_evenColMask (i : Nat) :
    evenColMask.testBit i = decide (i < 18 ∧ i % 2 = 0) := by
  by_cases hi : i < 18
  · match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _
    | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ => decide
    | _ + 18, h => omega
  · have hlt : evenColMask < 2 ^ 18 := by decide
    have hlt' : evenColMask < 2 ^ i := Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow hlt']
    simp [hi]

private theorem testBit_oddColMask (i : Nat) :
    oddColMask.testBit i = decide (i < 18 ∧ i % 2 = 1) := by
  by_cases hi : i < 18
  · match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _
    | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ => decide
    | _ + 18, h => omega
  · have hlt : oddColMask < 2 ^ 18 := by decide
    have hlt' : oddColMask < 2 ^ i := Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow hlt']
    simp [hi]

private theorem testBit_rangeMask (lo hi i : Nat) :
    (rangeMask lo hi).testBit i = decide (lo ≤ i ∧ i < hi) := by
  unfold rangeMask
  cases hle : Nat.ble hi lo
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hlt : lo < hi := nat_ble_false hle
    have h1 : Nat.shiftLeft 1 hi = 2 ^ hi := by
      change 1 <<< hi = 2 ^ hi; rw [Nat.shiftLeft_eq, Nat.one_mul]
    have h2 : Nat.shiftLeft 1 lo = 2 ^ lo := by
      change 1 <<< lo = 2 ^ lo; rw [Nat.shiftLeft_eq, Nat.one_mul]
    have hsub : Nat.sub (Nat.shiftLeft 1 hi) (Nat.shiftLeft 1 lo) =
        (2 ^ (hi - lo) - 1) <<< lo := by
      rw [h1, h2, Nat.shiftLeft_eq]
      change 2 ^ hi - 2 ^ lo = (2 ^ (hi - lo) - 1) * 2 ^ lo
      rw [Nat.sub_mul, Nat.one_mul, ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    rw [hsub, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
    by_cases hge : lo ≤ i
    · by_cases hi' : i < hi <;> simp [hge, hi', show (i - lo < hi - lo) ↔ i < hi by omega]
    · simp [hge]
  · simp only [↓reduceIte, Nat.zero_testBit]
    have hge : hi ≤ lo := nat_ble_true hle
    have : ¬ (lo ≤ i ∧ i < hi) := by omega
    simp [this]

private theorem nat_land_self_iff {a b : Nat} :
    Nat.land a b = a ↔ ∀ i, a.testBit i = true → b.testBit i = true := by
  constructor
  · intro heq i ha
    have hi := congrArg (fun x => x.testBit i) heq
    simp only [testBit_land, ha, Bool.true_and] at hi
    exact hi
  · intro h
    apply Nat.eq_of_testBit_eq; intro i
    rw [testBit_land]
    cases ha : a.testBit i
    · rfl
    · simp [h i ha]

private theorem nat_add_eq_xor_of_disjoint : ∀ (s a b : Nat), a + b ≤ s →
    (∀ i, (a.testBit i && b.testBit i) = false) → a + b = Nat.xor a b := by
  intro s
  induction s with
  | zero =>
      intro a b hle _
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha; subst hb; rfl
  | succ s ih =>
      intro a b hle hdisj
      by_cases hz : a = 0 ∧ b = 0
      · rcases hz with ⟨rfl, rfl⟩; rfl
      · have h0 := hdisj 0
        rw [Nat.testBit_zero, Nat.testBit_zero] at h0
        have hlt : a / 2 + b / 2 ≤ s := by omega
        have hdisj' : ∀ i, ((a / 2).testBit i && (b / 2).testBit i) = false := by
          intro i
          have hi := hdisj (i + 1)
          rw [Nat.testBit_succ, Nat.testBit_succ] at hi
          exact hi
        have hrec := ih (a / 2) (b / 2) hlt hdisj'
        have hcarry : a % 2 + b % 2 < 2 := by
          by_cases ha1 : a % 2 = 1
          · by_cases hb1 : b % 2 = 1
            · simp [ha1, hb1] at h0
            · omega
          · omega
        apply Nat.eq_of_testBit_eq; intro i
        cases i with
        | zero =>
            rw [testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
            have hmod : (a + b) % 2 = (a % 2 + b % 2) % 2 := by omega
            have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
            have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
            rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2 <;> simp_all
        | succ i' =>
            rw [testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
            have hdiv : (a + b) / 2 = a / 2 + b / 2 := by omega
            rw [hdiv, hrec, testBit_xor]

private theorem testBit_sub_of_subset {a b : Nat}
    (hsub : ∀ i, b.testBit i = true → a.testBit i = true) (i : Nat) :
    (Nat.sub a b).testBit i = (a.testBit i && !(b.testBit i)) := by
  have hdisj : ∀ j, ((Nat.xor a b).testBit j && b.testBit j) = false := by
    intro j
    rw [testBit_xor]
    cases hb : b.testBit j
    · simp
    · simp [hsub j hb]
  have hsum : Nat.xor a b + b = a := by
    rw [nat_add_eq_xor_of_disjoint (Nat.xor a b + b) (Nat.xor a b) b (Nat.le_refl _) hdisj]
    apply Nat.eq_of_testBit_eq; intro j
    rw [testBit_xor, testBit_xor]
    cases a.testBit j <;> cases b.testBit j <;> rfl
  have hsub_eq : Nat.sub a b = Nat.xor a b := by change a - b = Nat.xor a b; omega
  rw [hsub_eq, testBit_xor]
  cases hb : b.testBit i
  · simp
  · simp [hsub i hb]

private theorem testBit_sub_land (a b i : Nat) :
    (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  have hsub : ∀ j, (Nat.land a b).testBit j = true → a.testBit j = true := by
    intro j hj; rw [testBit_land, Bool.and_eq_true] at hj; exact hj.1
  rw [testBit_sub_of_subset hsub, testBit_land]
  cases a.testBit i <;> cases b.testBit i <;> rfl

private theorem testBit_add_of_disjoint {a b : Nat}
    (hdisj : ∀ i, (a.testBit i && b.testBit i) = false) (i : Nat) :
    (Nat.add a b).testBit i = (a.testBit i || b.testBit i) := by
  have heq : Nat.add a b = Nat.xor a b :=
    nat_add_eq_xor_of_disjoint (a + b) a b (Nat.le_refl _) hdisj
  rw [heq, testBit_xor]
  have hi := hdisj i
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all

private theorem testBit_land_xor_land (a b i : Nat) :
    (Nat.land a (Nat.xor a (Nat.land a b))).testBit i = (a.testBit i && !(b.testBit i)) := by
  simp only [testBit_land, testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> rfl

private theorem isOddN_eq_mod (x : Nat) : isOddN x = decide (x % 2 = 1) := by
  unfold isOddN
  have h1 : Nat.land x 1 = x % 2 := by
    change x &&& 1 = x % 2
    rw [Nat.and_one_is_mod]
  rw [h1]
  by_cases hx : x % 2 = 1
  · simp [hx]
  · have hx0 : x % 2 = 0 := by omega
    rw [hx0]; rfl

private theorem land_one_eq_mod (x : Nat) : Nat.land x 1 = x % 2 := by
  change x &&& 1 = x % 2
  exact Nat.and_one_is_mod x

private theorem testBit_stateB (s175 i : Nat) :
    (stateB s175).testBit i = (decide (i < 133) && s175.testBit i) := by
  unfold stateB
  rw [testBit_land, testBit_mask133, Bool.and_comm]

private theorem testBit_stateHF (s175 i : Nat) :
    (stateHF s175).testBit i = (decide (i < 42) && s175.testBit (133 + i)) := by
  unfold stateHF
  rw [testBit_land, testBit_shiftRight, testBit_mask42, Bool.and_comm]

private theorem stateB_high_zero (s175 : Nat) :
    ∀ i, 133 ≤ i → (stateB s175).testBit i = false := by
  intro i hi; rw [testBit_stateB]; simp [show ¬ (i < 133) by omega]

private theorem stateHF_high_zero (s175 : Nat) :
    ∀ i, 42 ≤ i → (stateHF s175).testBit i = false := by
  intro i hi; rw [testBit_stateHF]; simp [show ¬ (i < 42) by omega]

private theorem stateB_packState175 {B hf : Nat}
    (hB : ∀ i, 133 ≤ i → B.testBit i = false) :
    stateB (packState175 B hf) = B := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_stateB]; unfold packState175
  rw [testBit_lor, testBit_shiftLeft]
  by_cases hi : i < 133
  · have hnot : ¬ (133 ≤ i) := by omega
    simp [hi, hnot]
  · simp [hi, hB i (by omega)]

private theorem stateHF_packState175 {B hf : Nat}
    (hB : ∀ i, 133 ≤ i → B.testBit i = false)
    (hHF : ∀ i, 42 ≤ i → hf.testBit i = false) :
    stateHF (packState175 B hf) = hf := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_stateHF]; unfold packState175
  rw [testBit_lor, testBit_shiftLeft]
  by_cases hi : i < 42
  · have hge : 133 ≤ 133 + i := by omega
    have hsub : 133 + i - 133 = i := by omega
    rw [decide_eq_true hi, Bool.true_and, hB (133 + i) hge, Bool.false_or,
        decide_eq_true hge, Bool.true_and, hsub]
  · simp [hi, hHF i (by omega)]

private theorem colH_lt (hf c : Nat) : colH hf c < 16 := by
  unfold colH
  have h : Nat.land (Nat.shiftRight hf (Nat.mul 6 c)) 15 ≤ 15 := Nat.and_le_right
  omega

private theorem colF_lt (hf c : Nat) : colF hf c < 4 := by
  unfold colF
  have h : Nat.land (Nat.shiftRight hf (Nat.add (Nat.mul 6 c) 4)) 3 ≤ 3 := Nat.and_le_right
  omega

private theorem testBit_colH (hf c i : Nat) :
    (colH hf c).testBit i = (decide (i < 4) && hf.testBit (6 * c + i)) := by
  unfold colH
  rw [testBit_land, testBit_shiftRight, testBit_15, Bool.and_comm]
  rfl

private theorem testBit_colF (hf c i : Nat) :
    (colF hf c).testBit i = (decide (i < 2) && hf.testBit (6 * c + 4 + i)) := by
  unfold colF
  rw [testBit_land, testBit_shiftRight, testBit_3, Bool.and_comm]
  rfl

private theorem testBit_lt_of_ge {x n i : Nat} (hx : x < 2 ^ n) (hi : n ≤ i) :
    x.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hi))

private theorem testBit_setColHF {hf c h f i : Nat}
    (hh : h < 16) (hf4 : f < 4) :
    (setColHF hf c h f).testBit i =
      if 6 * c ≤ i ∧ i < 6 * c + 6 then
        if i < 6 * c + 4 then h.testBit (i - 6 * c)
        else f.testBit (i - (6 * c + 4))
      else hf.testBit i := by
  unfold setColHF
  rw [testBit_lor, testBit_land_xor_land, testBit_shiftLeft, testBit_shiftLeft,
      testBit_63, testBit_lor, testBit_shiftLeft]
  have hmul : Nat.mul 6 c = 6 * c := rfl
  rw [hmul]
  by_cases hin : 6 * c ≤ i ∧ i < 6 * c + 6
  · have hle : 6 * c ≤ i := hin.1
    have hlt6 : i - 6 * c < 6 := by omega
    rw [ite_eq_left hin]
    simp only [hle, hlt6, decide_true, Bool.and_self, Bool.not_true, Bool.and_false,
      Bool.false_or, Bool.true_and]
    by_cases h4 : i < 6 * c + 4
    · have hnot4 : ¬ (4 ≤ i - 6 * c) := by omega
      rw [ite_eq_left h4]; simp [hnot4]
    · have hge4 : 4 ≤ i - 6 * c := by omega
      have hbh : h.testBit (i - 6 * c) = false := testBit_lt_of_ge (n := 4) hh hge4
      have hsub : i - 6 * c - 4 = i - (6 * c + 4) := by omega
      rw [ite_eq_right h4, hbh, Bool.false_or, decide_eq_true hge4, Bool.true_and, hsub]
  · rw [ite_eq_right hin]
    by_cases hle : 6 * c ≤ i
    · have hge6 : ¬ (i - 6 * c < 6) := by omega
      have hbh : h.testBit (i - 6 * c) = false := testBit_lt_of_ge (n := 4) hh (by omega)
      have hbf : f.testBit (i - 6 * c - 4) = false := testBit_lt_of_ge (n := 2) hf4 (by omega)
      simp [hle, hge6, hbh, hbf]
    · simp [hle]

private theorem setColHF_high_zero {hf c h f : Nat}
    (hc : c < 7) (hh : h < 16) (hf4 : f < 4)
    (hHF : ∀ i, 42 ≤ i → hf.testBit i = false) :
    ∀ i, 42 ≤ i → (setColHF hf c h f).testBit i = false := by
  intro i hi
  rw [testBit_setColHF hh hf4]
  have hout : ¬ (6 * c ≤ i ∧ i < 6 * c + 6) := by omega
  rw [ite_eq_right hout]
  exact hHF i hi

private theorem colH_setColHF_eq {hf c h f : Nat} (hh : h < 16) (hf4 : f < 4) :
    colH (setColHF hf c h f) c = h := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_colH, testBit_setColHF hh hf4]
  by_cases hi : i < 4
  · have hin : 6 * c ≤ 6 * c + i ∧ 6 * c + i < 6 * c + 6 := by omega
    have h4 : 6 * c + i < 6 * c + 4 := by omega
    have hsub : 6 * c + i - 6 * c = i := by omega
    rw [decide_eq_true hi, Bool.true_and, ite_eq_left hin, ite_eq_left h4, hsub]
  · rw [decide_eq_false hi, Bool.false_and]
    exact (testBit_lt_of_ge (n := 4) hh (by omega)).symm

private theorem colF_setColHF_eq {hf c h f : Nat} (hh : h < 16) (hf4 : f < 4) :
    colF (setColHF hf c h f) c = f := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_colF, testBit_setColHF hh hf4]
  by_cases hi : i < 2
  · have hin : 6 * c ≤ 6 * c + 4 + i ∧ 6 * c + 4 + i < 6 * c + 6 := by omega
    have h4 : ¬ (6 * c + 4 + i < 6 * c + 4) := by omega
    have hsub : 6 * c + 4 + i - (6 * c + 4) = i := by omega
    rw [decide_eq_true hi, Bool.true_and, ite_eq_left hin, ite_eq_right h4, hsub]
  · rw [decide_eq_false hi, Bool.false_and]
    exact (testBit_lt_of_ge (n := 2) hf4 (by omega)).symm

private theorem colH_setColHF_ne {hf c d h f : Nat} (hne : d ≠ c) (hh : h < 16) (hf4 : f < 4) :
    colH (setColHF hf c h f) d = colH hf d := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_colH, testBit_colH]
  by_cases hi : i < 4
  · rw [decide_eq_true hi, Bool.true_and, Bool.true_and, testBit_setColHF hh hf4]
    have hout : ¬ (6 * c ≤ 6 * d + i ∧ 6 * d + i < 6 * c + 6) := by omega
    rw [ite_eq_right hout]
  · simp [hi]

private theorem colF_setColHF_ne {hf c d h f : Nat} (hne : d ≠ c) (hh : h < 16) (hf4 : f < 4) :
    colF (setColHF hf c h f) d = colF hf d := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_colF, testBit_colF]
  by_cases hi : i < 2
  · rw [decide_eq_true hi, Bool.true_and, Bool.true_and, testBit_setColHF hh hf4]
    have hout : ¬ (6 * c ≤ 6 * d + 4 + i ∧ 6 * d + 4 + i < 6 * c + 6) := by omega
    rw [ite_eq_right hout]
  · simp [hi]

private theorem setColHF_16_eq {hf c f : Nat} (hf1 : f = 0 ∨ f = 1) :
    setColHF hf c 16 f = setColHF hf c 0 1 := by
  unfold setColHF
  rcases hf1 with rfl | rfl <;> rfl

private theorem mirrorB19_high_zero (B : Nat) :
    ∀ i, 133 ≤ i → (mirrorB19 B).testBit i = false := by
  intro i hi
  unfold mirrorB19
  simp only [testBit_lor, testBit_shiftLeft, testBit_land, testBit_shiftRight, testBit_mask19]
  have h0 : ¬ (i < 19) := by omega
  have h1 : ¬ (i - 19 < 19) := by omega
  have h2 : ¬ (i - 38 < 19) := by omega
  have h3 : ¬ (i - 57 < 19) := by omega
  have h4 : ¬ (i - 76 < 19) := by omega
  have h5 : ¬ (i - 95 < 19) := by omega
  have h6 : ¬ (i - 114 < 19) := by omega
  simp [h0, h1, h2, h3, h4, h5, h6]

private theorem mirrorHF_high_zero (hf : Nat) :
    ∀ i, 42 ≤ i → (mirrorHF hf).testBit i = false := by
  intro i hi
  unfold mirrorHF
  simp only [testBit_lor, testBit_shiftLeft, testBit_land, testBit_shiftRight, testBit_63]
  have h0 : ¬ (i < 6) := by omega
  have h1 : ¬ (i - 6 < 6) := by omega
  have h2 : ¬ (i - 12 < 6) := by omega
  have h3 : ¬ (i - 18 < 6) := by omega
  have h4 : ¬ (i - 24 < 6) := by omega
  have h5 : ¬ (i - 30 < 6) := by omega
  have h6 : ¬ (i - 36 < 6) := by omega
  simp [h0, h1, h2, h3, h4, h5, h6]

private theorem testBit_mirrorB19 (B : Nat) (c : Fin 7) (r : Nat) (hr : r < 19) :
    (mirrorB19 B).testBit (idx19 c.val r) = B.testBit (idx19 c.rev.val r) := by
  rcases c with ⟨v, hv⟩
  unfold mirrorB19 idx19
  simp only [Fin.val_rev, testBit_lor, testBit_shiftLeft, testBit_land, testBit_shiftRight,
    testBit_mask19]
  match v, hv with
  | 0, _ =>
      simp [hr, show ¬ (19 ≤ r) by omega, show ¬ (38 ≤ r) by omega, show ¬ (57 ≤ r) by omega,
            show ¬ (76 ≤ r) by omega, show ¬ (95 ≤ r) by omega, show ¬ (114 ≤ r) by omega]
  | 1, _ =>
      simp [show ¬ (19 + r < 19) by omega, show 19 ≤ 19 + r by omega, show 19 + r - 19 = r by omega,
            hr, show ¬ (38 ≤ 19 + r) by omega, show ¬ (57 ≤ 19 + r) by omega,
            show ¬ (76 ≤ 19 + r) by omega, show ¬ (95 ≤ 19 + r) by omega,
            show ¬ (114 ≤ 19 + r) by omega]
  | 2, _ =>
      simp [show ¬ (38 + r < 19) by omega, show ¬ (38 + r - 19 < 19) by omega,
            show 38 ≤ 38 + r by omega, show 38 + r - 38 = r by omega, hr,
            show ¬ (57 ≤ 38 + r) by omega, show ¬ (76 ≤ 38 + r) by omega,
            show ¬ (95 ≤ 38 + r) by omega, show ¬ (114 ≤ 38 + r) by omega]
  | 3, _ =>
      simp [show ¬ (57 + r < 19) by omega, show ¬ (57 + r - 19 < 19) by omega,
            show ¬ (57 + r - 38 < 19) by omega, show 57 ≤ 57 + r by omega,
            show 57 + r - 57 = r by omega, hr, show ¬ (76 ≤ 57 + r) by omega,
            show ¬ (95 ≤ 57 + r) by omega, show ¬ (114 ≤ 57 + r) by omega]
  | 4, _ =>
      simp [show ¬ (76 + r < 19) by omega, show ¬ (76 + r - 19 < 19) by omega,
            show ¬ (76 + r - 38 < 19) by omega, show ¬ (76 + r - 57 < 19) by omega,
            show 76 ≤ 76 + r by omega, show 76 + r - 76 = r by omega, hr,
            show ¬ (95 ≤ 76 + r) by omega, show ¬ (114 ≤ 76 + r) by omega]
  | 5, _ =>
      simp [show ¬ (95 + r < 19) by omega, show ¬ (95 + r - 19 < 19) by omega,
            show ¬ (95 + r - 38 < 19) by omega, show ¬ (95 + r - 57 < 19) by omega,
            show ¬ (95 + r - 76 < 19) by omega, show 95 ≤ 95 + r by omega,
            show 95 + r - 95 = r by omega, hr, show ¬ (114 ≤ 95 + r) by omega]
  | 6, _ =>
      simp [show ¬ (114 + r < 19) by omega, show ¬ (114 + r - 19 < 19) by omega,
            show ¬ (114 + r - 38 < 19) by omega, show ¬ (114 + r - 57 < 19) by omega,
            show ¬ (114 + r - 76 < 19) by omega, show ¬ (114 + r - 95 < 19) by omega,
            show 114 ≤ 114 + r by omega, show 114 + r - 114 = r by omega, hr]

private theorem testBit_mirrorHF (hf : Nat) (c : Fin 7) (k : Nat) (hk : k < 6) :
    (mirrorHF hf).testBit (6 * c.val + k) = hf.testBit (6 * c.rev.val + k) := by
  rcases c with ⟨v, hv⟩
  unfold mirrorHF
  simp only [Fin.val_rev, testBit_lor, testBit_shiftLeft, testBit_land, testBit_shiftRight,
    testBit_63]
  match v, hv with
  | 0, _ =>
      simp [hk, show ¬ (6 ≤ k) by omega, show ¬ (12 ≤ k) by omega, show ¬ (18 ≤ k) by omega,
            show ¬ (24 ≤ k) by omega, show ¬ (30 ≤ k) by omega, show ¬ (36 ≤ k) by omega]
  | 1, _ =>
      simp [show ¬ (6 + k < 6) by omega, show 6 ≤ 6 + k by omega, show 6 + k - 6 = k by omega,
            hk, show ¬ (12 ≤ 6 + k) by omega, show ¬ (18 ≤ 6 + k) by omega,
            show ¬ (24 ≤ 6 + k) by omega, show ¬ (30 ≤ 6 + k) by omega,
            show ¬ (36 ≤ 6 + k) by omega]
  | 2, _ =>
      simp [show ¬ (12 + k < 6) by omega, show ¬ (12 + k - 6 < 6) by omega,
            show 12 ≤ 12 + k by omega, show 12 + k - 12 = k by omega, hk,
            show ¬ (18 ≤ 12 + k) by omega, show ¬ (24 ≤ 12 + k) by omega,
            show ¬ (30 ≤ 12 + k) by omega, show ¬ (36 ≤ 12 + k) by omega]
  | 3, _ =>
      simp [show ¬ (18 + k < 6) by omega, show ¬ (18 + k - 6 < 6) by omega,
            show ¬ (18 + k - 12 < 6) by omega, show 18 ≤ 18 + k by omega,
            show 18 + k - 18 = k by omega, hk, show ¬ (24 ≤ 18 + k) by omega,
            show ¬ (30 ≤ 18 + k) by omega, show ¬ (36 ≤ 18 + k) by omega]
  | 4, _ =>
      simp [show ¬ (24 + k < 6) by omega, show ¬ (24 + k - 6 < 6) by omega,
            show ¬ (24 + k - 12 < 6) by omega, show ¬ (24 + k - 18 < 6) by omega,
            show 24 ≤ 24 + k by omega, show 24 + k - 24 = k by omega, hk,
            show ¬ (30 ≤ 24 + k) by omega, show ¬ (36 ≤ 24 + k) by omega]
  | 5, _ =>
      simp [show ¬ (30 + k < 6) by omega, show ¬ (30 + k - 6 < 6) by omega,
            show ¬ (30 + k - 12 < 6) by omega, show ¬ (30 + k - 18 < 6) by omega,
            show ¬ (30 + k - 24 < 6) by omega, show 30 ≤ 30 + k by omega,
            show 30 + k - 30 = k by omega, hk, show ¬ (36 ≤ 30 + k) by omega]
  | 6, _ =>
      simp [show ¬ (36 + k < 6) by omega, show ¬ (36 + k - 6 < 6) by omega,
            show ¬ (36 + k - 12 < 6) by omega, show ¬ (36 + k - 18 < 6) by omega,
            show ¬ (36 + k - 24 < 6) by omega, show ¬ (36 + k - 30 < 6) by omega,
            show 36 ≤ 36 + k by omega, show 36 + k - 36 = k by omega, hk]

private theorem colH_mirrorHF (hf : Nat) (c : Fin 7) :
    colH (mirrorHF hf) c.val = colH hf c.rev.val := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_colH, testBit_colH]
  by_cases hi : i < 4
  · rw [decide_eq_true hi, Bool.true_and, Bool.true_and]
    exact testBit_mirrorHF hf c i (by omega)
  · simp [hi]

private theorem colF_mirrorHF (hf : Nat) (c : Fin 7) :
    colF (mirrorHF hf) c.val = colF hf c.rev.val := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_colF, testBit_colF]
  by_cases hi : i < 2
  · rw [decide_eq_true hi, Bool.true_and, Bool.true_and]
    have h := testBit_mirrorHF hf c (4 + i) (by omega)
    simpa [Nat.add_assoc] using h
  · simp [hi]

private theorem stateB_mirrorState175 (s175 : Nat) :
    stateB (mirrorState175 s175) = mirrorB19 (stateB s175) :=
  stateB_packState175 (mirrorB19_high_zero _)

private theorem stateHF_mirrorState175 (s175 : Nat) :
    stateHF (mirrorState175 s175) = mirrorHF (stateHF s175) :=
  stateHF_packState175 (mirrorB19_high_zero _) (mirrorHF_high_zero _)

/-! ## Section 2: `HeightOk`, `Matches5`, and Root/Mirror Helpers -/

def HeightOk (cfg : C5Cfg) (H : Nat) : Prop :=
  H % 2 = 0 ∧ if cfg.fixedH then H = cfg.cap else cfg.cap + 2 ≤ H

structure Matches5 (H : Nat) (cfg : C5Cfg) (s175 : Nat) (b : Board) : Prop where
  valid : Valid H b
  turn_white : toMove b = .white
  height_ge : ∀ c : Fin 7, colH (stateHF s175) c.val ≤ (b c).length
  exact_below : ∀ (c : Fin 7) (r : Nat), r < colH (stateHF s175) c.val →
    (stone (b c) r = some .black ↔ (stateB s175).testBit (idx19 c.val r) = true) ∧
    (stone (b c) r = some .white ↔ (stateB s175).testBit (idx19 c.val r) = false)
  col_sem : ∀ c : Fin 7,
    let h := colH (stateHF s175) c.val
    let f := colF (stateHF s175) c.val
    match f with
    | 0 => if h < cfg.cap then (b c).length = h
           else ((b c).length - h) % 2 = 0 ∧ ClaimevenCol h (b c)
    | 1 => (b c).length = H ∧ ClaimevenCol h (b c) ∧
           (if cfg.fixedH then h = H else h % 2 = 1)
    | 2 => h % 2 = 1 ∧ ((b c).length - h) % 2 = 1 ∧
           ∃ k : Nat, h + 2 * k < (b c).length ∧ FlippedCol h k (b c)
    | _ => ((b c).length - h) % 2 = 0 ∧ ClaimevenCol h (b c)

theorem matches5_of_exact {H : Nat} {cfg : C5Cfg} {s175 : Nat} {b : Board}
    (hval : Valid H b)
    (htm : toMove b = .white)
    (hh : ∀ c : Fin 7, colH (stateHF s175) c.val = (b c).length)
    (hlt : ∀ c : Fin 7, (b c).length < cfg.cap)
    (hf : ∀ c : Fin 7, colF (stateHF s175) c.val = 0)
    (hex : ∀ (c : Fin 7) (r : Nat), r < (b c).length →
      (stone (b c) r = some .black ↔ (stateB s175).testBit (idx19 c.val r) = true) ∧
      (stone (b c) r = some .white ↔ (stateB s175).testBit (idx19 c.val r) = false)) :
    Matches5 H cfg s175 b where
  valid := hval
  turn_white := htm
  height_ge := fun c => by rw [hh c]; exact Nat.le_refl _
  exact_below := fun c r hr => hex c r (by rwa [hh c] at hr)
  col_sem := fun c => by
    dsimp only
    rw [hf c, hh c]
    simp [hlt c]

theorem matches5_mirror {H : Nat} {cfg : C5Cfg} {s175 : Nat} {b : Board}
    (hm : Matches5 H cfg (mirrorState175 s175) b) :
    Matches5 H cfg s175 (mirrorBoard b) where
  valid := fun c => hm.valid c.rev
  turn_white := by rw [toMove_mirrorBoard]; exact hm.turn_white
  height_ge := fun c => by
    have h := hm.height_ge c.rev
    rw [stateHF_mirrorState175, colH_mirrorHF, Fin.rev_rev] at h
    exact h
  exact_below := fun c r hr => by
    have hr' : r < colH (stateHF (mirrorState175 s175)) c.rev.val := by
      rw [stateHF_mirrorState175, colH_mirrorHF, Fin.rev_rev]; exact hr
    have h := hm.exact_below c.rev r hr'
    have hr19 : r < 19 := Nat.lt_trans hr (Nat.lt_trans (colH_lt _ _) (by decide))
    rw [stateB_mirrorState175, testBit_mirrorB19 _ c.rev r hr19, Fin.rev_rev] at h
    exact h
  col_sem := fun c => by
    have h := hm.col_sem c.rev
    dsimp only at h ⊢
    rw [stateHF_mirrorState175, colH_mirrorHF, colF_mirrorHF, Fin.rev_rev] at h
    exact h

theorem matches5_mirror_to {H : Nat} {cfg : C5Cfg} {s175 : Nat} {b : Board}
    (hm : Matches5 H cfg s175 b) :
    Matches5 H cfg (mirrorState175 s175) (mirrorBoard b) where
  valid := fun c => hm.valid c.rev
  turn_white := by rw [toMove_mirrorBoard]; exact hm.turn_white
  height_ge := fun c => by
    rw [stateHF_mirrorState175, colH_mirrorHF]; exact hm.height_ge c.rev
  exact_below := fun c r hr => by
    rw [stateHF_mirrorState175, colH_mirrorHF] at hr
    have hr19 : r < 19 := Nat.lt_trans hr (Nat.lt_trans (colH_lt _ _) (by decide))
    rw [stateB_mirrorState175, testBit_mirrorB19 _ c r hr19]
    exact hm.exact_below c.rev r hr
  col_sem := fun c => by
    dsimp only
    rw [stateHF_mirrorState175, colH_mirrorHF, colF_mirrorHF]
    exact hm.col_sem c.rev

private theorem matches5_zero_false {H : Nat} {cfg : C5Cfg} {b : Board}
    (hcap : 6 ≤ cfg.cap) (hm : Matches5 H cfg 0 b) : False := by
  have hlen : ∀ c : Fin 7, (b c).length = 0 := by
    intro c
    have hcs := hm.col_sem c
    have hH0 : colH (stateHF 0) c.val = 0 := by unfold colH stateHF; simp
    have hF0 : colF (stateHF 0) c.val = 0 := by unfold colF stateHF; simp
    dsimp only at hcs
    rw [hH0, hF0] at hcs
    simp only [show 0 < cfg.cap by omega, ↓reduceIte] at hcs
    exact hcs
  have htot : totalStones b = 0 := by
    unfold totalStones
    rw [hlen 0, hlen 1, hlen 2, hlen 3, hlen 4, hlen 5, hlen 6]
  have htm := hm.turn_white
  unfold toMove at htm
  rw [htot] at htm
  simp at htm

/-! ## Section 3: `PTree.get175`, `checkLeafStream`, and `checkSubtree` Soundness -/

private theorem checkLeafStream_spec {dag : C5Dag} {base rem sChunk pStream : Nat}
    (hok : checkLeafStream dag base rem sChunk pStream = true) :
    ∀ k < rem, base + k < dag.numNodes →
      ∃ ps ps', check5Step dag (base + k)
        (Nat.land (Nat.shiftRight sChunk (Nat.mul 175 k)) mask175) ps = some ps' := by
  induction rem generalizing base sChunk pStream with
  | zero => intro k hk; omega
  | succ rem ih =>
      intro k hk hlt
      unfold checkLeafStream at hok
      have hnb : Nat.ble dag.numNodes base = false := by
        cases hb : Nat.ble dag.numNodes base
        · rfl
        · have := nat_ble_true hb; omega
      rw [hnb] at hok
      simp only [Bool.false_eq_true, ↓reduceIte] at hok
      cases hstep : check5Step dag base (Nat.land sChunk mask175) pStream with
      | none => rw [hstep] at hok; cases hok
      | some pNext =>
          rw [hstep] at hok
          cases k with
          | zero =>
              refine ⟨pStream, pNext, ?_⟩
              simpa using hstep
          | succ k' =>
              have hrec := ih hok k' (by omega) (by change base + 1 + k' < dag.numNodes; omega)
              have e1 : Nat.add base 1 + k' = base + (k' + 1) := by change base + 1 + k' = base + (k' + 1); omega
              have e2 : Nat.shiftRight (Nat.shiftRight sChunk 175) (Nat.mul 175 k') =
                        Nat.shiftRight sChunk (Nat.mul 175 (k' + 1)) := by
                apply Nat.eq_of_testBit_eq; intro j
                simp only [testBit_shiftRight]
                congr 1; change 175 + (175 * k' + j) = 175 * (k' + 1) + j; omega
              rw [e1, e2] at hrec
              exact hrec

private theorem get175_go_congr {leaf1 leaf2 slot d bit : Nat} {t : PTree}
    (hbit : 0 < d → bit = 2 ^ (d - 1))
    (heq : ∀ k < d, leaf1.testBit k = leaf2.testBit k) :
    PTree.get175.go leaf1 slot d bit t = PTree.get175.go leaf2 slot d bit t := by
  induction d generalizing bit t with
  | zero =>
      cases t <;> rfl
  | succ d ih =>
      cases t with
      | empty => rfl
      | leaf _ => rfl
      | node l r =>
          unfold PTree.get175.go
          have hb : bit = 2 ^ d := hbit (Nat.succ_pos d)
          have hland : ∀ x : Nat, Nat.beq (Nat.land x (2 ^ d)) 0 = !(x.testBit d) := by
            intro x
            by_cases hxt : x.testBit d = true
            · have hne : Nat.land x (2 ^ d) ≠ 0 := by
                intro hz
                have hd := congrArg (fun n => n.testBit d) hz
                rw [testBit_land, hxt, Nat.testBit_two_pow_self, Nat.zero_testBit] at hd
                cases hd
              have hb0 : Nat.beq (Nat.land x (2 ^ d)) 0 = false := by
                cases h : Nat.beq (Nat.land x (2 ^ d)) 0
                · rfl
                · rw [Nat.beq_eq] at h; exact absurd h hne
              rw [hb0, hxt]; rfl
            · have hxf : x.testBit d = false := by cases hx : x.testBit d <;> simp_all
              have hz : Nat.land x (2 ^ d) = 0 := by
                apply Nat.eq_of_testBit_eq; intro j
                rw [testBit_land, Nat.testBit_two_pow, Nat.zero_testBit]
                by_cases hdj : d = j
                · subst hdj; simp [hxf]
                · simp [hdj]
              rw [hz, hxf]; rfl
          rw [hb, hland leaf1, hland leaf2, heq d (by omega)]
          have hbit' : 0 < d → Nat.shiftRight (2 ^ d) 1 = 2 ^ (d - 1) := by
            intro hd
            change 2 ^ d >>> 1 = 2 ^ (d - 1)
            rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
            cases d with
            | zero => omega
            | succ d' => simp [Nat.pow_succ]
          cases leaf2.testBit d
          · exact ih hbit' (fun k hk => heq k (by omega))
          · exact ih hbit' (fun k hk => heq k (by omega))

private theorem get175_mod (chunkLog depth : Nat) (t : PTree) (idx : Nat) :
    PTree.get175 chunkLog depth t idx =
    PTree.get175 chunkLog depth t (idx % 2 ^ (depth + chunkLog)) := by
  unfold PTree.get175
  dsimp only
  have hslot : Nat.land idx (Nat.sub (Nat.shiftLeft 1 chunkLog) 1) =
               Nat.land (idx % 2 ^ (depth + chunkLog)) (Nat.sub (Nat.shiftLeft 1 chunkLog) 1) := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [testBit_land, testBit_land, testBit_pow2_sub_one', Nat.testBit_mod_two_pow]
    by_cases hj : j < chunkLog
    · have hj2 : j < depth + chunkLog := by omega
      simp [hj, hj2]
    · simp [hj]
  rw [hslot]
  apply get175_go_congr
  · intro _
    change 1 <<< (depth - 1) = 2 ^ (depth - 1)
    rw [Nat.shiftLeft_eq, Nat.one_mul]
  · intro k hk
    rw [testBit_shiftRight, testBit_shiftRight, Nat.testBit_mod_two_pow]
    have hk2 : chunkLog + k < depth + chunkLog := by omega
    simp [hk2]

private theorem checkSubtree_go_spec {dag : C5Dag} :
    ∀ (d pref : Nat) (sSub pSub : PTree) (leafIdx slot bit : Nat),
      checkSubtree dag d pref sSub pSub = true →
      (0 < d → bit = 2 ^ (d - 1)) →
      slot < 2 ^ dag.chunkLog →
      pref * 2 ^ d ≤ leafIdx →
      leafIdx < (pref + 1) * 2 ^ d →
      leafIdx * 2 ^ dag.chunkLog + slot < dag.numNodes →
      let s := PTree.get175.go leafIdx slot d bit sSub
      s = 0 ∨ ∃ ps ps', check5Step dag (leafIdx * 2 ^ dag.chunkLog + slot) s ps = some ps'
  | 0, pref, .empty, .empty, _, _, _, _, _, _, _, _, _ => Or.inl rfl
  | 0, pref, .leaf sChunk, .leaf pStream, leafIdx, slot, _, hok, _, hslot, hlo, hhi, hlt => by
      have hleaf : leafIdx = pref := by simp at hlo hhi; omega
      subst hleaf
      simp only [checkSubtree] at hok
      have hsh1 : Nat.shiftLeft leafIdx dag.chunkLog = leafIdx * 2 ^ dag.chunkLog := by
        change leafIdx <<< dag.chunkLog = leafIdx * 2 ^ dag.chunkLog
        exact Nat.shiftLeft_eq leafIdx dag.chunkLog
      have hsh2 : Nat.shiftLeft 1 dag.chunkLog = 2 ^ dag.chunkLog := by
        change 1 <<< dag.chunkLog = 2 ^ dag.chunkLog
        rw [Nat.shiftLeft_eq, Nat.one_mul]
      rw [hsh1, hsh2] at hok
      exact Or.inr (checkLeafStream_spec hok slot hslot hlt)
  | 0, _, .empty, .leaf _, _, _, _, hok, _, _, _, _, _ => by cases hok
  | 0, _, .empty, .node _ _, _, _, _, hok, _, _, _, _, _ => by cases hok
  | 0, _, .leaf _, .empty, _, _, _, hok, _, _, _, _, _ => by cases hok
  | 0, _, .leaf _, .node _ _, _, _, _, hok, _, _, _, _, _ => by cases hok
  | 0, _, .node _ _, _, _, _, _, hok, _, _, _, _, _ => by cases hok
  | d + 1, _, .empty, .empty, _, _, _, _, _, _, _, _, _ => Or.inl rfl
  | d + 1, pref, .node sl sr, .node pl pr, leafIdx, slot, bit, hok, hbit, hslot, hlo, hhi, hlt => by
      simp only [checkSubtree, Bool.and_eq_true] at hok
      unfold PTree.get175.go
      have hb : bit = 2 ^ d := hbit (Nat.succ_pos d)
      rw [hb]
      have hbit' : 0 < d → Nat.shiftRight (2 ^ d) 1 = 2 ^ (d - 1) := by
        intro hd
        change 2 ^ d >>> 1 = 2 ^ (d - 1)
        rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
        cases d with
        | zero => omega
        | succ d' => simp [Nat.pow_succ]
      have hlo' : pref * 2 ^ (d + 1) = (2 * pref) * 2 ^ d := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ d) 2, ← Nat.mul_assoc, Nat.mul_comm pref 2]
      have hhi' : (pref + 1) * 2 ^ (d + 1) = (2 * pref + 2) * 2 ^ d := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ d) 2, ← Nat.mul_assoc, Nat.mul_comm (pref + 1) 2]
        have : 2 * (pref + 1) = 2 * pref + 2 := by omega
        rw [this]
      rw [hlo'] at hlo
      rw [hhi'] at hhi
      have htest : leafIdx.testBit d = decide ((2 * pref + 1) * 2 ^ d ≤ leafIdx) := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hdiv_lo : 2 * pref ≤ leafIdx / 2 ^ d :=
          (Nat.le_div_iff_mul_le (Nat.two_pow_pos d)).mpr hlo
        have hdiv_hi : leafIdx / 2 ^ d < 2 * pref + 2 :=
          (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d)).mpr hhi
        by_cases hge : (2 * pref + 1) * 2 ^ d ≤ leafIdx
        · have hdiv : leafIdx / 2 ^ d = 2 * pref + 1 := by
            have := (Nat.le_div_iff_mul_le (Nat.two_pow_pos d)).mpr hge
            omega
          simp [hge, hdiv]
        · have hdiv : leafIdx / 2 ^ d = 2 * pref := by
            have hlt1 : leafIdx / 2 ^ d < 2 * pref + 1 :=
              (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d)).mpr (Nat.lt_of_not_ge hge)
            omega
          simp [hge, hdiv]
      have hland : Nat.beq (Nat.land leafIdx (2 ^ d)) 0 = !(leafIdx.testBit d) := by
        by_cases hxt : leafIdx.testBit d = true
        · have hne : Nat.land leafIdx (2 ^ d) ≠ 0 := by
            intro hz
            have hd := congrArg (fun n => n.testBit d) hz
            rw [testBit_land, hxt, Nat.testBit_two_pow_self, Nat.zero_testBit] at hd
            cases hd
          have hb0 : Nat.beq (Nat.land leafIdx (2 ^ d)) 0 = false := by
            cases h : Nat.beq (Nat.land leafIdx (2 ^ d)) 0
            · rfl
            · rw [Nat.beq_eq] at h; exact absurd h hne
          rw [hb0, hxt]; rfl
        · have hxf : leafIdx.testBit d = false := by cases hx : leafIdx.testBit d <;> simp_all
          have hz : Nat.land leafIdx (2 ^ d) = 0 := by
            apply Nat.eq_of_testBit_eq; intro j
            rw [testBit_land, Nat.testBit_two_pow, Nat.zero_testBit]
            by_cases hdj : d = j
            · subst hdj; simp [hxf]
            · simp [hdj]
          rw [hz, hxf]; rfl
      rw [hland, htest]
      by_cases hge : (2 * pref + 1) * 2 ^ d ≤ leafIdx
      · simp only [hge, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact checkSubtree_go_spec d (Nat.add (Nat.mul 2 pref) 1) sr pr leafIdx slot
          (Nat.shiftRight (2 ^ d) 1) hok.2 hbit' hslot hge
          (by change leafIdx < (2 * pref + 2) * 2 ^ d; exact hhi) hlt
      · simp only [hge, decide_false, Bool.not_false, ↓reduceIte]
        exact checkSubtree_go_spec d (Nat.mul 2 pref) sl pl leafIdx slot
          (Nat.shiftRight (2 ^ d) 1) hok.1 hbit' hslot hlo
          (Nat.lt_of_not_ge hge) hlt
  | _ + 1, _, .empty, .leaf _, _, _, _, hok, _, _, _, _, _ => by cases hok
  | _ + 1, _, .empty, .node _ _, _, _, _, hok, _, _, _, _, _ => by cases hok
  | _ + 1, _, .leaf _, _, _, _, _, hok, _, _, _, _, _ => by cases hok
  | _ + 1, _, .node _ _, .empty, _, _, _, hok, _, _, _, _, _ => by cases hok
  | _ + 1, _, .node _ _, .leaf _, _, _, _, hok, _, _, _, _, _ => by cases hok

private theorem checkSubtree_sound {dag : C5Dag} {proofTree : PTree}
    (hsub : checkSubtree dag dag.stateDepth 0 dag.stateTree proofTree = true)
    {j : Nat} (hj_num : j < dag.numNodes) (hj_cap : j < 2 ^ (dag.stateDepth + dag.chunkLog)) :
    let s := PTree.get175 dag.chunkLog dag.stateDepth dag.stateTree j
    s = 0 ∨ ∃ ps ps', check5Step dag j s ps = some ps' := by
  dsimp only
  unfold PTree.get175
  dsimp only
  have hslot_eq : Nat.land j (Nat.sub (Nat.shiftLeft 1 dag.chunkLog) 1) = j % 2 ^ dag.chunkLog := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [testBit_land, testBit_pow2_sub_one', Nat.testBit_mod_two_pow, Bool.and_comm]
  have hleaf_eq : Nat.shiftRight j dag.chunkLog = j / 2 ^ dag.chunkLog := by
    change j >>> dag.chunkLog = j / 2 ^ dag.chunkLog
    exact Nat.shiftRight_eq_div_pow j dag.chunkLog
  have hre : (Nat.shiftRight j dag.chunkLog) * 2 ^ dag.chunkLog +
      Nat.land j (Nat.sub (Nat.shiftLeft 1 dag.chunkLog) 1) = j := by
    rw [hleaf_eq, hslot_eq]
    have := Nat.div_add_mod j (2 ^ dag.chunkLog)
    rw [Nat.mul_comm] at this
    exact this
  have hslot_lt : Nat.land j (Nat.sub (Nat.shiftLeft 1 dag.chunkLog) 1) < 2 ^ dag.chunkLog := by
    rw [hslot_eq]; exact Nat.mod_lt j (Nat.two_pow_pos _)
  have hleaf_lt : Nat.shiftRight j dag.chunkLog < (0 + 1) * 2 ^ dag.stateDepth := by
    rw [hleaf_eq, Nat.zero_add, Nat.one_mul]
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by rwa [← Nat.pow_add])
  have hbit : 0 < dag.stateDepth →
      Nat.shiftLeft 1 (Nat.sub dag.stateDepth 1) = 2 ^ (dag.stateDepth - 1) := by
    intro _
    change 1 <<< (dag.stateDepth - 1) = 2 ^ (dag.stateDepth - 1)
    rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hzero : 0 * 2 ^ dag.stateDepth ≤ Nat.shiftRight j dag.chunkLog := by
    rw [Nat.zero_mul]; exact Nat.zero_le _
  have hres := checkSubtree_go_spec dag.stateDepth 0 dag.stateTree proofTree
    (Nat.shiftRight j dag.chunkLog)
    (Nat.land j (Nat.sub (Nat.shiftLeft 1 dag.chunkLog) 1))
    (Nat.shiftLeft 1 (Nat.sub dag.stateDepth 1))
    hsub hbit hslot_lt hzero hleaf_lt (by rwa [hre])
  rwa [hre] at hres

/-! ## Section 4: Config Facts, Bitmasks, Column Invariants, Shift-Rule & Poison -/

private structure CfgFacts (cfg : C5Cfg) (H : Nat) : Prop where
  cap_ge6 : 6 ≤ cfg.cap
  cap_even : cfg.cap % 2 = 0
  H_even : H % 2 = 0
  cap_le : cfg.cap ≤ if cfg.fixedH then 16 else 12
  lowH_le_H : cfg.lowH ≤ H
  lowH_le_boardH : cfg.lowH ≤ cfg.boardH
  boardH_le17 : cfg.boardH ≤ 17
  fixed_eq : cfg.fixedH = true → H = cfg.cap ∧ cfg.boardH = cfg.cap ∧ cfg.lowH = cfg.cap
  univ_ge : cfg.fixedH = false → cfg.cap + 2 ≤ H ∧ cfg.boardH = 17 ∧ cfg.lowH = cfg.cap + 2

private theorem cfgFacts_of {cfg : C5Cfg} {H : Nat}
    (hv : cfg.valid = true) (hH : HeightOk cfg H) : CfgFacts cfg H := by
  rcases cfg with ⟨cap, fx⟩
  unfold C5Cfg.valid at hv
  unfold HeightOk at hH
  simp only [Bool.and_eq_true, Nat.beq_eq, land_one_eq_mod] at hv
  have hcap6 : 6 ≤ cap := nat_ble_true hv.1.1
  have hcap_ev : cap % 2 = 0 := hv.1.2
  cases fx
  · simp only [Bool.false_eq_true, ↓reduceIte] at hv hH
    have hcap12 : cap ≤ 12 := nat_ble_true hv.2
    refine ⟨hcap6, hcap_ev, hH.1, ?_, ?_, ?_, ?_, (fun h => by cases h), (fun _ => ?_)⟩
    · simpa using hcap12
    · unfold C5Cfg.lowH; simp only [Bool.false_eq_true, ↓reduceIte]; exact hH.2
    · unfold C5Cfg.lowH C5Cfg.boardH; simp only [Bool.false_eq_true, ↓reduceIte]
      change cap + 2 ≤ 17; omega
    · unfold C5Cfg.boardH; simp only [Bool.false_eq_true, ↓reduceIte]; exact Nat.le_refl 17
    · refine ⟨hH.2, ?_, ?_⟩
      · unfold C5Cfg.boardH; rfl
      · unfold C5Cfg.lowH; rfl
  · simp only [↓reduceIte] at hv hH
    have hcap16 : cap ≤ 16 := nat_ble_true hv.2
    refine ⟨hcap6, hcap_ev, hH.1, ?_, ?_, ?_, ?_, (fun _ => ?_), (fun h => by cases h)⟩
    · simpa using hcap16
    · unfold C5Cfg.lowH; simp only [↓reduceIte]; omega
    · unfold C5Cfg.lowH C5Cfg.boardH; simp only [↓reduceIte]; exact Nat.le_refl _
    · unfold C5Cfg.boardH; simp only [↓reduceIte]; omega
    · refine ⟨hH.2, ?_, ?_⟩
      · unfold C5Cfg.boardH; rfl
      · unfold C5Cfg.lowH; rfl

private theorem colValid5_le_lowH {cfg : C5Cfg} {H h f : Nat}
    (hcf : CfgFacts cfg H) (hv : colValid5 cfg h f = true) :
    h ≤ cfg.lowH ∧ (cfg.fixedH = false → h ≤ 13) := by
  unfold colValid5 at hv
  cases hfx : cfg.fixedH
  · simp only [hfx, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hv
    have hle : h ≤ cfg.cap + 1 := nat_ble_true hv.1
    have hcap12 : cfg.cap ≤ 12 := by have := hcf.cap_le; simpa [hfx] using this
    have hu := hcf.univ_ge hfx
    exact ⟨by omega, fun _ => by omega⟩
  · simp only [hfx, Bool.true_and, ↓reduceIte] at hv
    have hf_eq := hcf.fixed_eq hfx
    cases hf1 : Nat.beq f 1
    · simp only [hf1, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hv
      have hle : h ≤ cfg.cap := nat_ble_true hv.1
      exact ⟨by omega, fun h => by cases h⟩
    · simp only [hf1, ↓reduceIte, Nat.beq_eq] at hv
      exact ⟨by omega, fun h => by cases h⟩

private theorem testBit_or7 (a0 a1 a2 a3 a4 a5 a6 i : Nat) :
    (Nat.lor (Nat.lor (Nat.lor a0 a1) (Nat.lor a2 a3)) (Nat.lor (Nat.lor a4 a5) a6)).testBit i =
    (a0.testBit i || a1.testBit i || a2.testBit i || a3.testBit i ||
     a4.testBit i || a5.testBit i || a6.testBit i) := by
  simp only [testBit_lor, Bool.or_assoc]

private theorem testBit_shift19 {m d c r : Nat} (hr : r < 19)
    (hm : ∀ j, 19 ≤ j → m.testBit j = false) :
    (Nat.shiftLeft m (19 * d)).testBit (idx19 c r) =
      if d = c then m.testBit r else false := by
  rw [testBit_shiftLeft]
  unfold idx19
  by_cases heq : d = c
  · subst heq
    have hle : 19 * d ≤ 19 * d + r := by omega
    have hsub : 19 * d + r - 19 * d = r := by omega
    simp [hle, hsub]
  · rw [ite_eq_right heq]
    by_cases hle : 19 * d ≤ 19 * c + r
    · have hge : 19 ≤ 19 * c + r - 19 * d := by omega
      simp [hle, hm _ hge]
    · simp [hle]

private theorem testBit_shift19_mul {m d c r : Nat} (hr : r < 19)
    (hm : ∀ j, 19 ≤ j → m.testBit j = false) :
    (Nat.shiftLeft m (Nat.mul 19 d)).testBit (idx19 c r) =
      if d = c then m.testBit r else false :=
  testBit_shift19 hr hm

private theorem testBit_or7_shift19 (g : Nat → Nat)
    (hg : ∀ d < 7, ∀ j, 19 ≤ j → (g d).testBit j = false)
    (c : Fin 7) (r : Nat) (hr : r < 19) :
    (Nat.lor (Nat.lor (Nat.lor (g 0) (Nat.shiftLeft (g 1) 19))
                      (Nat.lor (Nat.shiftLeft (g 2) 38) (Nat.shiftLeft (g 3) 57)))
             (Nat.lor (Nat.lor (Nat.shiftLeft (g 4) 76) (Nat.shiftLeft (g 5) 95))
                      (Nat.shiftLeft (g 6) 114))).testBit (idx19 c.val r) =
    (g c.val).testBit r := by
  rw [testBit_or7]
  have h0 : (g 0).testBit (idx19 c.val r) = (Nat.shiftLeft (g 0) (19 * 0)).testBit (idx19 c.val r) := by
    simp
  rw [h0, testBit_shift19 hr (hg 0 (by decide)),
      show (19 : Nat) = 19 * 1 from rfl, testBit_shift19 hr (hg 1 (by decide)),
      show (38 : Nat) = 19 * 2 from rfl, testBit_shift19 hr (hg 2 (by decide)),
      show (57 : Nat) = 19 * 3 from rfl, testBit_shift19 hr (hg 3 (by decide)),
      show (76 : Nat) = 19 * 4 from rfl, testBit_shift19 hr (hg 4 (by decide)),
      show (95 : Nat) = 19 * 5 from rfl, testBit_shift19 hr (hg 5 (by decide)),
      show (114 : Nat) = 19 * 6 from rfl, testBit_shift19 hr (hg 6 (by decide))]
  rcases c with ⟨v, hv⟩
  match v, hv with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => simp

private theorem or7_shift19_high_zero (g : Nat → Nat)
    (hg : ∀ d < 7, ∀ j, 19 ≤ j → (g d).testBit j = false)
    (q : Nat) (hq : 133 ≤ q) :
    (Nat.lor (Nat.lor (Nat.lor (g 0) (Nat.shiftLeft (g 1) 19))
                      (Nat.lor (Nat.shiftLeft (g 2) 38) (Nat.shiftLeft (g 3) 57)))
             (Nat.lor (Nat.lor (Nat.shiftLeft (g 4) 76) (Nat.shiftLeft (g 5) 95))
                      (Nat.shiftLeft (g 6) 114))).testBit q = false := by
  rw [testBit_or7]
  simp only [testBit_shiftLeft]
  rw [hg 0 (by decide) q (by omega),
      hg 1 (by decide) (q - 19) (by omega),
      hg 2 (by decide) (q - 38) (by omega),
      hg 3 (by decide) (q - 57) (by omega),
      hg 4 (by decide) (q - 76) (by omega),
      hg 5 (by decide) (q - 95) (by omega),
      hg 6 (by decide) (q - 114) (by omega)]
  simp

private theorem testBit_or7_cols (g : Nat → Nat)
    (hg : ∀ d < 7, ∀ c < 7, ∀ r < 19, d ≠ c → (g d).testBit (idx19 c r) = false)
    (c : Fin 7) (r : Nat) (hr : r < 19) :
    (Nat.lor (Nat.lor (Nat.lor (g 0) (g 1)) (Nat.lor (g 2) (g 3)))
             (Nat.lor (Nat.lor (g 4) (g 5)) (g 6))).testBit (idx19 c.val r) =
    (g c.val).testBit (idx19 c.val r) := by
  rw [testBit_or7]
  rcases c with ⟨v, hv⟩
  match v, hv with
  | 0, _ =>
      simp [hg 1 (by decide) 0 (by decide) r hr (by decide), hg 2 (by decide) 0 (by decide) r hr (by decide),
            hg 3 (by decide) 0 (by decide) r hr (by decide), hg 4 (by decide) 0 (by decide) r hr (by decide),
            hg 5 (by decide) 0 (by decide) r hr (by decide), hg 6 (by decide) 0 (by decide) r hr (by decide)]
  | 1, _ =>
      simp [hg 0 (by decide) 1 (by decide) r hr (by decide), hg 2 (by decide) 1 (by decide) r hr (by decide),
            hg 3 (by decide) 1 (by decide) r hr (by decide), hg 4 (by decide) 1 (by decide) r hr (by decide),
            hg 5 (by decide) 1 (by decide) r hr (by decide), hg 6 (by decide) 1 (by decide) r hr (by decide)]
  | 2, _ =>
      simp [hg 0 (by decide) 2 (by decide) r hr (by decide), hg 1 (by decide) 2 (by decide) r hr (by decide),
            hg 3 (by decide) 2 (by decide) r hr (by decide), hg 4 (by decide) 2 (by decide) r hr (by decide),
            hg 5 (by decide) 2 (by decide) r hr (by decide), hg 6 (by decide) 2 (by decide) r hr (by decide)]
  | 3, _ =>
      simp [hg 0 (by decide) 3 (by decide) r hr (by decide), hg 1 (by decide) 3 (by decide) r hr (by decide),
            hg 2 (by decide) 3 (by decide) r hr (by decide), hg 4 (by decide) 3 (by decide) r hr (by decide),
            hg 5 (by decide) 3 (by decide) r hr (by decide), hg 6 (by decide) 3 (by decide) r hr (by decide)]
  | 4, _ =>
      simp [hg 0 (by decide) 4 (by decide) r hr (by decide), hg 1 (by decide) 4 (by decide) r hr (by decide),
            hg 2 (by decide) 4 (by decide) r hr (by decide), hg 3 (by decide) 4 (by decide) r hr (by decide),
            hg 5 (by decide) 4 (by decide) r hr (by decide), hg 6 (by decide) 4 (by decide) r hr (by decide)]
  | 5, _ =>
      simp [hg 0 (by decide) 5 (by decide) r hr (by decide), hg 1 (by decide) 5 (by decide) r hr (by decide),
            hg 2 (by decide) 5 (by decide) r hr (by decide), hg 3 (by decide) 5 (by decide) r hr (by decide),
            hg 4 (by decide) 5 (by decide) r hr (by decide), hg 6 (by decide) 5 (by decide) r hr (by decide)]
  | 6, _ =>
      simp [hg 0 (by decide) 6 (by decide) r hr (by decide), hg 1 (by decide) 6 (by decide) r hr (by decide),
            hg 2 (by decide) 6 (by decide) r hr (by decide), hg 3 (by decide) 6 (by decide) r hr (by decide),
            hg 4 (by decide) 6 (by decide) r hr (by decide), hg 5 (by decide) 6 (by decide) r hr (by decide)]

/-! ### Column Invariant Preservation Lemmas -/

private theorem claimeven_of_eq {h : Nat} {col : List Player} (hlen : col.length = h) :
    ClaimevenCol h col := by
  intro r hr hge; omega

private theorem claimeven_play_white {h : Nat} {col : List Player}
    (hcl : ClaimevenCol h col) (_hge : h ≤ col.length) (hev : (col.length - h) % 2 = 0) :
    ClaimevenCol h (col ++ [.white]) := by
  intro r hr hge_r
  rw [List.length_append, List.length_singleton] at hr
  rw [stone_append]
  by_cases hlt : r < col.length
  · rw [ite_eq_left hlt]; exact hcl r hlt hge_r
  · have heq : r = col.length := by omega
    rw [ite_eq_right hlt, ite_eq_left heq, heq]
    simp [hev]

private theorem claimeven_play_black {h : Nat} {col : List Player}
    (hcl : ClaimevenCol h col) (_hge : h ≤ col.length) (hod : (col.length - h) % 2 = 1) :
    ClaimevenCol h (col ++ [.black]) := by
  intro r hr hge_r
  rw [List.length_append, List.length_singleton] at hr
  rw [stone_append]
  by_cases hlt : r < col.length
  · rw [ite_eq_left hlt]; exact hcl r hlt hge_r
  · have heq : r = col.length := by omega
    rw [ite_eq_right hlt, ite_eq_left heq, heq]
    simp [show (col.length - h) % 2 ≠ 0 by omega]

private theorem claimeven_no_adj_white {h : Nat} {col : List Player}
    (hcl : ClaimevenCol h col) {r : Nat} (hge : h ≤ r)
    (h1 : stone col r = some .white) (h2 : stone col (r + 1) = some .white) : False := by
  have hc1 := hcl r (stone_bound _ _ _ h1) hge
  have hc2 := hcl (r + 1) (stone_bound _ _ _ h2) (by omega)
  rw [h1] at hc1; rw [h2] at hc2
  by_cases he : (r - h) % 2 = 0
  · have ho : (r + 1 - h) % 2 ≠ 0 := by omega
    simp [ho] at hc2
  · simp [he] at hc1

private theorem claimeven_flip_black {h : Nat} {col : List Player}
    (hcl : ClaimevenCol h col) (hge : h ≤ col.length) (hev : (col.length - h) % 2 = 0) :
    FlippedCol h ((col.length - h) / 2) (col ++ [.black]) := by
  intro r hr hge_r
  rw [List.length_append, List.length_singleton] at hr
  rw [stone_append]
  have hfk : h + 2 * ((col.length - h) / 2) = col.length := by omega
  by_cases hlt : r < col.length
  · rw [ite_eq_left hlt, ite_eq_left (by omega)]
    exact hcl r hlt hge_r
  · have heq : r = col.length := by omega
    rw [ite_eq_right hlt, ite_eq_left heq, ite_eq_right (by omega), heq]
    simp [hev]

private theorem flipped_play_white {h k : Nat} {col : List Player}
    (hfl : FlippedCol h k col) (hk : h + 2 * k < col.length) (hod : (col.length - h) % 2 = 1) :
    FlippedCol h k (col ++ [.white]) := by
  intro r hr hge_r
  rw [List.length_append, List.length_singleton] at hr
  rw [stone_append]
  by_cases hlt : r < col.length
  · rw [ite_eq_left hlt]; exact hfl r hlt hge_r
  · have heq : r = col.length := by omega
    rw [ite_eq_right hlt, ite_eq_left heq, ite_eq_right (by omega), heq]
    simp [show (col.length - h) % 2 ≠ 0 by omega]

private theorem flipped_play_black {h k : Nat} {col : List Player}
    (hfl : FlippedCol h k col) (hk : h + 2 * k < col.length) (hev : (col.length - h) % 2 = 0) :
    FlippedCol h k (col ++ [.black]) := by
  intro r hr hge_r
  rw [List.length_append, List.length_singleton] at hr
  rw [stone_append]
  by_cases hlt : r < col.length
  · rw [ite_eq_left hlt]; exact hfl r hlt hge_r
  · have heq : r = col.length := by omega
    rw [ite_eq_right hlt, ite_eq_left heq, ite_eq_right (by omega), heq]
    simp [hev]

private theorem flipped_no_adj_white {h k : Nat} {col : List Player}
    (hfl : FlippedCol h k col) {r : Nat} (hge : h ≤ r)
    (h1 : stone col r = some .white) (h2 : stone col (r + 1) = some .white) : False := by
  have hc1 := hfl r (stone_bound _ _ _ h1) hge
  have hc2 := hfl (r + 1) (stone_bound _ _ _ h2) (by omega)
  rw [h1] at hc1; rw [h2] at hc2
  by_cases hlt1 : r < h + 2 * k
  · simp only [hlt1, ↓reduceIte] at hc1
    have he1 : (r - h) % 2 = 0 :=
      Classical.byContradiction fun ho => by simp [ho] at hc1
    have hlt2 : r + 1 < h + 2 * k := by omega
    simp only [hlt2, ↓reduceIte, show (r + 1 - h) % 2 ≠ 0 by omega] at hc2
    cases hc2
  · simp only [hlt1, ↓reduceIte] at hc1
    have ho1 : (r - h) % 2 ≠ 0 :=
      Classical.byContradiction fun he => by simp [he] at hc1
    have hge2 : ¬ (r + 1 < h + 2 * k) := by omega
    simp only [hge2, ↓reduceIte, show (r + 1 - h) % 2 = 0 by omega] at hc2
    cases hc2

private theorem flipped_top_not_white_fixedH {h k cap : Nat} {col : List Player}
    (hfl : FlippedCol h k col) (hodd : h % 2 = 1) (heven : cap % 2 = 0)
    (hk : h + 2 * k < col.length) (hle : col.length ≤ cap) :
    stone col (cap - 1) ≠ some .white := by
  intro hw
  have hlt : cap - 1 < col.length := stone_bound _ _ _ hw
  have hge_h : h ≤ cap - 1 := by omega
  have hge_fk : ¬ (cap - 1 < h + 2 * k) := by omega
  have hc := hfl (cap - 1) hlt hge_h
  simp only [hge_fk, ↓reduceIte, show (cap - 1 - h) % 2 = 0 by omega] at hc
  rw [hw] at hc; cases hc

/-! ### Master Shift-Rule & Bit-Parallel White-Win Rejection -/

private theorem no_white_four_of_bitpar {H : Nat} {cfg : C5Cfg} {b : Board} {P V Ceff : Nat}
    (hcf : CfgFacts cfg H)
    (hnoblk : ¬ HasFour H b .black)
    (hcan : canBitPar19 P V Ceff = false)
    (hinv : CoverInv b (fun c r => r < cfg.boardH ∧ Ceff.testBit (idx19 c.val r) = true))
    (hhigh : cfg.fixedH = false → ∀ (c : Fin 7) (r : Nat), 14 ≤ r →
      stone (b c) r = some .white → 1 ≤ r ∧ stone (b c) (r - 1) = some .black)
    (hP : ∀ (c : Fin 7) (r : Nat), r < cfg.boardH → stone (b c) r = some .white →
      P.testBit (idx19 c.val r) = true)
    (hV : ∀ (c : Fin 7) (r : Nat),
      stone (b c) r = some .white → stone (b c) (r + 1) = some .white →
      stone (b c) (r + 2) = some .white → stone (b c) (r + 3) = some .white →
      V.testBit (idx19 c.val r) = true ∧ V.testBit (idx19 c.val (r + 1)) = true ∧
      V.testBit (idx19 c.val (r + 2)) = true ∧ V.testBit (idx19 c.val (r + 3)) = true) :
    ¬ HasFour H b .white := by
  intro hw
  have flat_contra : ∀ (x y dx dy : Int),
      (dx = 1 ∧ dy = 0) ∨ (dx = 1 ∧ dy = 1) ∨ (dx = 1 ∧ dy = -1) →
      HasFourDir H b .white x y dx dy → False := by
    intro x y dx dy hdir hd
    obtain ⟨c0, hx0, hy0, hylt0, hs0⟩ := cellAtInt_some (hd 0)
    obtain ⟨c1, hx1, hy1, hylt1, hs1⟩ := cellAtInt_some (hd 1)
    obtain ⟨c2, hx2, hy2, hylt2, hs2⟩ := cellAtInt_some (hd 2)
    obtain ⟨c3, hx3, hy3, hylt3, hs3⟩ := cellAtInt_some (hd 3)
    let r0 := (y + (0 : Fin 4) * dy).toNat
    let r1 := (y + (1 : Fin 4) * dy).toNat
    let r2 := (y + (2 : Fin 4) * dy).toNat
    let r3 := (y + (3 : Fin 4) * dy).toNat
    by_cases hall : r0 < cfg.boardH ∧ r1 < cfg.boardH ∧ r2 < cfg.boardH ∧ r3 < cfg.boardH
    · have hp0 := hP c0 r0 hall.1 hs0
      have hp1 := hP c1 r1 hall.2.1 hs1
      have hp2 := hP c2 r2 hall.2.2.1 hs2
      have hp3 := hP c3 r3 hall.2.2.2 hs3
      have hcov : Ceff.testBit (idx19 c0.val r0) = true ∧ Ceff.testBit (idx19 c1.val r1) = true ∧
                  Ceff.testBit (idx19 c2.val r2) = true ∧ Ceff.testBit (idx19 c3.val r3) = true := by
        rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have ec1 : c1.val = c0.val + 1 := by omega
          have ec2 : c2.val = c0.val + 2 := by omega
          have ec3 : c3.val = c0.val + 3 := by omega
          have er1 : r1 = r0 := by simp [r0, r1]
          have er2 : r2 = r0 := by simp [r0, r2]
          have er3 : r3 = r0 := by simp [r0, r3]
          rw [ec1, er1] at hp1 ⊢; rw [ec2, er2] at hp2 ⊢; rw [ec3, er3] at hp3 ⊢
          exact canBitPar19_false_horiz_covered hcan hp0 hp1 hp2 hp3
        · have ec1 : c1.val = c0.val + 1 := by omega
          have ec2 : c2.val = c0.val + 2 := by omega
          have ec3 : c3.val = c0.val + 3 := by omega
          have er1 : r1 = r0 + 1 := by dsimp [r0, r1]; omega
          have er2 : r2 = r0 + 2 := by dsimp [r0, r2]; omega
          have er3 : r3 = r0 + 3 := by dsimp [r0, r3]; omega
          rw [ec1, er1] at hp1 ⊢; rw [ec2, er2] at hp2 ⊢; rw [ec3, er3] at hp3 ⊢
          exact canBitPar19_false_diagUp_covered hcan hp0 hp1 hp2 hp3
        · have ec1 : c1.val = c0.val + 1 := by omega
          have ec2 : c2.val = c0.val + 2 := by omega
          have ec3 : c3.val = c0.val + 3 := by omega
          have hr3 : 3 ≤ r0 := by dsimp [r0]; omega
          have er1 : r1 = r0 - 1 := by dsimp [r0, r1]; omega
          have er2 : r2 = r0 - 2 := by dsimp [r0, r2]; omega
          have er3 : r3 = r0 - 3 := by dsimp [r0, r3]; omega
          rw [ec1, er1] at hp1 ⊢; rw [ec2, er2] at hp2 ⊢; rw [ec3, er3] at hp3 ⊢
          exact canBitPar19_false_diagDown_covered hcan hr3 hp0 hp1 hp2 hp3
      have hdx : dx = 1 := by rcases hdir with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
      have hmask : LineInMask (fun c r => r < cfg.boardH ∧ Ceff.testBit (idx19 c.val r) = true)
          x y dx dy := by
        intro i ci hci _
        cases i with | mk iv hiv =>
        match iv, hiv with
        | 0, _ =>
            have hce : ci = c0 := Fin.ext (by
              have hci' : x + (0 : Int) * dx = (ci.val : Int) := hci
              rw [hdx] at hci' hx0; omega)
            subst hce; exact ⟨hall.1, hcov.1⟩
        | 1, _ =>
            have hce : ci = c1 := Fin.ext (by
              have hci' : x + (1 : Int) * dx = (ci.val : Int) := hci
              rw [hdx] at hci' hx1; omega)
            subst hce; exact ⟨hall.2.1, hcov.2.1⟩
        | 2, _ =>
            have hce : ci = c2 := Fin.ext (by
              have hci' : x + (2 : Int) * dx = (ci.val : Int) := hci
              rw [hdx] at hci' hx2; omega)
            subst hce; exact ⟨hall.2.2.1, hcov.2.2.1⟩
        | 3, _ =>
            have hce : ci = c3 := Fin.ext (by
              have hci' : x + (3 : Int) * dx = (ci.val : Int) := hci
              rw [hdx] at hci' hx3; omega)
            subst hce; exact ⟨hall.2.2.2, hcov.2.2.2⟩
      exact hnoblk (shiftRule_of_coverInv hinv hdir hd hmask)
    · have hfx : cfg.fixedH = false := by
        cases hfx' : cfg.fixedH
        · rfl
        · have hfe := hcf.fixed_eq hfx'
          exfalso; apply hall; dsimp [r0, r1, r2, r3]; omega
      have hbh17 : cfg.boardH = 17 := (hcf.univ_ge hfx).2.1
      have hge14 : ∀ i : Fin 4, 14 ≤ (y + (i : Int) * dy).toNat := by
        intro i
        have hsome : 17 ≤ r0 ∨ 17 ≤ r1 ∨ 17 ≤ r2 ∨ 17 ≤ r3 := by
          rw [hbh17] at hall; omega
        rcases hdir with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        (cases i with | mk iv hiv =>
         match iv, hiv with
         | 0, _ | 1, _ | 2, _ | 3, _ => dsimp [r0, r1, r2, r3] at hsome; omega)
      have hcov_all : ∀ i : Fin 4, CellCovered b (x + (i : Int) * dx) (y + (i : Int) * dy) := by
        intro i
        obtain ⟨ci, hxi, hyi0, _, hsi⟩ := cellAtInt_some (hd i)
        obtain ⟨hr1, hblk⟩ := hhigh hfx ci _ (hge14 i) hsi
        exact ⟨ci, hxi, by omega, hblk⟩
      exact hnoblk (shiftRule_flat hdir hd hcov_all).2
  rcases hw with ⟨x, y, hd⟩ | ⟨x, y, hd⟩ | ⟨x, y, hd⟩ | ⟨x, y, hd⟩
  · obtain ⟨c0, hx0, hy0, _, hs0⟩ := cellAtInt_some (hd 0)
    obtain ⟨c1, hx1, hy1, _, hs1⟩ := cellAtInt_some (hd 1)
    obtain ⟨c2, hx2, hy2, _, hs2⟩ := cellAtInt_some (hd 2)
    obtain ⟨c3, hx3, hy3, _, hs3⟩ := cellAtInt_some (hd 3)
    have ec1 : c1 = c0 := Fin.ext (by omega)
    have ec2 : c2 = c0 := Fin.ext (by omega)
    have ec3 : c3 = c0 := Fin.ext (by omega)
    subst c1; subst c2; subst c3
    let r0 := (y + (0 : Fin 4) * 1).toNat
    have er1 : (y + (1 : Fin 4) * 1).toNat = r0 + 1 := by dsimp [r0]; omega
    have er2 : (y + (2 : Fin 4) * 1).toNat = r0 + 2 := by dsimp [r0]; omega
    have er3 : (y + (3 : Fin 4) * 1).toNat = r0 + 3 := by dsimp [r0]; omega
    rw [er1] at hs1; rw [er2] at hs2; rw [er3] at hs3
    exact canBitPar19_false_no_vert hcan c0.val r0 (hV c0 r0 hs0 hs1 hs2 hs3)
  · exact flat_contra x y 1 0 (Or.inl ⟨rfl, rfl⟩) hd
  · exact flat_contra x y 1 1 (Or.inr (Or.inl ⟨rfl, rfl⟩)) hd
  · exact flat_contra x y 1 (-1) (Or.inr (Or.inr ⟨rfl, rfl⟩)) hd

/-! ### Characterizations of `occ`, `B`, `W`, `C`, `ownCol19Y`, and `poisonValid` -/

private def occMask (hf : Nat) : Nat :=
  let h0 := colH hf 0; let h1 := colH hf 1; let h2 := colH hf 2; let h3 := colH hf 3
  let h4 := colH hf 4; let h5 := colH hf 5; let h6 := colH hf 6
  Nat.lor (Nat.lor (Nat.lor (Nat.sub (Nat.shiftLeft 1 h0) 1)
                            (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 h1) 1) 19))
                   (Nat.lor (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 h2) 1) 38)
                            (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 h3) 1) 57)))
          (Nat.lor (Nat.lor (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 h4) 1) 76)
                            (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 h5) 1) 95))
                   (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 h6) 1) 114))

private def covAboveMask (hf boardH : Nat) : Nat :=
  let h0 := colH hf 0; let h1 := colH hf 1; let h2 := colH hf 2; let h3 := colH hf 3
  let h4 := colH hf 4; let h5 := colH hf 5; let h6 := colH hf 6
  Nat.lor (Nat.lor (Nat.lor (rangeMask (Nat.add h0 1) boardH)
                            (Nat.shiftLeft (rangeMask (Nat.add h1 1) boardH) 19))
                   (Nat.lor (Nat.shiftLeft (rangeMask (Nat.add h2 1) boardH) 38)
                            (Nat.shiftLeft (rangeMask (Nat.add h3 1) boardH) 57)))
          (Nat.lor (Nat.lor (Nat.shiftLeft (rangeMask (Nat.add h4 1) boardH) 76)
                            (Nat.shiftLeft (rangeMask (Nat.add h5 1) boardH) 95))
                   (Nat.shiftLeft (rangeMask (Nat.add h6 1) boardH) 114))

private theorem testBit_occMask (hf : Nat) (q : Nat) :
    (occMask hf).testBit q = decide (q / 19 < 7 ∧ q % 19 < colH hf (q / 19)) := by
  have hg : ∀ d < 7, ∀ j, 19 ≤ j → (Nat.sub (Nat.shiftLeft 1 (colH hf d)) 1).testBit j = false := by
    intro d _ j hj
    rw [testBit_pow2_sub_one']
    have := colH_lt hf d
    simp [show ¬ (j < colH hf d) by omega]
  by_cases hlt : q < 133
  · let c : Fin 7 := ⟨q / 19, by omega⟩
    let r : Nat := q % 19
    have hq : q = idx19 c.val r := by unfold idx19; dsimp [c, r]; omega
    have hr : r < 19 := Nat.mod_lt q (by decide)
    rw [hq]
    unfold occMask
    rw [testBit_or7_shift19 (fun d => Nat.sub (Nat.shiftLeft 1 (colH hf d)) 1) hg c r hr,
        testBit_pow2_sub_one']
    have hdiv : idx19 c.val r / 19 = c.val := by unfold idx19; omega
    have hmod : idx19 c.val r % 19 = r := by unfold idx19; omega
    rw [hdiv, hmod]
    simp [c.isLt]
  · unfold occMask
    rw [or7_shift19_high_zero (fun d => Nat.sub (Nat.shiftLeft 1 (colH hf d)) 1) hg q (by omega)]
    have : ¬ (q / 19 < 7) := by omega
    simp [this]

private theorem testBit_occMask_idx19 (hf : Nat) (c : Fin 7) (r : Nat) (hr : r < 19) :
    (occMask hf).testBit (idx19 c.val r) = decide (r < colH hf c.val) := by
  rw [testBit_occMask]
  have hdiv : idx19 c.val r / 19 = c.val := by unfold idx19; omega
  have hmod : idx19 c.val r % 19 = r := by unfold idx19; omega
  rw [hdiv, hmod]
  by_cases h : r < colH hf c.val
  · rw [decide_eq_true ⟨c.isLt, h⟩, decide_eq_true h]
  · rw [decide_eq_false (fun hc => h hc.2), decide_eq_false h]

private theorem testBit_covAboveMask {hf boardH : Nat} (hbh : boardH ≤ 18) (c : Fin 7) (r : Nat)
    (hr : r < 19) :
    (covAboveMask hf boardH).testBit (idx19 c.val r) =
      decide (colH hf c.val < r ∧ r < boardH) := by
  have hg : ∀ d < 7, ∀ j, 19 ≤ j → (rangeMask (Nat.add (colH hf d) 1) boardH).testBit j = false := by
    intro d _ j hj
    rw [testBit_rangeMask]
    simp [show ¬ (j < boardH) by omega]
  unfold covAboveMask
  rw [testBit_or7_shift19 (fun d => rangeMask (Nat.add (colH hf d) 1) boardH) hg c r hr,
      testBit_rangeMask]
  have heq : (Nat.add (colH hf c.val) 1 ≤ r ∧ r < boardH) ↔ (colH hf c.val < r ∧ r < boardH) := by
    change (colH hf c.val + 1 ≤ r ∧ r < boardH) ↔ _; omega
  by_cases h : colH hf c.val < r ∧ r < boardH
  · simp [h, heq.mpr h]
  · simp [h, mt heq.mp h]

private theorem testBit_C_mask {cfg : C5Cfg} {H B hf : Nat}
    (hcf : CfgFacts cfg H)
    (hBocc : ∀ q, B.testBit q = true → (occMask hf).testBit q = true)
    (c : Fin 7) (r : Nat) (hr : r < cfg.boardH) :
    let C := Nat.lor (Nat.land (Nat.shiftLeft B 1) (boardMask19Fast cfg.boardH))
                     (covAboveMask hf cfg.boardH)
    C.testBit (idx19 c.val r) = true →
      (1 ≤ r ∧ r - 1 < colH hf c.val ∧ B.testBit (idx19 c.val (r - 1)) = true) ∨
      colH hf c.val < r := by
  intro C hC
  have hbh18 : cfg.boardH ≤ 18 := Nat.le_trans hcf.boardH_le17 (by decide)
  have hr19 : r < 19 := Nat.lt_of_lt_of_le hr (Nat.le_trans hcf.boardH_le17 (by decide))
  dsimp only [C] at hC
  rw [boardMask19Fast_eq, testBit_lor, testBit_land, testBit_shiftLeft,
      testBit_covAboveMask hbh18 c r hr19, Bool.or_eq_true] at hC
  rcases hC with h1 | h2
  · rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1
    have hBbit := h1.1.2
    have hocc := hBocc _ hBbit
    rw [testBit_occMask, decide_eq_true_eq] at hocc
    have hr1 : 1 ≤ r := by
      by_cases hr0 : r = 0
      · exfalso
        have hpos : 1 ≤ 19 * c.val := by unfold idx19 at h1; omega
        have hmod : (idx19 c.val r - 1) % 19 = 18 := by unfold idx19; omega
        have hlt := colH_lt hf ((idx19 c.val r - 1) / 19)
        omega
      · omega
    have heq : idx19 c.val r - 1 = idx19 c.val (r - 1) := by unfold idx19; omega
    have hdiv : (idx19 c.val r - 1) / 19 = c.val := by unfold idx19; omega
    have hmod : (idx19 c.val r - 1) % 19 = r - 1 := by unfold idx19; omega
    rw [hdiv, hmod] at hocc
    rw [heq] at hBbit
    exact Or.inl ⟨hr1, hocc.2, hBbit⟩
  · rw [decide_eq_true_eq] at h2
    exact Or.inr h2.1

private theorem coverInv_of_matches5 {H : Nat} {cfg : C5Cfg} {s175 : Nat} {b : Board}
    (hcf : CfgFacts cfg H)
    (hm : Matches5 H cfg s175 b)
    (hBocc : ∀ q, (stateB s175).testBit q = true → (occMask (stateHF s175)).testBit q = true) :
    let C := Nat.lor (Nat.land (Nat.shiftLeft (stateB s175) 1) (boardMask19Fast cfg.boardH))
                     (covAboveMask (stateHF s175) cfg.boardH)
    CoverInv b (fun c r => r < cfg.boardH ∧ C.testBit (idx19 c.val r) = true) := by
  intro C c r ⟨hr, hC⟩ hw
  rcases testBit_C_mask hcf hBocc c r hr hC with ⟨hr1, hlt, hBbit⟩ | hgt
  · exact ⟨hr1, (hm.exact_below c (r - 1) hlt).1.mpr hBbit⟩
  · have hcs := hm.col_sem c
    dsimp only at hcs
    have hf4 := colF_lt (stateHF s175) c.val
    match hf_eq : colF (stateHF s175) c.val, hf4 with
    | 0, _ =>
        simp only [hf_eq] at hcs
        by_cases hlt : colH (stateHF s175) c.val < cfg.cap
        · rw [ite_eq_left hlt] at hcs
          have hb := stone_bound _ _ _ hw
          rw [hcs] at hb; omega
        · rw [ite_eq_right hlt] at hcs
          exact claimeven_cell_covered hcs.2 hgt hw
    | 1, _ =>
        rw [hf_eq] at hcs
        exact claimeven_cell_covered hcs.2.1 hgt hw
    | 2, _ =>
        rw [hf_eq] at hcs
        obtain ⟨k, _, hfl⟩ := hcs.2.2
        exact flipped_cell_covered hfl hgt hw
    | 3, _ =>
        rw [hf_eq] at hcs
        exact claimeven_cell_covered hcs.2 hgt hw

private theorem matches5_high_covered {H : Nat} {cfg : C5Cfg} {s175 : Nat} {b : Board}
    (hcf : CfgFacts cfg H)
    (hm : Matches5 H cfg s175 b)
    (hcv : ∀ c : Fin 7, colValid5 cfg (colH (stateHF s175) c.val) (colF (stateHF s175) c.val) = true)
    (hfx : cfg.fixedH = false) (c : Fin 7) (r : Nat) (hr14 : 14 ≤ r)
    (hw : stone (b c) r = some .white) :
    1 ≤ r ∧ stone (b c) (r - 1) = some .black := by
  have h13 : colH (stateHF s175) c.val ≤ 13 := (colValid5_le_lowH hcf (hcv c)).2 hfx
  have hgt : colH (stateHF s175) c.val < r := by omega
  have hcs := hm.col_sem c
  dsimp only at hcs
  have hf4 := colF_lt (stateHF s175) c.val
  match hf_eq : colF (stateHF s175) c.val, hf4 with
  | 0, _ =>
      simp only [hf_eq] at hcs
      by_cases hlt : colH (stateHF s175) c.val < cfg.cap
      · rw [ite_eq_left hlt] at hcs; have hb := stone_bound _ _ _ hw; rw [hcs] at hb; omega
      · rw [ite_eq_right hlt] at hcs; exact claimeven_cell_covered hcs.2 hgt hw
  | 1, _ =>
      rw [hf_eq] at hcs; exact claimeven_cell_covered hcs.2.1 hgt hw
  | 2, _ =>
      rw [hf_eq] at hcs; obtain ⟨k, _, hfl⟩ := hcs.2.2; exact flipped_cell_covered hfl hgt hw
  | 3, _ =>
      rw [hf_eq] at hcs; exact claimeven_cell_covered hcs.2 hgt hw

private theorem realFour_B_plus_bit_hasFour {H : Nat} {cfg : C5Cfg} {B hf : Nat} {b : Board}
    (hcf : CfgFacts cfg H)
    (hBocc : ∀ q, B.testBit q = true → (occMask hf).testBit q = true)
    (hcv : ∀ c : Fin 7, colValid5 cfg (colH hf c.val) (colF hf c.val) = true)
    (hex : ∀ (c : Fin 7) (r : Nat), r < colH hf c.val →
      B.testBit (idx19 c.val r) = true → stone (b c) r = some .black)
    {c : Fin 7} {r : Nat} (hrL : r < cfg.lowH)
    (hcr : stone (b c) r = some .black)
    (hrf : realFourLit (Nat.lor B (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c.val) r))) = true) :
    HasFour H b .black := by
  rw [realFourLit_eq] at hrf
  have hL18 : cfg.lowH ≤ 18 := Nat.le_trans hcf.lowH_le_boardH (Nat.le_trans hcf.boardH_le17 (by decide))
  refine realFour19_true_hasFour hL18 hcf.lowH_le_H ?_ ?_ hrf
  · intro q hq
    rw [testBit_lor, testBit_pow2, Bool.or_eq_true, decide_eq_true_eq] at hq
    rcases hq with hB | hbit
    · have ho := hBocc q hB
      rw [testBit_occMask, decide_eq_true_eq] at ho
      have hcL := (colValid5_le_lowH hcf (hcv ⟨q / 19, ho.1⟩)).1
      exact ⟨ho.1, Nat.lt_of_lt_of_le ho.2 hcL⟩
    · subst hbit
      have h1 : Nat.add (Nat.mul 19 c.val) r = 19 * c.val + r := rfl
      rw [h1]
      exact ⟨by omega, by omega⟩
  · intro c' r' hr' hbit
    rw [testBit_lor, testBit_pow2, Bool.or_eq_true, decide_eq_true_eq] at hbit
    rcases hbit with hB | hEq
    · have ho := hBocc _ hB
      rw [testBit_occMask, decide_eq_true_eq] at ho
      have hdiv : idx19 c'.val r' / 19 = c'.val := by unfold idx19; omega
      have hmod : idx19 c'.val r' % 19 = r' := by unfold idx19; omega
      rw [hdiv, hmod] at ho
      exact hex c' r' ho.2 hB
    · have hc' : c' = c := Fin.ext (by unfold idx19 at hEq; change 19 * c'.val + r' = 19 * c.val + r at hEq; omega)
      have hr_eq : r' = r := by unfold idx19 at hEq; change 19 * c'.val + r' = 19 * c.val + r at hEq; omega
      subst hc'; subst hr_eq; exact hcr

private theorem poisonValid_spec {cfg : C5Cfg} {B c h f py : Nat}
    (hpv : poisonValid cfg B c h f py = true) (hpy : py ≠ 0) :
    isLive5 f = true ∧ h < py ∧ py < cfg.lowH ∧ py % 2 ≠ h % 2 ∧
    realFourLit (Nat.lor B (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) py))) = true := by
  unfold poisonValid at hpv
  have hne0 : Nat.beq py 0 = false := by
    cases hb : Nat.beq py 0
    · rfl
    · rw [Nat.beq_eq] at hb; exact absurd hb hpy
  rw [hne0] at hpv
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hpv
  have h1 : h + 1 ≤ py := nat_ble_true hpv.1.1.1.2
  have h2 : py + 1 ≤ cfg.lowH := nat_ble_true hpv.1.1.2
  have hpar : py % 2 ≠ h % 2 := by
    intro heq
    have hbeq : Nat.beq (Nat.land py 1) (Nat.land h 1) = true := by
      rw [land_one_eq_mod, land_one_eq_mod, heq]; exact Nat.beq_refl _
    rw [hbeq] at hpv; cases hpv.1.2
  exact ⟨hpv.1.1.1.1, by omega, by omega, hpar, hpv.2⟩

private theorem poisonValid_length_lt {H : Nat} {cfg : C5Cfg} {B hf : Nat} {b : Board}
    {c : Fin 7} {py : Nat}
    (hcf : CfgFacts cfg H)
    (hBocc : ∀ q, B.testBit q = true → (occMask hf).testBit q = true)
    (hcv : ∀ d : Fin 7, colValid5 cfg (colH hf d.val) (colF hf d.val) = true)
    (hex : ∀ (d : Fin 7) (r : Nat), r < colH hf d.val →
      B.testBit (idx19 d.val r) = true → stone (b d) r = some .black)
    (hnoblk : ¬ HasFour H b .black)
    (hcl : ClaimevenCol (colH hf c.val) (b c))
    (hev : ((b c).length - colH hf c.val) % 2 = 0)
    (hpv : poisonValid cfg B c.val (colH hf c.val) (colF hf c.val) py = true)
    (hpy : py ≠ 0) :
    (b c).length < py := by
  obtain ⟨_, hgt, hltL, hpar, hrf⟩ := poisonValid_spec hpv hpy
  by_cases hlt : (b c).length < py
  · exact hlt
  · exfalso
    have hlt_py : py < (b c).length := by omega
    have hst := hcl py hlt_py (by omega)
    have hodd : (py - colH hf c.val) % 2 ≠ 0 := by omega
    simp only [hodd, ↓reduceIte] at hst
    exact hnoblk (realFour_B_plus_bit_hasFour hcf hBocc hcv hex hltL hst hrf)

private theorem ownCol19Y_other_zero {cfg : C5Cfg} {H : Nat} (hcf : CfgFacts cfg H)
    (d h f py : Nat) (c : Fin 7) (r : Nat) (hr : r < 19) (hne : d ≠ c.val) :
    (ownCol19Y cfg d h f py).testBit (idx19 c.val r) = false := by
  unfold ownCol19Y
  have h19 : ∀ j, 19 ≤ j →
      (if Nat.beq f 2 then rangeMask h (if cfg.fixedH then Nat.sub cfg.cap 1 else 17)
       else if cfg.fixedH && Nat.beq f 1 then 0
       else
         let lim := if Nat.beq py 0 then cfg.boardH else if Nat.ble cfg.boardH py then cfg.boardH else py
         let par := if isOddN h then oddColMask else evenColMask
         let p0 := Nat.land par (rangeMask h lim)
         if cfg.fixedH && isLive5 f && isOddN h then
           Nat.land p0 (Nat.sub (Nat.shiftLeft 1 (Nat.sub cfg.cap 1)) 1)
         else p0).testBit j = false := by
    intro j hj
    split
    · rw [testBit_rangeMask]
      cases hfx : cfg.fixedH
      · simp [show ¬ (j < 17) by omega]
      · have hcap16 : cfg.cap ≤ 16 := by have := hcf.cap_le; simpa [hfx] using this
        simp only [↓reduceIte, decide_eq_false_iff_not]; change ¬ (h ≤ j ∧ j < cfg.cap - 1); omega
    · split
      · exact Nat.zero_testBit j
      · dsimp only
        have hpar : (if isOddN h then oddColMask else evenColMask).testBit j = false := by
          cases isOddN h
          · rw [ite_eq_right (by decide), testBit_evenColMask]; simp [show ¬ (j < 18) by omega]
          · rw [ite_eq_left rfl, testBit_oddColMask]; simp [show ¬ (j < 18) by omega]
        split
        · rw [testBit_land, testBit_land, hpar]; rfl
        · rw [testBit_land, hpar]; rfl
  rw [testBit_shift19_mul hr h19, ite_eq_right hne]

private theorem ownCol19Y_col_bit {cfg : C5Cfg} {H : Nat} (hcf : CfgFacts cfg H)
    (c : Fin 7) (h f py r : Nat) (hr : r < cfg.boardH) :
    (ownCol19Y cfg c.val h f py).testBit (idx19 c.val r) =
      if f = 2 then
        decide (h ≤ r ∧ r < if cfg.fixedH then cfg.cap - 1 else 17)
      else if cfg.fixedH = true ∧ f = 1 then
        false
      else
        let lim := if py = 0 then cfg.boardH else min cfg.boardH py
        decide (h ≤ r ∧ r < lim ∧ r % 2 = h % 2 ∧
          (cfg.fixedH = true → isLive5 f = true → h % 2 = 1 → r < cfg.cap - 1)) := by
  have hr19 : r < 19 := Nat.lt_of_lt_of_le hr (Nat.le_trans hcf.boardH_le17 (by decide))
  have hr18 : r < 18 := Nat.lt_of_lt_of_le hr (Nat.le_trans hcf.boardH_le17 (by decide))
  unfold ownCol19Y
  have h19 : ∀ j, 19 ≤ j →
      (if Nat.beq f 2 then rangeMask h (if cfg.fixedH then Nat.sub cfg.cap 1 else 17)
       else if cfg.fixedH && Nat.beq f 1 then 0
       else
         let lim := if Nat.beq py 0 then cfg.boardH else if Nat.ble cfg.boardH py then cfg.boardH else py
         let par := if isOddN h then oddColMask else evenColMask
         let p0 := Nat.land par (rangeMask h lim)
         if cfg.fixedH && isLive5 f && isOddN h then
           Nat.land p0 (Nat.sub (Nat.shiftLeft 1 (Nat.sub cfg.cap 1)) 1)
         else p0).testBit j = false := by
    intro j hj
    split
    · rw [testBit_rangeMask]
      cases hfx : cfg.fixedH
      · simp [show ¬ (j < 17) by omega]
      · have hcap16 : cfg.cap ≤ 16 := by have := hcf.cap_le; simpa [hfx] using this
        simp only [↓reduceIte, decide_eq_false_iff_not]; change ¬ (h ≤ j ∧ j < cfg.cap - 1); omega
    · split
      · exact Nat.zero_testBit j
      · dsimp only
        have hpar : (if isOddN h then oddColMask else evenColMask).testBit j = false := by
          cases isOddN h
          · rw [ite_eq_right (by decide), testBit_evenColMask]; simp [show ¬ (j < 18) by omega]
          · rw [ite_eq_left rfl, testBit_oddColMask]; simp [show ¬ (j < 18) by omega]
        split
        · rw [testBit_land, testBit_land, hpar]; rfl
        · rw [testBit_land, hpar]; rfl
  rw [testBit_shift19_mul hr19 h19, ite_eq_left rfl]
  by_cases hf2 : f = 2
  · subst hf2; simp [testBit_rangeMask]
  · have hbf2 : Nat.beq f 2 = false := by
      cases hb : Nat.beq f 2
      · rfl
      · rw [Nat.beq_eq] at hb; exact absurd hb hf2
    rw [ite_eq_right hf2]
    simp only [hbf2, Bool.false_eq_true, ↓reduceIte]
    by_cases hfx1 : cfg.fixedH = true ∧ f = 1
    · rw [ite_eq_left hfx1]
      simp [hfx1.1, hfx1.2]
    · rw [ite_eq_right hfx1]
      have hbfx1 : (cfg.fixedH && Nat.beq f 1) = false := by
        cases hfx : cfg.fixedH
        · rfl
        · cases hf1 : Nat.beq f 1
          · rfl
          · rw [Nat.beq_eq] at hf1; exact absurd ⟨hfx, hf1⟩ hfx1
      simp only [hbfx1, Bool.false_eq_true, ↓reduceIte]
      have hlim : (if Nat.beq py 0 then cfg.boardH else if Nat.ble cfg.boardH py then cfg.boardH else py) =
                  (if py = 0 then cfg.boardH else min cfg.boardH py) := by
        by_cases hp0 : py = 0
        · subst hp0; simp
        · have hb0 : Nat.beq py 0 = false := by
            cases hb : Nat.beq py 0
            · rfl
            · rw [Nat.beq_eq] at hb; exact absurd hb hp0
          simp only [hb0, hp0, Bool.false_eq_true, ↓reduceIte]
          cases hle : Nat.ble cfg.boardH py
          · have hlt_py := nat_ble_false hle
            exact (Nat.min_eq_right (Nat.le_of_lt hlt_py)).symm
          · have hle_py := nat_ble_true hle
            exact (Nat.min_eq_left hle_py).symm
      rw [hlim]
      have hpar : (if isOddN h then oddColMask else evenColMask).testBit r = decide (r % 2 = h % 2) := by
        rw [isOddN_eq_mod]
        by_cases ho : h % 2 = 1
        · simp only [ho, decide_true, ↓reduceIte, testBit_oddColMask, hr18, true_and]
        · have he : h % 2 = 0 := by omega
          rw [decide_eq_false ho]
          simp only [Bool.false_eq_true, ↓reduceIte, testBit_evenColMask, hr18, true_and, he]
      by_cases hcond : cfg.fixedH = true ∧ isLive5 f = true ∧ h % 2 = 1
      · have hbc : (cfg.fixedH && isLive5 f && isOddN h) = true := by
          rw [hcond.1, hcond.2.1, isOddN_eq_mod, decide_eq_true hcond.2.2]; rfl
        rw [ite_eq_left hbc, testBit_land, testBit_land, hpar, testBit_rangeMask, testBit_pow2_sub_one']
        by_cases h1 : h ≤ r <;> by_cases h2 : r < (if py = 0 then cfg.boardH else min cfg.boardH py) <;>
        by_cases h3 : r % 2 = h % 2 <;> by_cases h4 : r < cfg.cap - 1 <;>
        simp [h1, h2, h3, h4, hcond.1, hcond.2.1, hcond.2.2]
      · have hbc : (cfg.fixedH && isLive5 f && isOddN h) = false := by
          cases hfx : cfg.fixedH
          · rfl
          · cases hlv : isLive5 f
            · rfl
            · simp only [Bool.true_and]
              rw [isOddN_eq_mod]
              exact decide_eq_false (fun ho => hcond ⟨hfx, hlv, ho⟩)
        rw [ite_eq_right (by rw [hbc]; decide), testBit_land, hpar, testBit_rangeMask]
        have himp : (cfg.fixedH = true → isLive5 f = true → h % 2 = 1 → r < cfg.cap - 1) :=
          fun hfx hlv ho => absurd ⟨hfx, hlv, ho⟩ hcond
        by_cases h1 : h ≤ r <;> by_cases h2 : r < (if py = 0 then cfg.boardH else min cfg.boardH py) <;>
        by_cases h3 : r % 2 = h % 2
        · have hrhs : decide (h ≤ r ∧ r < (if py = 0 then cfg.boardH else min cfg.boardH py) ∧
            r % 2 = h % 2 ∧ (cfg.fixedH = true → isLive5 f = true → h % 2 = 1 → r < cfg.cap - 1)) = true :=
            decide_eq_true ⟨h1, h2, h3, himp⟩
          rw [hrhs]; simp [h1, h2, h3]
        all_goals simp [h1, h2, h3]

private theorem nextCellCol19_testBit {boardH : Nat} (hbh : boardH ≤ 19)
    (d h c r : Nat) (hr : r < 19) :
    (nextCellCol19 boardH d h).testBit (idx19 c r) =
      decide (h < boardH ∧ d = c ∧ r = h) := by
  unfold nextCellCol19
  cases hle : Nat.ble boardH h
  · have hlt : h < boardH := nat_ble_false hle
    simp only [Bool.false_eq_true, ↓reduceIte, testBit_pow2]
    unfold idx19
    by_cases hdc : d = c ∧ r = h
    · rcases hdc with ⟨rfl, rfl⟩
      simp [hlt]
    · have hne : 19 * c + r ≠ 19 * d + h := by omega
      simp only [hlt, true_and, decide_eq_false hdc]
      exact decide_eq_false hne
  · have hge : boardH ≤ h := nat_ble_true hle
    simp [show ¬ (h < boardH) by omega]

/-! ## Section 5: Shared Step Context, `safeAll`, and `tag = 0` (`doubleThreat`) Soundness -/

private theorem isSealed5_iff (cap h f : Nat) :
    isSealed5 cap h f = false ↔ f = 0 ∧ h < cap := by
  unfold isSealed5
  constructor
  · intro hs
    rw [Bool.or_eq_false_iff, Bool.not_eq_false', Nat.beq_eq] at hs
    exact ⟨hs.1, nat_ble_false hs.2⟩
  · rintro ⟨rfl, hlt⟩
    have hble : Nat.ble cap h = false := by
      cases hb : Nat.ble cap h
      · rfl
      · have := nat_ble_true hb; omega
    simp [hble]

private theorem isLive5_iff {f : Nat} (_hf4 : f < 4) :
    isLive5 f = true ↔ f = 0 ∨ f = 3 := by
  unfold isLive5
  rw [Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq]

private theorem testBit_W_eq {B hf : Nat}
    (hBocc : ∀ q, B.testBit q = true → (occMask hf).testBit q = true)
    (c : Fin 7) (r : Nat) (hr : r < 19) :
    (Nat.xor (occMask hf) B).testBit (idx19 c.val r) =
      decide (r < colH hf c.val ∧ B.testBit (idx19 c.val r) = false) := by
  rw [testBit_xor, testBit_occMask]
  have hdiv : idx19 c.val r / 19 = c.val := by unfold idx19; omega
  have hmod : idx19 c.val r % 19 = r := by unfold idx19; omega
  rw [hdiv, hmod]
  by_cases hlt : r < colH hf c.val
  · simp only [c.isLt, hlt, and_self, decide_true, Bool.true_xor, true_and]
    cases B.testBit (idx19 c.val r) <;> rfl
  · have hBf : B.testBit (idx19 c.val r) = false := by
      cases hb : B.testBit (idx19 c.val r)
      · rfl
      · have ho := hBocc _ hb
        rw [testBit_occMask, hdiv, hmod, decide_eq_true_eq] at ho
        exact absurd ho.2 hlt
    simp [hlt, hBf]

private structure StepCtx (H : Nat) (cfg : C5Cfg) (s175 : Nat) (py : Fin 7 → Nat) (b : Board) : Prop where
  cf : CfgFacts cfg H
  m : Matches5 H cfg s175 b
  Bocc : ∀ q, (stateB s175).testBit q = true → (occMask (stateHF s175)).testBit q = true
  cv : ∀ c : Fin 7, colValid5 cfg (colH (stateHF s175) c.val) (colF (stateHF s175) c.val) = true
  pv : ∀ c : Fin 7, poisonValid cfg (stateB s175) c.val
         (colH (stateHF s175) c.val) (colF (stateHF s175) c.val) (py c) = true

private def mkC (cfg : C5Cfg) (B hf : Nat) : Nat :=
  Nat.lor (Nat.land (Nat.shiftLeft B 1) (boardMask19Fast cfg.boardH))
          (covAboveMask hf cfg.boardH)

private def colExtraPDef (cfg : C5Cfg) (c h f py : Nat) : Nat :=
  let se := isSealed5 cfg.cap h f
  let top := Nat.sub cfg.cap 1
  if !se then Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) h)
  else if cfg.fixedH && isLive5 f && isOddN h && Nat.ble (Nat.add h 1) cfg.cap && Nat.beq py 0 then
    Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) top)
  else 0

private def colExtraVDef (cfg : C5Cfg) (c h f py : Nat) : Nat :=
  let se := isSealed5 cfg.cap h f
  let top := Nat.sub cfg.cap 1
  if !se then Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) h)
  else if cfg.fixedH && isLive5 f && isOddN h && Nat.beq h top && Nat.beq py 0 then
    Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) top)
  else 0

private def mkWP (cfg : C5Cfg) (W hf : Nat) (py : Fin 7 → Nat) : Nat :=
  let swp (c : Fin 7) : Nat :=
    if isSealed5 cfg.cap (colH hf c.val) (colF hf c.val) then
      ownCol19Y cfg c.val (colH hf c.val) (colF hf c.val) (py c)
    else 0
  Nat.lor W (Nat.lor (Nat.lor (Nat.lor (swp 0) (swp 1)) (Nat.lor (swp 2) (swp 3)))
                     (Nat.lor (Nat.lor (swp 4) (swp 5)) (swp 6)))

private def mkWV (cfg : C5Cfg) (W hf : Nat) (py : Fin 7 → Nat) : Nat :=
  let swv (c : Fin 7) : Nat :=
    if isSealed5 cfg.cap (colH hf c.val) (colF hf c.val) then
      Nat.land (ownCol19Y cfg c.val (colH hf c.val) (colF hf c.val) (py c))
               (nextCellCol19 cfg.boardH c.val (colH hf c.val))
    else 0
  Nat.lor W (Nat.lor (Nat.lor (Nat.lor (swv 0) (swv 1)) (Nat.lor (swv 2) (swv 3)))
                     (Nat.lor (Nat.lor (swv 4) (swv 5)) (swv 6)))

/-- Every existing White stone of `b` at row `r < cfg.boardH` is set in `mkWP`. -/
private theorem matches5_white_in_WP {H : Nat} {cfg : C5Cfg} {s175 : Nat}
    {py : Fin 7 → Nat} {b : Board}
    (ctx : StepCtx H cfg s175 py b) (hnoblk : ¬ HasFour H b .black)
    (c : Fin 7) (r : Nat) (hr : r < cfg.boardH) (hw : stone (b c) r = some .white) :
    (mkWP cfg (Nat.xor (occMask (stateHF s175)) (stateB s175)) (stateHF s175) py).testBit (idx19 c.val r) = true := by
  have hr19 : r < 19 := Nat.lt_of_lt_of_le hr (Nat.le_trans ctx.cf.boardH_le17 (by decide))
  unfold mkWP
  rw [testBit_lor, Bool.or_eq_true]
  by_cases hlt : r < colH (stateHF s175) c.val
  · left
    rw [testBit_W_eq ctx.Bocc c r hr19, decide_eq_true_eq]
    exact ⟨hlt, (ctx.m.exact_below c r hlt).2.mp hw⟩
  · right
    have hge : colH (stateHF s175) c.val ≤ r := Nat.le_of_not_lt hlt
    let g : Nat → Nat := fun d =>
      if hd : d < 7 then
        if isSealed5 cfg.cap (colH (stateHF s175) d) (colF (stateHF s175) d) then
          ownCol19Y cfg d (colH (stateHF s175) d) (colF (stateHF s175) d) (py ⟨d, hd⟩)
        else 0
      else 0
    have hg_zero : ∀ d < 7, ∀ c' < 7, ∀ r' < 19, d ≠ c' → (g d).testBit (idx19 c' r') = false := by
      intro d hd c' hc' r' hr' hne
      dsimp only [g]
      rw [dite_eq_left hd]
      split
      · exact ownCol19Y_other_zero ctx.cf d _ _ _ ⟨c', hc'⟩ r' hr' hne
      · exact Nat.zero_testBit _
    have hor := testBit_or7_cols g hg_zero c r hr19
    change (Nat.lor (Nat.lor (Nat.lor (g 0) (g 1)) (Nat.lor (g 2) (g 3)))
                    (Nat.lor (Nat.lor (g 4) (g 5)) (g 6))).testBit (idx19 c.val r) = true
    rw [hor]
    dsimp only [g]
    rw [dite_eq_left c.isLt]
    have hcs := ctx.m.col_sem c
    dsimp only at hcs
    have hse : isSealed5 cfg.cap (colH (stateHF s175) c.val) (colF (stateHF s175) c.val) = true := by
      cases hs : isSealed5 cfg.cap (colH (stateHF s175) c.val) (colF (stateHF s175) c.val)
      · exfalso
        obtain ⟨hf0, hltc⟩ := (isSealed5_iff cfg.cap _ _).mp hs
        simp only [hf0, hltc, ↓reduceIte] at hcs
        have := stone_bound _ _ _ hw; omega
      · rfl
    rw [ite_eq_left hse, ownCol19Y_col_bit ctx.cf c _ _ _ r hr]
    have hf4 := colF_lt (stateHF s175) c.val
    match hf_eq : colF (stateHF s175) c.val, hf4 with
    | 2, _ =>
        simp only [↓reduceIte, decide_eq_true_eq]
        refine ⟨hge, ?_⟩
        cases hfx : cfg.fixedH
        · have hu := ctx.cf.univ_ge hfx
          simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [↓reduceIte]
          have hfe := ctx.cf.fixed_eq hfx
          simp only [hf_eq] at hcs
          obtain ⟨hodd, _, k, hk, hfl⟩ := hcs
          have hne_top : r ≠ cfg.cap - 1 := fun heq =>
            flipped_top_not_white_fixedH hfl hodd ctx.cf.cap_even hk (by rw [← hfe.1]; exact ctx.m.valid c)
              (by rwa [← heq])
          have hlt_cap : r < cfg.cap := by omega
          omega
    | 1, _ =>
        simp only [hf_eq] at hcs
        cases hfx : cfg.fixedH
        · simp only [show (1 : Nat) ≠ 2 by decide, Bool.false_eq_true, false_and, ↓reduceIte, decide_eq_true_eq]
          have hpy0 : py c = 0 := by
            by_cases hp0 : py c = 0
            · exact hp0
            · have hpv := ctx.pv c; rw [hf_eq] at hpv
              obtain ⟨hlv, _⟩ := poisonValid_spec hpv hp0
              unfold isLive5 at hlv; cases hlv
          have hcl := hcs.2.1
          have hst := hcl r (stone_bound _ _ _ hw) hge
          rw [hw] at hst
          have hev : (r - colH (stateHF s175) c.val) % 2 = 0 :=
            Classical.byContradiction fun ho => by simp [ho] at hst
          exact ⟨hge, by simpa [hpy0] using hr, by omega, fun h => by cases h⟩
        · exfalso
          have hfe := ctx.cf.fixed_eq hfx
          simp only [hfx, ↓reduceIte] at hcs
          have := stone_bound _ _ _ hw; omega
    | 0, _ | 3, _ =>
        have hcl_ev : ((b c).length - colH (stateHF s175) c.val) % 2 = 0 ∧
            ClaimevenCol (colH (stateHF s175) c.val) (b c) := by
          simp only [hf_eq] at hcs
          try (
            have hgec : ¬ (colH (stateHF s175) c.val < cfg.cap) := fun hltc => by
              have hs := (isSealed5_iff cfg.cap (colH (stateHF s175) c.val) (colF (stateHF s175) c.val)).mpr ⟨hf_eq, hltc⟩
              rw [hs] at hse; cases hse
            rw [ite_eq_right hgec] at hcs)
          exact hcs
        have hst := hcl_ev.2 r (stone_bound _ _ _ hw) hge
        rw [hw] at hst
        have hev : (r - colH (stateHF s175) c.val) % 2 = 0 :=
          Classical.byContradiction fun ho => by simp [ho] at hst
        have hlim : r < if py c = 0 then cfg.boardH else min cfg.boardH (py c) := by
          by_cases hp0 : py c = 0
          · simpa [hp0] using hr
          · simp only [hp0, ↓reduceIte]
            have hlt_py := poisonValid_length_lt ctx.cf ctx.Bocc ctx.cv
              (fun d r' hr' hB => (ctx.m.exact_below d r' hr').1.mpr hB)
              hnoblk hcl_ev.2 hcl_ev.1 (ctx.pv c) hp0
            have := stone_bound _ _ _ hw
            exact Nat.lt_min.mpr ⟨hr, Nat.lt_trans this hlt_py⟩
        have htop : cfg.fixedH = true → isLive5 (colF (stateHF s175) c.val) = true →
            colH (stateHF s175) c.val % 2 = 1 → r < cfg.cap - 1 := by
          intro hfx _ hodd
          have hfe := ctx.cf.fixed_eq hfx
          have hlen_le : (b c).length ≤ cfg.cap := by rw [← hfe.1]; exact ctx.m.valid c
          have hlen_odd : (b c).length % 2 = 1 := by
            have := ctx.m.height_ge c; omega
          have hcap_ev := ctx.cf.cap_even
          have hrb := stone_bound _ _ _ hw
          omega
        simp only [show (0 : Nat) ≠ 2 by decide, show (3 : Nat) ≠ 2 by decide,
                   show (0 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 1 by decide,
                   and_false, ↓reduceIte, decide_eq_true_eq]
        exact ⟨hge, hlim, by omega, fun hfx _ hodd => htop hfx (by rw [hf_eq]; decide) hodd⟩

/-- Under `safeAll` (each column `w` satisfies `canBitPar19 (WP ||| exP w) (WV ||| exV w) C = false`),
    NO legal White move `w` can immediately create a White 4-in-a-row when `¬ HasFour H b .black`. -/
private theorem safeCol_no_white_win {H : Nat} {cfg : C5Cfg} {s175 : Nat}
    {py : Fin 7 → Nat} {b : Board}
    (ctx : StepCtx H cfg s175 py b) (hnoblk : ¬ HasFour H b .black)
    (w : Fin 7) (hlw : Legal H b w)
    (hcan :
      canBitPar19
        (Nat.lor (mkWP cfg (Nat.xor (occMask (stateHF s175)) (stateB s175)) (stateHF s175) py)
                 (colExtraPDef cfg w.val (colH (stateHF s175) w.val) (colF (stateHF s175) w.val) (py w)))
        (Nat.lor (mkWV cfg (Nat.xor (occMask (stateHF s175)) (stateB s175)) (stateHF s175) py)
                 (colExtraVDef cfg w.val (colH (stateHF s175) w.val) (colF (stateHF s175) w.val) (py w)))
        (mkC cfg (stateB s175) (stateHF s175)) = false) :
    ¬ HasFour H (play b w .white) .white := by
  have hnoblk' : ¬ HasFour H (play b w .white) .black :=
    fun h => hnoblk (hasFour_of_play_other (by decide) h)
  have hcol_w_after :
      (isSealed5 cfg.cap (colH (stateHF s175) w.val) (colF (stateHF s175) w.val) = false ∧
        (b w).length = colH (stateHF s175) w.val) ∨
      (colF (stateHF s175) w.val = 2 ∧ colH (stateHF s175) w.val < (b w).length ∧
        ∃ k, colH (stateHF s175) w.val + 2 * k < (b w).length ∧
          FlippedCol (colH (stateHF s175) w.val) k (play b w .white w)) ∨
      (isLive5 (colF (stateHF s175) w.val) = true ∧
        isSealed5 cfg.cap (colH (stateHF s175) w.val) (colF (stateHF s175) w.val) = true ∧
        ((b w).length - colH (stateHF s175) w.val) % 2 = 0 ∧
        ClaimevenCol (colH (stateHF s175) w.val) (play b w .white w)) := by
    have hcs := ctx.m.col_sem w
    dsimp only at hcs
    have hf4 := colF_lt (stateHF s175) w.val
    match hf_eq : colF (stateHF s175) w.val, hf4 with
    | 0, _ =>
        simp only [hf_eq] at hcs
        by_cases hlt : colH (stateHF s175) w.val < cfg.cap
        · rw [ite_eq_left hlt] at hcs
          exact Or.inl ⟨(isSealed5_iff cfg.cap _ _).mpr ⟨rfl, hlt⟩, hcs⟩
        · rw [ite_eq_right hlt] at hcs
          have hse : isSealed5 cfg.cap (colH (stateHF s175) w.val) 0 = true := by
            cases hs : isSealed5 cfg.cap (colH (stateHF s175) w.val) 0
            · exact absurd ((isSealed5_iff cfg.cap _ _).mp hs).2 hlt
            · rfl
          refine Or.inr (Or.inr ⟨by decide, hse, hcs.1, ?_⟩)
          rw [play_eq]; exact claimeven_play_white hcs.2 (ctx.m.height_ge w) hcs.1
    | 1, _ =>
        simp only [hf_eq] at hcs
        unfold Legal at hlw; omega
    | 2, _ =>
        simp only [hf_eq] at hcs
        obtain ⟨_, hodd, k, hk, hfl⟩ := hcs
        refine Or.inr (Or.inl ⟨rfl, by omega, k, hk, ?_⟩)
        rw [play_eq]; exact flipped_play_white hfl hk hodd
    | 3, _ =>
        simp only [hf_eq] at hcs
        have hse : isSealed5 cfg.cap (colH (stateHF s175) w.val) 3 = true := rfl
        refine Or.inr (Or.inr ⟨by decide, hse, hcs.1, ?_⟩)
        rw [play_eq]; exact claimeven_play_white hcs.2 (ctx.m.height_ge w) hcs.1
  -- 1. CoverInv on play b w .white
  have hinv_b : CoverInv b (fun c r => r < cfg.boardH ∧ (mkC cfg (stateB s175) (stateHF s175)).testBit (idx19 c.val r) = true) :=
    coverInv_of_matches5 ctx.cf ctx.m ctx.Bocc
  have hinv' : CoverInv (play b w .white) (fun c r => r < cfg.boardH ∧ (mkC cfg (stateB s175) (stateHF s175)).testBit (idx19 c.val r) = true) := by
    apply coverInv_play_white hinv_b
    intro ⟨hr, hC⟩
    rcases testBit_C_mask ctx.cf ctx.Bocc w (b w).length hr hC with ⟨hr1, hlt, hBbit⟩ | hgt
    · exact ⟨hr1, (ctx.m.exact_below w ((b w).length - 1) hlt).1.mpr hBbit⟩
    · rcases hcol_w_after with ⟨_, heq⟩ | ⟨_, _, k, _, hfl⟩ | ⟨_, _, _, hcl⟩
      · omega
      · have hst : stone (play b w .white w) (b w).length = some .white := by
          rw [play_eq, stone_append, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
        obtain ⟨hr1, hblk⟩ := flipped_cell_covered hfl hgt hst
        rw [play_eq, stone_append, ite_eq_left (by omega)] at hblk
        exact ⟨hr1, hblk⟩
      · have hst : stone (play b w .white w) (b w).length = some .white := by
          rw [play_eq, stone_append, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
        obtain ⟨hr1, hblk⟩ := claimeven_cell_covered hcl hgt hst
        rw [play_eq, stone_append, ite_eq_left (by omega)] at hblk
        exact ⟨hr1, hblk⟩
  -- 2. High rows (≥ 14) covered when fixedH = false
  have hhigh' : cfg.fixedH = false → ∀ (c : Fin 7) (r : Nat), 14 ≤ r →
      stone (play b w .white c) r = some .white → 1 ≤ r ∧ stone (play b w .white c) (r - 1) = some .black := by
    intro hfx c r hr14 hst
    by_cases hcw : c = w
    · subst hcw
      have h13 : colH (stateHF s175) c.val ≤ 13 := (colValid5_le_lowH ctx.cf (ctx.cv c)).2 hfx
      have hgt : colH (stateHF s175) c.val < r := by omega
      rcases hcol_w_after with ⟨_, heq⟩ | ⟨_, _, k, _, hfl⟩ | ⟨_, _, _, hcl⟩
      · have := stone_bound _ _ _ hst
        rw [play_eq, List.length_append, List.length_singleton, heq] at this
        have hcap12 : cfg.cap ≤ 12 := by have := ctx.cf.cap_le; simpa [hfx] using this
        omega
      · exact flipped_cell_covered hfl hgt hst
      · exact claimeven_cell_covered hcl hgt hst
    · rw [play_ne b w c .white hcw] at hst ⊢
      exact matches5_high_covered ctx.cf ctx.m ctx.cv hfx c r hr14 hst
  -- 3. All White stones in [0, 7) × [0, boardH) are in WP ||| xp
  have hP' : ∀ (c : Fin 7) (r : Nat), r < cfg.boardH → stone (play b w .white c) r = some .white →
      (Nat.lor (mkWP cfg (Nat.xor (occMask (stateHF s175)) (stateB s175)) (stateHF s175) py)
               (colExtraPDef cfg w.val (colH (stateHF s175) w.val) (colF (stateHF s175) w.val) (py w))).testBit (idx19 c.val r) = true := by
    intro c r hr hst
    have hr19 : r < 19 := Nat.lt_of_lt_of_le hr (Nat.le_trans ctx.cf.boardH_le17 (by decide))
    rw [testBit_lor, Bool.or_eq_true]
    by_cases hcw : c = w
    · subst hcw
      rw [play_eq, stone_append] at hst
      by_cases hlt : r < (b c).length
      · rw [ite_eq_left hlt] at hst
        exact Or.inl (matches5_white_in_WP ctx hnoblk c r hr hst)
      · rw [ite_eq_right hlt] at hst
        by_cases heq : r = (b c).length
        · subst heq
          rcases hcol_w_after with ⟨hns, hlen⟩ | ⟨hf2, hgt, k, hk, hfl⟩ | ⟨hlv, hse, hev, hcl⟩
          · right
            unfold colExtraPDef
            rw [hns]; simp only [Bool.not_false, ↓reduceIte, testBit_pow2]
            rw [hlen]; exact decide_eq_true rfl
          · left
            unfold mkWP; rw [testBit_lor, Bool.or_eq_true]; right
            let g : Nat → Nat := fun d =>
              if hd : d < 7 then
                if isSealed5 cfg.cap (colH (stateHF s175) d) (colF (stateHF s175) d) then
                  ownCol19Y cfg d (colH (stateHF s175) d) (colF (stateHF s175) d) (py ⟨d, hd⟩)
                else 0
              else 0
            have hg_zero : ∀ d < 7, ∀ c' < 7, ∀ r' < 19, d ≠ c' → (g d).testBit (idx19 c' r') = false := by
              intro d hd c' hc' r' hr' hne
              dsimp only [g]; rw [dite_eq_left hd]; split
              · exact ownCol19Y_other_zero ctx.cf d _ _ _ ⟨c', hc'⟩ r' hr' hne
              · exact Nat.zero_testBit _
            change (Nat.lor (Nat.lor (Nat.lor (g 0) (g 1)) (Nat.lor (g 2) (g 3)))
                            (Nat.lor (Nat.lor (g 4) (g 5)) (g 6))).testBit (idx19 c.val (b c).length) = true
            rw [testBit_or7_cols g hg_zero c (b c).length hr19]
            dsimp only [g]; rw [dite_eq_left c.isLt]
            have hse : isSealed5 cfg.cap (colH (stateHF s175) c.val) (colF (stateHF s175) c.val) = true := by
              rw [hf2]; rfl
            rw [ite_eq_left hse, ownCol19Y_col_bit ctx.cf c _ _ _ (b c).length hr]
            simp only [hf2, ↓reduceIte, decide_eq_true_eq]
            refine ⟨Nat.le_of_lt hgt, ?_⟩
            cases hfx : cfg.fixedH
            · have hu := ctx.cf.univ_ge hfx
              simp only [Bool.false_eq_true, ↓reduceIte]; omega
            · simp only [↓reduceIte]
              have hfe := ctx.cf.fixed_eq hfx
              have hcs := ctx.m.col_sem c; dsimp only at hcs; simp only [hf2] at hcs
              have hlen_ev : (b c).length % 2 = 0 := by omega
              have hcap_ev := ctx.cf.cap_even
              unfold Legal at hlw; omega
          · by_cases htop_case : cfg.fixedH = true ∧ colH (stateHF s175) c.val % 2 = 1 ∧ (b c).length = cfg.cap - 1
            · obtain ⟨hfx, hodd, htop_eq⟩ := htop_case
              have hpy0 : py c = 0 := by
                by_cases hp0 : py c = 0
                · exact hp0
                · exfalso
                  have hcl_b : ClaimevenCol (colH (stateHF s175) c.val) (b c) := by
                    intro r' hr' hge'; have := hcl r' (by rw [play_eq, List.length_append, List.length_singleton]; omega) hge'
                    rw [play_eq, stone_append, ite_eq_left hr'] at this; exact this
                  have hlt_py := poisonValid_length_lt ctx.cf ctx.Bocc ctx.cv
                    (fun d r' hr' hB => (ctx.m.exact_below d r' hr').1.mpr hB)
                    hnoblk hcl_b hev (ctx.pv c) hp0
                  obtain ⟨_, _, hltL, _, _⟩ := poisonValid_spec (ctx.pv c) hp0
                  have hfe := ctx.cf.fixed_eq hfx; omega
              right
              unfold colExtraPDef
              have hcond : (cfg.fixedH && isLive5 (colF (stateHF s175) c.val) && isOddN (colH (stateHF s175) c.val) &&
                  Nat.ble (Nat.add (colH (stateHF s175) c.val) 1) cfg.cap && Nat.beq (py c) 0) = true := by
                have hle : colH (stateHF s175) c.val + 1 ≤ cfg.cap := by have := ctx.m.height_ge c; omega
                rw [hfx, hlv, isOddN_eq_mod, decide_eq_true hodd, Nat.ble_eq_true_of_le hle, hpy0]
                rfl
              rw [hse]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              rw [ite_eq_left hcond, testBit_pow2, htop_eq]; exact decide_eq_true rfl
            · left
              unfold mkWP; rw [testBit_lor, Bool.or_eq_true]; right
              let g : Nat → Nat := fun d =>
                if hd : d < 7 then
                  if isSealed5 cfg.cap (colH (stateHF s175) d) (colF (stateHF s175) d) then
                    ownCol19Y cfg d (colH (stateHF s175) d) (colF (stateHF s175) d) (py ⟨d, hd⟩)
                  else 0
                else 0
              have hg_zero : ∀ d < 7, ∀ c' < 7, ∀ r' < 19, d ≠ c' → (g d).testBit (idx19 c' r') = false := by
                intro d hd c' hc' r' hr' hne
                dsimp only [g]; rw [dite_eq_left hd]; split
                · exact ownCol19Y_other_zero ctx.cf d _ _ _ ⟨c', hc'⟩ r' hr' hne
                · exact Nat.zero_testBit _
              change (Nat.lor (Nat.lor (Nat.lor (g 0) (g 1)) (Nat.lor (g 2) (g 3)))
                              (Nat.lor (Nat.lor (g 4) (g 5)) (g 6))).testBit (idx19 c.val (b c).length) = true
              rw [testBit_or7_cols g hg_zero c (b c).length hr19]
              dsimp only [g]; rw [dite_eq_left c.isLt, ite_eq_left hse,
                ownCol19Y_col_bit ctx.cf c _ _ _ (b c).length hr]
              have hcl_b : ClaimevenCol (colH (stateHF s175) c.val) (b c) := by
                intro r' hr' hge'; have := hcl r' (by rw [play_eq, List.length_append, List.length_singleton]; omega) hge'
                rw [play_eq, stone_append, ite_eq_left hr'] at this; exact this
              have hlim : (b c).length < if py c = 0 then cfg.boardH else min cfg.boardH (py c) := by
                by_cases hp0 : py c = 0
                · simpa [hp0] using hr
                · simp only [hp0, ↓reduceIte]
                  have hlt_py := poisonValid_length_lt ctx.cf ctx.Bocc ctx.cv
                    (fun d r' hr' hB => (ctx.m.exact_below d r' hr').1.mpr hB)
                    hnoblk hcl_b hev (ctx.pv c) hp0
                  exact Nat.lt_min.mpr ⟨hr, hlt_py⟩
              have hf03 := (isLive5_iff (colF_lt (stateHF s175) c.val)).mp hlv
              have hfne2 : colF (stateHF s175) c.val ≠ 2 := by omega
              have hfne1 : ¬ (cfg.fixedH = true ∧ colF (stateHF s175) c.val = 1) := by omega
              rw [ite_eq_right hfne2, ite_eq_right hfne1, decide_eq_true_eq]
              refine ⟨ctx.m.height_ge c, hlim, by have := ctx.m.height_ge c; omega, fun hfx _ hodd => ?_⟩
              have hfe := ctx.cf.fixed_eq hfx
              unfold Legal at hlw
              have hne : (b c).length ≠ cfg.cap - 1 := fun heq => htop_case ⟨hfx, hodd, heq⟩
              omega
        · rw [ite_eq_right heq] at hst; cases hst
    · rw [play_ne b w c .white hcw] at hst
      exact Or.inl (matches5_white_in_WP ctx hnoblk c r hr hst)
  -- 4. Vertical 4-in-a-row bits are in WV ||| xv
  have hV' : ∀ (c : Fin 7) (r : Nat),
      stone (play b w .white c) r = some .white →
      stone (play b w .white c) (r + 1) = some .white →
      stone (play b w .white c) (r + 2) = some .white →
      stone (play b w .white c) (r + 3) = some .white →
      (Nat.lor (mkWV cfg (Nat.xor (occMask (stateHF s175)) (stateB s175)) (stateHF s175) py)
               (colExtraVDef cfg w.val (colH (stateHF s175) w.val) (colF (stateHF s175) w.val) (py w))).testBit (idx19 c.val r) = true ∧
      (Nat.lor (mkWV cfg (Nat.xor (occMask (stateHF s175)) (stateB s175)) (stateHF s175) py)
               (colExtraVDef cfg w.val (colH (stateHF s175) w.val) (colF (stateHF s175) w.val) (py w))).testBit (idx19 c.val (r + 1)) = true ∧
      (Nat.lor (mkWV cfg (Nat.xor (occMask (stateHF s175)) (stateB s175)) (stateHF s175) py)
               (colExtraVDef cfg w.val (colH (stateHF s175) w.val) (colF (stateHF s175) w.val) (py w))).testBit (idx19 c.val (r + 2)) = true ∧
      (Nat.lor (mkWV cfg (Nat.xor (occMask (stateHF s175)) (stateB s175)) (stateHF s175) py)
               (colExtraVDef cfg w.val (colH (stateHF s175) w.val) (colF (stateHF s175) w.val) (py w))).testBit (idx19 c.val (r + 3)) = true := by
    intro c r hs0 hs1 hs2 hs3
    have hno_adj : ∀ r', colH (stateHF s175) c.val ≤ r' →
        ¬ (stone (play b w .white c) r' = some .white ∧
           stone (play b w .white c) (r' + 1) = some .white) := by
      intro r' hge' ⟨ha, hb⟩
      by_cases hcw : c = w
      · subst hcw
        rcases hcol_w_after with ⟨_, hlen⟩ | ⟨_, _, k, _, hfl⟩ | ⟨_, _, _, hcl⟩
        · have hb' := stone_bound _ _ _ hb
          rw [play_eq, List.length_append, List.length_singleton, hlen] at hb'
          omega
        · exact flipped_no_adj_white hfl hge' ha hb
        · exact claimeven_no_adj_white hcl hge' ha hb
      · rw [play_ne b w c .white hcw] at ha hb
        have hcs := ctx.m.col_sem c; dsimp only at hcs
        have hf4 := colF_lt (stateHF s175) c.val
        match hf_eq : colF (stateHF s175) c.val, hf4 with
        | 0, _ =>
            simp only [hf_eq] at hcs
            by_cases hlt : colH (stateHF s175) c.val < cfg.cap
            · rw [ite_eq_left hlt] at hcs; have := stone_bound _ _ _ hb; omega
            · rw [ite_eq_right hlt] at hcs; exact claimeven_no_adj_white hcs.2 hge' ha hb
        | 1, _ => simp only [hf_eq] at hcs; exact claimeven_no_adj_white hcs.2.1 hge' ha hb
        | 2, _ => simp only [hf_eq] at hcs; obtain ⟨k, _, hfl⟩ := hcs.2.2; exact flipped_no_adj_white hfl hge' ha hb
        | 3, _ => simp only [hf_eq] at hcs; exact claimeven_no_adj_white hcs.2 hge' ha hb
    have hr2_lt : r + 2 < colH (stateHF s175) c.val :=
      Classical.byContradiction fun hge => hno_adj (r + 2) (by omega) ⟨hs2, hs3⟩
    have hr_in_W : ∀ r', r' < colH (stateHF s175) c.val → stone (play b w .white c) r' = some .white →
        (Nat.lor (mkWV cfg (Nat.xor (occMask (stateHF s175)) (stateB s175)) (stateHF s175) py)
                 (colExtraVDef cfg w.val (colH (stateHF s175) w.val) (colF (stateHF s175) w.val) (py w))).testBit (idx19 c.val r') = true := by
      intro r' hr' hst'
      have hst_b : stone (b c) r' = some .white := by
        by_cases hcw : c = w
        · subst hcw
          rw [play_eq, stone_append, ite_eq_left (Nat.lt_of_lt_of_le hr' (ctx.m.height_ge c))] at hst'
          exact hst'
        · rwa [play_ne b w c .white hcw] at hst'
      have hr'19 : r' < 19 := Nat.lt_trans hr' (Nat.lt_trans (colH_lt _ _) (by decide))
      rw [testBit_lor, Bool.or_eq_true]; left
      unfold mkWV; rw [testBit_lor, Bool.or_eq_true]; left
      rw [testBit_W_eq ctx.Bocc c r' hr'19, decide_eq_true_eq]
      exact ⟨hr', (ctx.m.exact_below c r' hr').2.mp hst_b⟩
    refine ⟨hr_in_W r (by omega) hs0, hr_in_W (r + 1) (by omega) hs1, hr_in_W (r + 2) hr2_lt hs2, ?_⟩
    by_cases hr3_lt : r + 3 < colH (stateHF s175) c.val
    · exact hr_in_W (r + 3) hr3_lt hs3
    · have hr3_eq : r + 3 = colH (stateHF s175) c.val := by omega
      rw [hr3_eq] at hs3 ⊢
      have hlt_bh : colH (stateHF s175) c.val < cfg.boardH := by
        have hlt_b := stone_bound _ _ _ hs3
        have hle_H : (play b w .white c).length ≤ H := valid_play ctx.m.valid hlw c
        cases hfx : cfg.fixedH
        · have h13 := (colValid5_le_lowH ctx.cf (ctx.cv c)).2 hfx
          have hu := ctx.cf.univ_ge hfx; omega
        · have hfe := ctx.cf.fixed_eq hfx; omega
      have h19 : colH (stateHF s175) c.val < 19 := Nat.lt_of_lt_of_le hlt_bh (Nat.le_trans ctx.cf.boardH_le17 (by decide))
      have hP3 := hP' c (colH (stateHF s175) c.val) hlt_bh hs3
      rw [testBit_lor, Bool.or_eq_true] at hP3 ⊢
      rcases hP3 with hWP3 | hxp3
      · left
        unfold mkWP at hWP3
        rw [testBit_lor, Bool.or_eq_true] at hWP3
        rcases hWP3 with hW3 | hswp3
        · unfold mkWV; rw [testBit_lor, Bool.or_eq_true]; left; exact hW3
        · unfold mkWV; rw [testBit_lor, Bool.or_eq_true]; right
          let gp : Nat → Nat := fun d =>
            if hd : d < 7 then
              if isSealed5 cfg.cap (colH (stateHF s175) d) (colF (stateHF s175) d) then
                ownCol19Y cfg d (colH (stateHF s175) d) (colF (stateHF s175) d) (py ⟨d, hd⟩)
              else 0
            else 0
          have hgp : ∀ d < 7, ∀ c' < 7, ∀ r' < 19, d ≠ c' → (gp d).testBit (idx19 c' r') = false := by
            intro d hd c' hc' r' hr' hne
            dsimp only [gp]; rw [dite_eq_left hd]; split
            · exact ownCol19Y_other_zero ctx.cf d _ _ _ ⟨c', hc'⟩ r' hr' hne
            · exact Nat.zero_testBit _
          have hswp_eq := testBit_or7_cols gp hgp c (colH (stateHF s175) c.val) h19
          change (Nat.lor (Nat.lor (Nat.lor (gp 0) (gp 1)) (Nat.lor (gp 2) (gp 3)))
                          (Nat.lor (Nat.lor (gp 4) (gp 5)) (gp 6))).testBit (idx19 c.val (colH (stateHF s175) c.val)) = true at hswp3
          rw [hswp_eq] at hswp3
          dsimp only [gp] at hswp3; rw [dite_eq_left c.isLt] at hswp3
          let gv : Nat → Nat := fun d =>
            if hd : d < 7 then
              if isSealed5 cfg.cap (colH (stateHF s175) d) (colF (stateHF s175) d) then
                Nat.land (ownCol19Y cfg d (colH (stateHF s175) d) (colF (stateHF s175) d) (py ⟨d, hd⟩))
                         (nextCellCol19 cfg.boardH d (colH (stateHF s175) d))
              else 0
            else 0
          have hgv : ∀ d < 7, ∀ c' < 7, ∀ r' < 19, d ≠ c' → (gv d).testBit (idx19 c' r') = false := by
            intro d hd c' hc' r' hr' hne
            dsimp only [gv]; rw [dite_eq_left hd]; split
            · rw [testBit_land, ownCol19Y_other_zero ctx.cf d _ _ _ ⟨c', hc'⟩ r' hr' hne]; rfl
            · exact Nat.zero_testBit _
          change (Nat.lor (Nat.lor (Nat.lor (gv 0) (gv 1)) (Nat.lor (gv 2) (gv 3)))
                          (Nat.lor (Nat.lor (gv 4) (gv 5)) (gv 6))).testBit (idx19 c.val (colH (stateHF s175) c.val)) = true
          rw [testBit_or7_cols gv hgv c (colH (stateHF s175) c.val) h19]
          dsimp only [gv]; rw [dite_eq_left c.isLt]
          cases hs : isSealed5 cfg.cap (colH (stateHF s175) c.val) (colF (stateHF s175) c.val)
          · simp [hs] at hswp3
          · simp only [hs, ↓reduceIte] at hswp3 ⊢
            rw [testBit_land, hswp3,
                nextCellCol19_testBit (Nat.le_trans ctx.cf.boardH_le17 (by decide)) c.val (colH (stateHF s175) c.val) c.val (colH (stateHF s175) c.val) h19]
            simp [hlt_bh]
      · right
        unfold colExtraPDef at hxp3
        unfold colExtraVDef
        cases hs : isSealed5 cfg.cap (colH (stateHF s175) w.val) (colF (stateHF s175) w.val)
        · simp only [hs, Bool.not_false, ↓reduceIte] at hxp3 ⊢; exact hxp3
        · simp only [hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hxp3 ⊢
          split at hxp3
          · rename_i hcond
            rw [testBit_pow2, decide_eq_true_eq] at hxp3
            have hcw : c.val = w.val ∧ colH (stateHF s175) c.val = cfg.cap - 1 := by
              unfold idx19 at hxp3
              have hfx : cfg.fixedH = true := by
                simp only [Bool.and_eq_true] at hcond; exact hcond.1.1.1.1
              have hcap16 : cfg.cap ≤ 16 := by have := ctx.cf.cap_le; simpa [hfx] using this
              have htop19 : cfg.cap - 1 < 19 := by omega
              change 19 * c.val + colH (stateHF s175) c.val = 19 * w.val + (cfg.cap - 1) at hxp3
              omega
            have hcw' : c = w := Fin.ext hcw.1
            subst hcw'
            simp only [Bool.and_eq_true] at hcond
            have hcondV : (cfg.fixedH && isLive5 (colF (stateHF s175) c.val) && isOddN (colH (stateHF s175) c.val) &&
                Nat.beq (colH (stateHF s175) c.val) (Nat.sub cfg.cap 1) && Nat.beq (py c) 0) = true := by
              rw [hcond.1.1.1.1, hcond.1.1.1.2, hcond.1.1.2, hcond.2, hcw.2]
              simp
            rw [ite_eq_left hcondV, testBit_pow2, decide_eq_true_eq]
            exact hxp3
          · rw [Nat.zero_testBit] at hxp3; cases hxp3
  exact no_white_four_of_bitpar ctx.cf hnoblk' hcan hinv' hhigh' hP' hV'

/-- Soundness of `tag = 0` (`doubleThreat`): two distinct open columns each with immediate Black 4-in-a-row. -/
private theorem doubleThreat_sound {H : Nat} {cfg : C5Cfg} {s175 : Nat}
    {py : Fin 7 → Nat} {b : Board}
    (ctx : StepCtx H cfg s175 py b)
    (hnow : ¬ HasFour H b .white)
    (hno_imm : ∀ w : Fin 7, Legal H b w → ¬ HasFour H (play b w .white) .white)
    {c1 c2 : Nat}
    (hc1 : c1 < 7) (hc2 : c2 < 7) (hne : c1 ≠ c2)
    (hns1 : isSealed5 cfg.cap (colH (stateHF s175) c1) (colF (stateHF s175) c1) = false)
    (hns2 : isSealed5 cfg.cap (colH (stateHF s175) c2) (colF (stateHF s175) c2) = false)
    (hrf1 : realFourLit (Nat.lor (stateB s175) (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c1) (colH (stateHF s175) c1)))) = true)
    (hrf2 : realFourLit (Nat.lor (stateB s175) (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c2) (colH (stateHF s175) c2)))) = true) :
    Won H b := by
  let f1 : Fin 7 := ⟨c1, hc1⟩
  let f2 : Fin 7 := ⟨c2, hc2⟩
  have hne' : f1 ≠ f2 := fun h => hne (congrArg Fin.val h)
  have mk_win : ∀ (fc : Fin 7),
      isSealed5 cfg.cap (colH (stateHF s175) fc.val) (colF (stateHF s175) fc.val) = false →
      realFourLit (Nat.lor (stateB s175) (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 fc.val) (colH (stateHF s175) fc.val)))) = true →
      Legal H b fc ∧ HasFour H (play b fc .black) .black := by
    intro fc hns hrf
    obtain ⟨hf0, hltc⟩ := (isSealed5_iff cfg.cap _ _).mp hns
    have hcs := ctx.m.col_sem fc; dsimp only at hcs
    simp only [hf0, hltc, ↓reduceIte] at hcs
    have hltL : colH (stateHF s175) fc.val < cfg.lowH := by
      cases hfx : cfg.fixedH
      · have hu := ctx.cf.univ_ge hfx; omega
      · have hfe := ctx.cf.fixed_eq hfx; omega
    have hleg : Legal H b fc := by unfold Legal; rw [hcs]; exact Nat.lt_of_lt_of_le hltL ctx.cf.lowH_le_H
    refine ⟨hleg, realFour_B_plus_bit_hasFour ctx.cf ctx.Bocc ctx.cv ?_ hltL ?_ hrf⟩
    · intro d r' hr' hB
      have hst := (ctx.m.exact_below d r' hr').1.mpr hB
      by_cases hdf : d = fc
      · subst hdf; rw [play_eq, stone_append, ite_eq_left (by rw [hcs]; exact hr')]; exact hst
      · rw [play_ne b fc d .black hdf]; exact hst
    · rw [play_eq, stone_append, hcs, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
  obtain ⟨hl1, hw1⟩ := mk_win f1 hns1 hrf1
  obtain ⟨hl2, hw2⟩ := mk_win f2 hns2 hrf2
  exact ⟨2, double_threat_wins ctx.m.turn_white hnow hno_imm hne' hl1 hl2 hw1 hw2⟩

/-! ## Section 6: `tag = 1` (`checkPlan5` & `tempoCheck`) Soundness -/

private theorem coverInv_play_black {b : Board} {C : Fin 7 → Nat → Prop} {c : Fin 7}
    (hinv : CoverInv b C) : CoverInv (play b c .black) C := by
  intro d r hcr hst
  by_cases hdc : d = c
  · subst hdc
    rw [play_eq] at hst ⊢
    have hst' : stone (b d) r = some .white := stone_append_other (by decide) hst
    obtain ⟨hr1, hblk⟩ := hinv d r hcr hst'
    have hlt := stone_bound _ _ _ hst'
    exact ⟨hr1, by rw [stone_append, ite_eq_left (by omega)]; exact hblk⟩
  · rw [play_ne b c d .black hdc] at hst ⊢
    exact hinv d r hcr hst

private theorem canBitPar19_of_flat_and_can {P V Q C : Nat}
    (hcan : canBitPar19 P V C = false) (hflat : flatBitPar19 Q C = false) :
    canBitPar19 Q V C = false := by
  unfold canBitPar19 at hcan ⊢
  unfold flatBitPar19 at hflat
  simp only [Bool.not_eq_false', Nat.beq_eq] at hcan hflat ⊢
  have hfv : fa19 V 1 = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    have hi := congrArg (fun x => x.testBit i) hcan
    simp only [testBit_lor, Nat.zero_testBit, Bool.or_eq_false_iff] at hi
    rw [Nat.zero_testBit]; exact hi.1.1
  have hfl : ∀ i, (Nat.lor (Nat.lor (Nat.land (fa19 Q 19) (Nat.xor (fa19 Q 19) (fa19 C 19)))
                                    (Nat.land (fa19 Q 20) (Nat.xor (fa19 Q 20) (fa19 C 20))))
                           (Nat.land (fa19 Q 18) (Nat.xor (fa19 Q 18) (fa19 C 18)))).testBit i = false := by
    intro i; rw [hflat, Nat.zero_testBit]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.zero_testBit, hfv]
  have hi := hfl i
  simp only [testBit_lor, Nat.zero_testBit, Bool.or_eq_false_iff] at hi ⊢
  exact ⟨⟨trivial, hi.1.1⟩, ⟨hi.1.2, hi.2⟩⟩

private theorem tempoGetU_eq (U : Fin 7 → Nat) (f : Fin 7) :
    tempoGetU (U 0) (U 1) (U 2) (U 3) (U 4) (U 5) (U 6) f.val = U f := by
  rcases f with ⟨v, hv⟩
  match v, hv with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl

private theorem tempoTryF_spec (U : Fin 7 → Nat) (C : Nat)
    (recCall : Nat → Nat → Nat → Nat → Bool) (rest bo P V : Nat) :
    ∀ n ≤ 7,
      tempoTryF (U 0) (U 1) (U 2) (U 3) (U 4) (U 5) (U 6) C recCall rest bo P V n = true →
      ∃ f : Fin 7, f.val < n ∧
        (Nat.lor rest bo).testBit f.val = true ∧
        flatBitPar19 (Nat.lor P (U f)) C = false ∧
        recCall (Nat.sub rest (Nat.land rest (Nat.shiftLeft 1 f.val)))
                (Nat.sub bo (Nat.land bo (Nat.shiftLeft 1 f.val)))
                (Nat.lor P (U f)) V = true
  | 0, _, h => by cases h
  | n + 1, hle, h => by
      unfold tempoTryF at h
      rw [Bool.or_eq_true] at h
      rcases h with hhere | hprev
      · have hne0 : Nat.land (Nat.lor rest bo) (Nat.shiftLeft 1 n) ≠ 0 := by
          intro hz
          rw [hz] at hhere; simp at hhere
        have hbit : (Nat.lor rest bo).testBit n = true := by
          cases hb : (Nat.lor rest bo).testBit n
          · exfalso; apply hne0
            apply Nat.eq_of_testBit_eq; intro j
            rw [testBit_land, testBit_pow2, Nat.zero_testBit]
            by_cases hj : j = n
            · subst hj; rw [hb]; rfl
            · simp [hj]
          · rfl
        have hbeq : Nat.beq (Nat.land (Nat.lor rest bo) (Nat.shiftLeft 1 n)) 0 = false := by
          cases hb : Nat.beq (Nat.land (Nat.lor rest bo) (Nat.shiftLeft 1 n)) 0
          · rfl
          · rw [Nat.beq_eq] at hb; exact absurd hb hne0
        simp only [hbeq, Bool.not_false, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hhere
        let fn : Fin 7 := ⟨n, by omega⟩
        refine ⟨fn, Nat.lt_succ_self n, hbit, ?_, ?_⟩
        · have hu := tempoGetU_eq U fn
          rw [flatLit_eq, hu] at hhere; exact hhere.1
        · have hu := tempoGetU_eq U fn
          rw [hu] at hhere; exact hhere.2
      · obtain ⟨f, hfn, hbit, hfl, hrec⟩ := tempoTryF_spec U C recCall rest bo P V n (by omega) hprev
        exact ⟨f, Nat.lt_succ_of_lt hfn, hbit, hfl, hrec⟩

private theorem tempoCheckW_spec (cfg : C5Cfg) (hf : Nat) (U : Fin 7 → Nat) (C : Nat)
    (recCall : Nat → Nat → Nat → Nat → Bool) (both bo P0 V0 : Nat) :
    ∀ n ≤ 7,
      tempoCheckW cfg hf (U 0) (U 1) (U 2) (U 3) (U 4) (U 5) (U 6) C recCall both bo P0 V0 n = true →
      ∀ w : Fin 7, w.val < n → both.testBit w.val = true →
        let P := if cfg.fixedH && isOddN (colH hf w.val) then
                   Nat.lor P0 (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 w.val) (Nat.sub cfg.cap 1)))
                 else P0
        let V := if cfg.fixedH && isOddN (colH hf w.val) && Nat.beq (colH hf w.val) (Nat.sub cfg.cap 1) then
                   Nat.lor V0 (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 w.val) (Nat.sub cfg.cap 1)))
                 else V0
        canBitPar19 P V C = false ∧
        tempoTryF (U 0) (U 1) (U 2) (U 3) (U 4) (U 5) (U 6) C recCall
          (Nat.sub both (Nat.shiftLeft 1 w.val)) bo P V 7 = true
  | 0, _, _, _, hw, _ => by omega
  | n + 1, hle, h, w, hwn, hbw => by
      unfold tempoCheckW at h
      by_cases hweq : w.val = n
      · have hne0 : Nat.land both (Nat.shiftLeft 1 n) ≠ 0 := by
          intro hz
          have hn := congrArg (fun x => x.testBit n) hz
          rw [testBit_land, testBit_pow2, Nat.zero_testBit, ← hweq, hbw] at hn
          simp at hn
        have hbeq : Nat.beq (Nat.land both (Nat.shiftLeft 1 n)) 0 = false := by
          cases hb : Nat.beq (Nat.land both (Nat.shiftLeft 1 n)) 0
          · rfl
          · rw [Nat.beq_eq] at hb; exact absurd hb hne0
        dsimp only at h
        rw [hbeq] at h
        simp only [Bool.not_false, ↓reduceIte] at h
        let Pn := if cfg.fixedH && isOddN (colH hf n) then
                    Nat.lor P0 (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 n) (Nat.sub cfg.cap 1)))
                  else P0
        let Vn := if cfg.fixedH && isOddN (colH hf n) && Nat.beq (colH hf n) (Nat.sub cfg.cap 1) then
                    Nat.lor V0 (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 n) (Nat.sub cfg.cap 1)))
                  else V0
        cases hcan : canLit Pn Vn C
        · change (if canLit Pn Vn C = true then false
                  else tempoTryF (U 0) (U 1) (U 2) (U 3) (U 4) (U 5) (U 6) C recCall
                         (Nat.sub both (Nat.shiftLeft 1 n)) bo Pn Vn 7 &&
                       tempoCheckW cfg hf (U 0) (U 1) (U 2) (U 3) (U 4) (U 5) (U 6) C recCall both bo P0 V0 n) = true at h
          rw [hcan] at h
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
          rw [canLit_eq] at hcan
          rw [hweq]; exact ⟨hcan, h.1⟩
        · change (if canLit Pn Vn C = true then false else _) = true at h
          rw [hcan] at h; cases h
      · have hrec_ok : tempoCheckW cfg hf (U 0) (U 1) (U 2) (U 3) (U 4) (U 5) (U 6) C recCall both bo P0 V0 n = true := by
          dsimp only at h
          cases hbeq : Nat.beq (Nat.land both (Nat.shiftLeft 1 n)) 0
          · rw [hbeq] at h
            simp only [Bool.not_false, ↓reduceIte] at h
            let Pn := if cfg.fixedH && isOddN (colH hf n) then
                        Nat.lor P0 (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 n) (Nat.sub cfg.cap 1)))
                      else P0
            let Vn := if cfg.fixedH && isOddN (colH hf n) && Nat.beq (colH hf n) (Nat.sub cfg.cap 1) then
                        Nat.lor V0 (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 n) (Nat.sub cfg.cap 1)))
                      else V0
            cases hcan : canLit Pn Vn C
            · change (if canLit Pn Vn C = true then false
                      else tempoTryF (U 0) (U 1) (U 2) (U 3) (U 4) (U 5) (U 6) C recCall
                             (Nat.sub both (Nat.shiftLeft 1 n)) bo Pn Vn 7 &&
                           tempoCheckW cfg hf (U 0) (U 1) (U 2) (U 3) (U 4) (U 5) (U 6) C recCall both bo P0 V0 n) = true at h
              rw [hcan] at h
              simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
              exact h.2
            · change (if canLit Pn Vn C = true then false else _) = true at h
              rw [hcan] at h; cases h
          · rw [hbeq] at h; exact h
        exact tempoCheckW_spec cfg hf U C recCall both bo P0 V0 n (by omega) hrec_ok w (by omega) hbw

private theorem flipOwnCol19_testBit {cfg : C5Cfg} {H : Nat} (hcf : CfgFacts cfg H)
    (c : Fin 7) (h r : Nat) (hr : r < 19) :
    (flipOwnCol19 cfg c.val h).testBit (idx19 c.val r) =
      decide (h ≤ r ∧ r < if cfg.fixedH then cfg.cap - 1 else 17) := by
  unfold flipOwnCol19
  have h19 : ∀ j, 19 ≤ j → (rangeMask h (if cfg.fixedH then Nat.sub cfg.cap 1 else 17)).testBit j = false := by
    intro j hj
    rw [testBit_rangeMask]
    cases hfx : cfg.fixedH
    · simp [show ¬ (j < 17) by omega]
    · have hcap16 : cfg.cap ≤ 16 := by have := hcf.cap_le; simpa [hfx] using this
      simp only [↓reduceIte, decide_eq_false_iff_not]; change ¬ (h ≤ j ∧ j < cfg.cap - 1); omega
  rw [testBit_shift19_mul hr h19, ite_eq_left rfl, testBit_rangeMask]
  cases cfg.fixedH <;> rfl

/-- Column state invariant during `checkPlan5` / `tempoCheck` playout. -/
private inductive PlanColState (H : Nat) (cfg : C5Cfg) (B hf Ceff : Nat) (U : Fin 7 → Nat)
    (both bo P V : Nat) (b : Board) (c : Fin 7) : Prop
  | closed
      (hnb : both.testBit c.val = false) (hnbo : bo.testBit c.val = false)
      (hfull : (b c).length = H) (hcl : ClaimevenCol (colH hf c.val) (b c))
  | flippedEven
      (hnb : both.testBit c.val = false) (hnbo : bo.testBit c.val = false)
      (hodd : colH hf c.val % 2 = 1) (hgt : colH hf c.val < (b c).length)
      (hpar : ((b c).length - colH hf c.val) % 2 = 1)
      (hfl : ∃ k, colH hf c.val + 2 * k < (b c).length ∧ FlippedCol (colH hf c.val) k (b c))
      (hP : ∀ r, (b c).length ≤ r → r < H → r < cfg.boardH → (r - colH hf c.val) % 2 = 1 →
        P.testBit (idx19 c.val r) = true)
  | liveEven
      (hnb : both.testBit c.val = false) (hnbo : bo.testBit c.val = false)
      (hev : colH hf c.val % 2 = 0) (hge : colH hf c.val ≤ (b c).length)
      (hpar : ((b c).length - colH hf c.val) % 2 = 0)
      (hcl : ClaimevenCol (colH hf c.val) (b c))
      (hP : ∀ r, (b c).length ≤ r → r < H → r < cfg.boardH → (r - colH hf c.val) % 2 = 0 →
        P.testBit (idx19 c.val r) = true)
      (hV : (b c).length = colH hf c.val → colH hf c.val < cfg.boardH →
        V.testBit (idx19 c.val (colH hf c.val)) = true)
  | liveEvenPoison
      (hnb : both.testBit c.val = false) (hnbo : bo.testBit c.val = false)
      (hev : colH hf c.val % 2 = 0) (hge : colH hf c.val ≤ (b c).length)
      (hpar : ((b c).length - colH hf c.val) % 2 = 0)
      (hcl : ClaimevenCol (colH hf c.val) (b c))
      (py : Nat) (hpy_gt : colH hf c.val < py) (hpy_lt : py < cfg.lowH) (hpy_odd : py % 2 = 1)
      (hpy_rf : realFourLit (Nat.lor B (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c.val) py))) = true)
      (hlen_lt : (b c).length < py)
      (hP : ∀ r, (b c).length ≤ r → r < py → r < cfg.boardH → (r - colH hf c.val) % 2 = 0 →
        P.testBit (idx19 c.val r) = true)
      (hV : (b c).length = colH hf c.val → colH hf c.val < cfg.boardH →
        V.testBit (idx19 c.val (colH hf c.val)) = true)
  | liveOddBoth
      (hb : both.testBit c.val = true) (hnbo : bo.testBit c.val = false)
      (hodd : colH hf c.val % 2 = 1) (hge : colH hf c.val ≤ (b c).length)
      (hpar : ((b c).length - colH hf c.val) % 2 = 0)
      (hcl : ClaimevenCol (colH hf c.val) (b c))
      (hP : ∀ r, (b c).length ≤ r → r < H → r < cfg.boardH → (r - colH hf c.val) % 2 = 0 →
        (cfg.fixedH = true → r < cfg.cap - 1) → P.testBit (idx19 c.val r) = true)
      (hV : (b c).length = colH hf c.val → colH hf c.val < cfg.boardH →
        (cfg.fixedH = true → colH hf c.val < cfg.cap - 1) →
        V.testBit (idx19 c.val (colH hf c.val)) = true)
      (hU : U c = flipOwnCol19 cfg c.val (colH hf c.val))
  | liveOddPoison
      (hnb : both.testBit c.val = false)
      (hodd : colH hf c.val % 2 = 1) (hge : colH hf c.val ≤ (b c).length)
      (hpar : ((b c).length - colH hf c.val) % 2 = 0)
      (hcl : ClaimevenCol (colH hf c.val) (b c))
      (hU : bo.testBit c.val = true → U c = flipOwnCol19 cfg c.val (colH hf c.val))
      (py : Nat) (hpy_gt : colH hf c.val < py) (hpy_lt : py < cfg.lowH) (hpy_ev : py % 2 = 0)
      (hpy_rf : realFourLit (Nat.lor B (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c.val) py))) = true)
      (hlen_lt : (b c).length < py)
      (hP : ∀ r, (b c).length ≤ r → r < py → r < cfg.boardH → (r - colH hf c.val) % 2 = 0 →
        P.testBit (idx19 c.val r) = true)
      (hV : (b c).length = colH hf c.val → colH hf c.val < cfg.boardH →
        V.testBit (idx19 c.val (colH hf c.val)) = true)
  | mode1Active
      (hb : both.testBit c.val = true) (hnbo : bo.testBit c.val = false)
      (hev : colH hf c.val % 2 = 0) (hge : colH hf c.val ≤ (b c).length)
      (hpar : ((b c).length - colH hf c.val) % 2 = 0)
      (hcl : ClaimevenCol (colH hf c.val) (b c))
      (y : Nat) (hy_ge : colH hf c.val + 2 ≤ y) (hy_lt : y < cfg.lowH) (hy_ev : y % 2 = 0)
      (hy_rf : realFourLit (Nat.lor B (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c.val) y))) = true)
      (hlen_le : (b c).length ≤ y - 2)
      (hC2 : Ceff.testBit (idx19 c.val (y - 1)) = false)
      (hP_ev : ∀ r, colH hf c.val ≤ r → r < y - 1 → r % 2 = 0 → P.testBit (idx19 c.val r) = true)
      (hP_top : P.testBit (idx19 c.val (y - 1)) = true)
      (hV0 : V.testBit (idx19 c.val (colH hf c.val)) = true)
      (hV1 : y = colH hf c.val + 2 → V.testBit (idx19 c.val (colH hf c.val + 1)) = true)
      (hU : U c = Nat.shiftLeft (rangeMask (colH hf c.val) y) (Nat.mul 19 c.val))
  | mode1PoisonWait
      (hnb : both.testBit c.val = false) (hnbo : bo.testBit c.val = false)
      (hev : colH hf c.val % 2 = 0) (hge : colH hf c.val ≤ (b c).length)
      (hcl : ClaimevenCol (colH hf c.val) (b c))
      (y : Nat) (hy_ge : colH hf c.val + 2 ≤ y) (hy_lt : y < cfg.lowH) (hy_ev : y % 2 = 0)
      (hy_rf : realFourLit (Nat.lor B (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c.val) y))) = true)
      (hlen_eq : (b c).length = y - 1)
      (hC2 : Ceff.testBit (idx19 c.val (y - 1)) = false)
      (hP_top : P.testBit (idx19 c.val (y - 1)) = true)
      (hV0 : y = colH hf c.val + 2 → V.testBit (idx19 c.val (colH hf c.val)) = true)
      (hV1 : y = colH hf c.val + 2 → V.testBit (idx19 c.val (colH hf c.val + 1)) = true)
  | mode1Flipped
      (hnb : both.testBit c.val = false) (hnbo : bo.testBit c.val = false)
      (hev : colH hf c.val % 2 = 0) (hgt : colH hf c.val < (b c).length)
      (hpar : ((b c).length - colH hf c.val) % 2 = 1)
      (hfl : ∃ k, colH hf c.val + 2 * k < (b c).length ∧ FlippedCol (colH hf c.val) k (b c))
      (y : Nat) (hy_ge : colH hf c.val + 2 ≤ y) (hy_lt : y < cfg.lowH) (hy_ev : y % 2 = 0)
      (hy_rf : realFourLit (Nat.lor B (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c.val) y))) = true)
      (hlen_lt : (b c).length < y)
      (hP : ∀ r, colH hf c.val ≤ r → r < y → P.testBit (idx19 c.val r) = true)

private theorem PlanColState.mono {H : Nat} {cfg : C5Cfg} {B hf Ceff : Nat} {U : Fin 7 → Nat}
    {both bo P V P' V' both' bo' : Nat} {b b' : Board} {c : Fin 7}
    (hcol : b' c = b c)
    (hb_eq : both'.testBit c.val = both.testBit c.val)
    (hbo_eq : bo'.testBit c.val = bo.testBit c.val)
    (hP : ∀ q, P.testBit q = true → P'.testBit q = true)
    (hV : ∀ q, V.testBit q = true → V'.testBit q = true)
    (hs : PlanColState H cfg B hf Ceff U both bo P V b c) :
    PlanColState H cfg B hf Ceff U both' bo' P' V' b' c := by
  cases hs with
  | closed h1 h2 h3 h4 =>
      exact .closed (by rwa [hb_eq]) (by rwa [hbo_eq]) (by rwa [hcol]) (by rwa [hcol])
  | flippedEven h1 h2 h3 h4 h5 h6 h7 =>
      exact .flippedEven (by rwa [hb_eq]) (by rwa [hbo_eq]) h3 (by rwa [hcol]) (by rwa [hcol])
        (by rwa [hcol]) (fun r hr1 hr2 hr3 hr4 => hP _ (h7 r (by rwa [← hcol]) hr2 hr3 hr4))
  | liveEven h1 h2 h3 h4 h5 h6 h7 h8 =>
      exact .liveEven (by rwa [hb_eq]) (by rwa [hbo_eq]) h3 (by rwa [hcol]) (by rwa [hcol])
        (by rwa [hcol]) (fun r hr1 hr2 hr3 hr4 => hP _ (h7 r (by rwa [← hcol]) hr2 hr3 hr4))
        (fun hlen hlt => hV _ (h8 (by rwa [← hcol]) hlt))
  | liveEvenPoison h1 h2 h3 h4 h5 h6 py hp1 hp2 hp3 hp4 hp5 h7 h8 =>
      exact .liveEvenPoison (by rwa [hb_eq]) (by rwa [hbo_eq]) h3 (by rwa [hcol]) (by rwa [hcol])
        (by rwa [hcol]) py hp1 hp2 hp3 hp4 (by rwa [hcol])
        (fun r hr1 hr2 hr3 hr4 => hP _ (h7 r (by rwa [← hcol]) hr2 hr3 hr4))
        (fun hlen hlt => hV _ (h8 (by rwa [← hcol]) hlt))
  | liveOddBoth h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
      exact .liveOddBoth (by rwa [hb_eq]) (by rwa [hbo_eq]) h3 (by rwa [hcol]) (by rwa [hcol])
        (by rwa [hcol]) (fun r hr1 hr2 hr3 hr4 hr5 => hP _ (h7 r (by rwa [← hcol]) hr2 hr3 hr4 hr5))
        (fun hlen hlt hfx => hV _ (h8 (by rwa [← hcol]) hlt hfx)) h9
  | liveOddPoison h1 h2 h3 h4 h5 h6 py hp1 hp2 hp3 hp4 hp5 h7 h8 =>
      exact .liveOddPoison (by rwa [hb_eq]) h2 (by rwa [hcol]) (by rwa [hcol]) (by rwa [hcol])
        (fun hbo' => h6 (by rwa [← hbo_eq])) py hp1 hp2 hp3 hp4 (by rwa [hcol])
        (fun r hr1 hr2 hr3 hr4 => hP _ (h7 r (by rwa [← hcol]) hr2 hr3 hr4))
        (fun hlen hlt => hV _ (h8 (by rwa [← hcol]) hlt))
  | mode1Active h1 h2 h3 h4 h5 h6 y hy1 hy2 hy3 hy4 hy5 hC2 h7 h8 h9 h10 h11 =>
      exact .mode1Active (by rwa [hb_eq]) (by rwa [hbo_eq]) h3 (by rwa [hcol]) (by rwa [hcol])
        (by rwa [hcol]) y hy1 hy2 hy3 hy4 (by rwa [hcol]) hC2
        (fun r hr1 hr2 hr3 => hP _ (h7 r hr1 hr2 hr3)) (hP _ h8) (hV _ h9) (fun h => hV _ (h10 h)) h11
  | mode1PoisonWait h1 h2 h3 h4 h5 y hy1 hy2 hy3 hy4 hy5 hC2 h6 h7 h8 =>
      exact .mode1PoisonWait (by rwa [hb_eq]) (by rwa [hbo_eq]) h3 (by rwa [hcol]) (by rwa [hcol])
        y hy1 hy2 hy3 hy4 (by rwa [hcol]) hC2 (hP _ h6) (fun h => hV _ (h7 h)) (fun h => hV _ (h8 h))
  | mode1Flipped h1 h2 h3 h4 h5 h6 y hy1 hy2 hy3 hy4 hy5 h7 =>
      exact .mode1Flipped (by rwa [hb_eq]) (by rwa [hbo_eq]) h3 (by rwa [hcol]) (by rwa [hcol])
        (by rwa [hcol]) y hy1 hy2 hy3 hy4 (by rwa [hcol]) (fun r hr1 hr2 => hP _ (h7 r hr1 hr2))

private theorem PlanColState.height_ge {H : Nat} {cfg : C5Cfg} {B hf Ceff : Nat} {U : Fin 7 → Nat}
    {both bo P V : Nat} {b : Board} {c : Fin 7}
    (hcf : CfgFacts cfg H) (hcv : colValid5 cfg (colH hf c.val) (colF hf c.val) = true)
    (hs : PlanColState H cfg B hf Ceff U both bo P V b c) :
    colH hf c.val ≤ (b c).length := by
  cases hs with
  | closed _ _ hfull _ =>
      have := (colValid5_le_lowH hcf hcv).1
      have := hcf.lowH_le_H; omega
  | flippedEven _ _ _ hgt _ _ _ => omega
  | liveEven _ _ _ hge _ _ _ _ => exact hge
  | liveEvenPoison _ _ _ hge _ _ _ _ _ _ _ _ _ _ => exact hge
  | liveOddBoth _ _ _ hge _ _ _ _ _ => exact hge
  | liveOddPoison _ _ hge _ _ _ _ _ _ _ _ _ _ _ => exact hge
  | mode1Active _ _ _ hge _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact hge
  | mode1PoisonWait _ _ _ hge _ _ _ _ _ _ _ _ _ _ _ => exact hge
  | mode1Flipped _ _ _ hgt _ _ _ _ _ _ _ _ _ => omega

private theorem PlanColState.high_covered {H : Nat} {cfg : C5Cfg} {B hf Ceff : Nat} {U : Fin 7 → Nat}
    {both bo P V : Nat} {b : Board} {c : Fin 7}
    (hcf : CfgFacts cfg H) (hcv : colValid5 cfg (colH hf c.val) (colF hf c.val) = true)
    (hs : PlanColState H cfg B hf Ceff U both bo P V b c)
    (hfx : cfg.fixedH = false) (r : Nat) (hr14 : 14 ≤ r) (hw : stone (b c) r = some .white) :
    1 ≤ r ∧ stone (b c) (r - 1) = some .black := by
  have h13 : colH hf c.val ≤ 13 := (colValid5_le_lowH hcf hcv).2 hfx
  have hgt : colH hf c.val < r := by omega
  have hlow14 : cfg.lowH ≤ 14 := by
    have hcap12 : cfg.cap ≤ 12 := by have := hcf.cap_le; simpa [hfx] using this
    have hu := hcf.univ_ge hfx; omega
  cases hs with
  | closed _ _ _ hcl => exact claimeven_cell_covered hcl hgt hw
  | flippedEven _ _ _ _ _ hfl _ => obtain ⟨k, _, hfl'⟩ := hfl; exact flipped_cell_covered hfl' hgt hw
  | liveEven _ _ _ _ _ hcl _ _ => exact claimeven_cell_covered hcl hgt hw
  | liveEvenPoison _ _ _ _ _ hcl _ _ _ _ _ _ _ _ => exact claimeven_cell_covered hcl hgt hw
  | liveOddBoth _ _ _ _ _ hcl _ _ _ => exact claimeven_cell_covered hcl hgt hw
  | liveOddPoison _ _ _ _ hcl _ _ _ _ _ _ _ _ _ => exact claimeven_cell_covered hcl hgt hw
  | mode1Active _ _ _ _ _ hcl _ _ _ _ _ _ _ _ _ _ _ _ => exact claimeven_cell_covered hcl hgt hw
  | mode1PoisonWait _ _ _ _ hcl _ _ _ _ _ _ _ _ _ _ => exact claimeven_cell_covered hcl hgt hw
  | mode1Flipped _ _ _ _ _ hfl _ _ _ _ _ _ _ => obtain ⟨k, _, hfl'⟩ := hfl; exact flipped_cell_covered hfl' hgt hw

private theorem PlanColState.no_adj_white {H : Nat} {cfg : C5Cfg} {B hf Ceff : Nat} {U : Fin 7 → Nat}
    {both bo P V : Nat} {b : Board} {c : Fin 7}
    (hs : PlanColState H cfg B hf Ceff U both bo P V b c)
    (r : Nat) (hge : colH hf c.val ≤ r)
    (h1 : stone (b c) r = some .white) (h2 : stone (b c) (r + 1) = some .white) : False := by
  cases hs with
  | closed _ _ _ hcl => exact claimeven_no_adj_white hcl hge h1 h2
  | flippedEven _ _ _ _ _ hfl _ => obtain ⟨k, _, hfl'⟩ := hfl; exact flipped_no_adj_white hfl' hge h1 h2
  | liveEven _ _ _ _ _ hcl _ _ => exact claimeven_no_adj_white hcl hge h1 h2
  | liveEvenPoison _ _ _ _ _ hcl _ _ _ _ _ _ _ _ => exact claimeven_no_adj_white hcl hge h1 h2
  | liveOddBoth _ _ _ _ _ hcl _ _ _ => exact claimeven_no_adj_white hcl hge h1 h2
  | liveOddPoison _ _ _ _ hcl _ _ _ _ _ _ _ _ _ => exact claimeven_no_adj_white hcl hge h1 h2
  | mode1Active _ _ _ _ _ hcl _ _ _ _ _ _ _ _ _ _ _ _ => exact claimeven_no_adj_white hcl hge h1 h2
  | mode1PoisonWait _ _ _ _ hcl _ _ _ _ _ _ _ _ _ _ => exact claimeven_no_adj_white hcl hge h1 h2
  | mode1Flipped _ _ _ _ _ hfl _ _ _ _ _ _ _ => obtain ⟨k, _, hfl'⟩ := hfl; exact flipped_no_adj_white hfl' hge h1 h2

/-- Full board invariant maintained throughout `tempoCheck` playout. -/
private structure PlanInv (H : Nat) (cfg : C5Cfg) (B hf Ceff : Nat) (U : Fin 7 → Nat)
    (both bo P V : Nat) (anchor : Fin 7) (b : Board) : Prop where
  cf : CfgFacts cfg H
  Bocc : ∀ q, B.testBit q = true → (occMask hf).testBit q = true
  cv : ∀ c : Fin 7, colValid5 cfg (colH hf c.val) (colF hf c.val) = true
  Ceff_sub : ∀ q, Ceff.testBit q = true → (mkC cfg B hf).testBit q = true
  valid : Valid H b
  turn_white : toMove b = .white
  exact_below : ∀ (c : Fin 7) (r : Nat), r < colH hf c.val →
    (stone (b c) r = some .black ↔ B.testBit (idx19 c.val r) = true) ∧
    (stone (b c) r = some .white ↔ B.testBit (idx19 c.val r) = false)
  W_in_V : ∀ (c : Fin 7) (r : Nat), r < colH hf c.val → B.testBit (idx19 c.val r) = false →
    V.testBit (idx19 c.val r) = true
  can_false : canBitPar19 P V Ceff = false
  cov : CoverInv b (fun c r => r < cfg.boardH ∧ Ceff.testBit (idx19 c.val r) = true)
  white_in_P : ∀ (c : Fin 7) (r : Nat), r < cfg.boardH → stone (b c) r = some .white →
    P.testBit (idx19 c.val r) = true
  cols : ∀ c : Fin 7, PlanColState H cfg B hf Ceff U both bo P V b c
  anchor_ok :
    (both.testBit anchor.val = false ∧ bo.testBit anchor.val = false ∧ (b anchor).length % 2 = 1) ∨
    (both.testBit anchor.val = true ∧ colH hf anchor.val % 2 = 0)

private theorem PlanInv.anchor_lt {H : Nat} {cfg : C5Cfg} {B hf Ceff : Nat} {U : Fin 7 → Nat}
    {both bo P V : Nat} {anchor : Fin 7} {b : Board}
    (inv : PlanInv H cfg B hf Ceff U both bo P V anchor b) :
    (b anchor).length < H := by
  rcases inv.anchor_ok with ⟨_, _, hodd⟩ | ⟨hb, hev⟩
  · have := inv.valid anchor; have := inv.cf.H_even; omega
  · cases inv.cols anchor with
    | mode1Active _ _ _ _ _ _ y _ hy_lt _ _ hle _ _ _ _ _ _ =>
        have := inv.cf.lowH_le_H; omega
    | liveOddBoth _ _ hodd _ _ _ _ _ _ => omega
    | closed hnb _ _ _ => rw [hnb] at hb; cases hb
    | flippedEven hnb _ _ _ _ _ _ => rw [hnb] at hb; cases hb
    | liveEven hnb _ _ _ _ _ _ _ => rw [hnb] at hb; cases hb
    | liveEvenPoison hnb _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [hnb] at hb; cases hb
    | liveOddPoison hnb _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [hnb] at hb; cases hb
    | mode1PoisonWait hnb _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [hnb] at hb; cases hb
    | mode1Flipped hnb _ _ _ _ _ _ _ _ _ _ _ _ => rw [hnb] at hb; cases hb

/-- Helper: verify `¬ HasFour H (play b w .white) .white` during `tempoCheck` playout. -/
private theorem plan_white_move_no_win {H : Nat} {cfg : C5Cfg} {B hf Ceff : Nat} {U : Fin 7 → Nat}
    {both bo P V P' V' : Nat} {anchor : Fin 7} {b : Board}
    (inv : PlanInv H cfg B hf Ceff U both bo P V anchor b)
    (hnow : ¬ HasFour H b .white)
    (hnoblk : ¬ HasFour H b .black)
    (w : Fin 7) (hlw : Legal H b w)
    (hP_sub : ∀ q, P.testBit q = true → P'.testBit q = true)
    (_hV_sub : ∀ q, V.testBit q = true → V'.testBit q = true)
    (hcan' : canBitPar19 P' V' Ceff = false)
    (hPw : (b w).length < cfg.boardH → P'.testBit (idx19 w.val (b w).length) = true)
    (hVw : ∀ r, r + 3 = (b w).length →
      stone (play b w .white w) r = some .white →
      stone (play b w .white w) (r + 1) = some .white →
      stone (play b w .white w) (r + 2) = some .white →
      stone (play b w .white w) (r + 3) = some .white →
      V'.testBit (idx19 w.val r) = true ∧ V'.testBit (idx19 w.val (r + 1)) = true ∧
      V'.testBit (idx19 w.val (r + 2)) = true ∧ V'.testBit (idx19 w.val (r + 3)) = true)
    (htop_cov : (b w).length < cfg.boardH → Ceff.testBit (idx19 w.val (b w).length) = true →
      1 ≤ (b w).length ∧ stone (b w) ((b w).length - 1) = some .black)
    (hhigh_w : cfg.fixedH = false → ∀ r, 14 ≤ r → stone (play b w .white w) r = some .white →
      1 ≤ r ∧ stone (play b w .white w) (r - 1) = some .black) :
    ¬ HasFour H (play b w .white) .white := by
  have hnoblk' : ¬ HasFour H (play b w .white) .black :=
    fun h => hnoblk (hasFour_of_play_other (by decide) h)
  have hinv' : CoverInv (play b w .white) (fun c r => r < cfg.boardH ∧ Ceff.testBit (idx19 c.val r) = true) :=
    coverInv_play_white inv.cov (fun ⟨hr, hC⟩ => htop_cov hr hC)
  have hhigh' : cfg.fixedH = false → ∀ (c : Fin 7) (r : Nat), 14 ≤ r →
      stone (play b w .white c) r = some .white → 1 ≤ r ∧ stone (play b w .white c) (r - 1) = some .black := by
    intro hfx c r hr14 hst
    by_cases hcw : c = w
    · subst hcw; exact hhigh_w hfx r hr14 hst
    · rw [play_ne b w c .white hcw] at hst ⊢
      exact (inv.cols c).high_covered inv.cf (inv.cv c) hfx r hr14 hst
  have hP' : ∀ (c : Fin 7) (r : Nat), r < cfg.boardH → stone (play b w .white c) r = some .white →
      P'.testBit (idx19 c.val r) = true := by
    intro c r hr hst
    by_cases hcw : c = w
    · subst hcw
      rw [play_eq, stone_append] at hst
      by_cases hlt : r < (b c).length
      · rw [ite_eq_left hlt] at hst; exact hP_sub _ (inv.white_in_P c r hr hst)
      · rw [ite_eq_right hlt] at hst
        by_cases heq : r = (b c).length
        · subst heq; exact hPw hr
        · rw [ite_eq_right heq] at hst; cases hst
    · rw [play_ne b w c .white hcw] at hst
      exact hP_sub _ (inv.white_in_P c r hr hst)
  have hV' : ∀ (c : Fin 7) (r : Nat),
      stone (play b w .white c) r = some .white →
      stone (play b w .white c) (r + 1) = some .white →
      stone (play b w .white c) (r + 2) = some .white →
      stone (play b w .white c) (r + 3) = some .white →
      V'.testBit (idx19 c.val r) = true ∧ V'.testBit (idx19 c.val (r + 1)) = true ∧
      V'.testBit (idx19 c.val (r + 2)) = true ∧ V'.testBit (idx19 c.val (r + 3)) = true := by
    intro c r hs0 hs1 hs2 hs3
    have vert_in_b : (stone (b c) r = some .white ∧ stone (b c) (r + 1) = some .white ∧
        stone (b c) (r + 2) = some .white ∧ stone (b c) (r + 3) = some .white) → False := by
      intro ⟨b0, b1, b2, b3⟩
      apply hnow; left
      refine ⟨(c.val : Int), (r : Int), fun i => ?_⟩
      have hlen := inv.valid c
      have hlt3 := stone_bound _ _ _ b3
      cases i with | mk iv hiv =>
      match iv, hiv with
      | 0, _ =>
          have e1 : (c.val : Int) + (0 : Int) * 0 = (c.val : Int) := by omega
          have e2 : (r : Int) + (0 : Int) * 1 = (r : Int) := by omega
          change cellAtInt H b ((c.val : Int) + (0 : Int) * 0) ((r : Int) + (0 : Int) * 1) = some .white
          rw [e1, e2, cellAtInt_of_fin b c r (by omega)]; exact b0
      | 1, _ =>
          have e1 : (c.val : Int) + (1 : Int) * 0 = (c.val : Int) := by omega
          have e2 : (r : Int) + (1 : Int) * 1 = ((r + 1 : Nat) : Int) := by omega
          change cellAtInt H b ((c.val : Int) + (1 : Int) * 0) ((r : Int) + (1 : Int) * 1) = some .white
          rw [e1, e2, cellAtInt_of_fin b c (r + 1) (by omega)]; exact b1
      | 2, _ =>
          have e1 : (c.val : Int) + (2 : Int) * 0 = (c.val : Int) := by omega
          have e2 : (r : Int) + (2 : Int) * 1 = ((r + 2 : Nat) : Int) := by omega
          change cellAtInt H b ((c.val : Int) + (2 : Int) * 0) ((r : Int) + (2 : Int) * 1) = some .white
          rw [e1, e2, cellAtInt_of_fin b c (r + 2) (by omega)]; exact b2
      | 3, _ =>
          have e1 : (c.val : Int) + (3 : Int) * 0 = (c.val : Int) := by omega
          have e2 : (r : Int) + (3 : Int) * 1 = ((r + 3 : Nat) : Int) := by omega
          change cellAtInt H b ((c.val : Int) + (3 : Int) * 0) ((r : Int) + (3 : Int) * 1) = some .white
          rw [e1, e2, cellAtInt_of_fin b c (r + 3) (by omega)]; exact b3
    by_cases hcw : c = w
    · subst hcw
      have hbd := stone_bound _ _ _ hs3
      rw [play_eq, List.length_append, List.length_singleton] at hbd
      by_cases heq : r + 3 = (b c).length
      · exact hVw r heq hs0 hs1 hs2 hs3
      · exfalso
        have hlt3 : r + 3 < (b c).length := by omega
        rw [play_eq, stone_append, ite_eq_left (by omega)] at hs0 hs1 hs2 hs3
        exact vert_in_b ⟨hs0, hs1, hs2, hs3⟩
    · exfalso
      rw [play_ne b w c .white hcw] at hs0 hs1 hs2 hs3
      exact vert_in_b ⟨hs0, hs1, hs2, hs3⟩
  exact no_white_four_of_bitpar inv.cf hnoblk' hcan' hinv' hhigh' hP' hV'

/-- Helper: when White plays at `r = (b w).length` in a column with `ClaimevenCol` or `FlippedCol`,
    check the vertical 4-in-a-row condition `hVw` for `plan_white_move_no_win`. -/
private theorem plan_vert_of_prev_black {b : Board} {w : Fin 7} {V' : Nat} {r : Nat}
    (heq : r + 3 = (b w).length)
    (hblk : stone (b w) ((b w).length - 1) = some .black)
    (hs2 : stone (play b w .white w) (r + 2) = some .white) :
    V'.testBit (idx19 w.val r) = true ∧ V'.testBit (idx19 w.val (r + 1)) = true ∧
    V'.testBit (idx19 w.val (r + 2)) = true ∧ V'.testBit (idx19 w.val (r + 3)) = true := by
  exfalso
  rw [play_eq, stone_append, ite_eq_left (by omega)] at hs2
  have er : r + 2 = (b w).length - 1 := by omega
  rw [er, hblk] at hs2; cases hs2

private theorem plan_vert_at_h {H : Nat} {cfg : C5Cfg} {B hf Ceff : Nat} {U : Fin 7 → Nat}
    {both bo P V V' : Nat} {anchor : Fin 7} {b : Board}
    (inv : PlanInv H cfg B hf Ceff U both bo P V anchor b)
    (hV_sub : ∀ q, V.testBit q = true → V'.testBit q = true)
    (w : Fin 7) (hlen : (b w).length = colH hf w.val)
    (hVw_h : V'.testBit (idx19 w.val (colH hf w.val)) = true)
    (r : Nat) (heq : r + 3 = (b w).length)
    (hs0 : stone (play b w .white w) r = some .white)
    (hs1 : stone (play b w .white w) (r + 1) = some .white)
    (hs2 : stone (play b w .white w) (r + 2) = some .white) :
    V'.testBit (idx19 w.val r) = true ∧ V'.testBit (idx19 w.val (r + 1)) = true ∧
    V'.testBit (idx19 w.val (r + 2)) = true ∧ V'.testBit (idx19 w.val (r + 3)) = true := by
  have hb : ∀ r', r' < colH hf w.val → stone (play b w .white w) r' = some .white →
      V'.testBit (idx19 w.val r') = true := by
    intro r' hr' hst'
    rw [play_eq, stone_append, ite_eq_left (by omega)] at hst'
    exact hV_sub _ (inv.W_in_V w r' hr' ((inv.exact_below w r' hr').2.mp hst'))
  refine ⟨hb r (by omega) hs0, hb (r + 1) (by omega) hs1, hb (r + 2) (by omega) hs2, ?_⟩
  rw [heq, hlen]; exact hVw_h

private theorem plan_top_cov_at_h {H : Nat} {cfg : C5Cfg} {B hf Ceff : Nat} {U : Fin 7 → Nat}
    {both bo P V : Nat} {anchor : Fin 7} {b : Board}
    (inv : PlanInv H cfg B hf Ceff U both bo P V anchor b)
    (w : Fin 7) (hlen : (b w).length = colH hf w.val)
    (hr : (b w).length < cfg.boardH) (hC : Ceff.testBit (idx19 w.val (b w).length) = true) :
    1 ≤ (b w).length ∧ stone (b w) ((b w).length - 1) = some .black := by
  have hC' := inv.Ceff_sub _ hC
  rcases testBit_C_mask inv.cf inv.Bocc w (b w).length hr hC' with ⟨hr1, hlt, hB⟩ | hgt
  · exact ⟨hr1, (inv.exact_below w ((b w).length - 1) hlt).1.mpr hB⟩
  · omega

/-- Helper: strong-induction step when Black plays `(w, py)` and immediately forms a Black 4-in-a-row. -/
private theorem plan_black_poison_win {H : Nat} {cfg : C5Cfg} {B hf Ceff : Nat} {U : Fin 7 → Nat}
    {both bo P V : Nat} {anchor : Fin 7} {b : Board}
    (inv : PlanInv H cfg B hf Ceff U both bo P V anchor b)
    (w : Fin 7) (hlw : Legal H b w) (hnow1 : ¬ HasFour H (play b w .white) .white)
    {py : Nat} (hpy_lt : py < cfg.lowH) (hlen : (b w).length + 1 = py)
    (hrf : realFourLit (Nat.lor B (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 w.val) py))) = true) :
    Won H (play b w .white) := by
  let b1 := play b w .white
  have htm1 : toMove b1 = .black := by change toMove (play b w .white) = .black; rw [toMove_play, inv.turn_white]; rfl
  have hl1 : Legal H b1 w := by
    unfold Legal; change (play b w .white w).length < H
    rw [play_eq, List.length_append, List.length_singleton, hlen]
    exact Nat.lt_of_lt_of_le hpy_lt inv.cf.lowH_le_H
  refine won_step_black htm1 hnow1 hl1 (won_of_hasFour_black ?_ ?_)
  · refine realFour_B_plus_bit_hasFour inv.cf inv.Bocc inv.cv ?_ hpy_lt ?_ hrf
    · intro d r' hr' hB
      have hst := (inv.exact_below d r' hr').1.mpr hB
      have hge := (inv.cols d).height_ge inv.cf (inv.cv d)
      by_cases hdw : d = w
      · subst hdw
        rw [play_eq, play_eq, stone_append, ite_eq_left (by rw [List.length_append, List.length_singleton]; omega),
            stone_append, ite_eq_left (by omega)]
        exact hst
      · rw [play_ne b1 w d .black hdw]; dsimp only [b1]; rw [play_ne b w d .white hdw]; exact hst
    · rw [play_eq, stone_append]
      have hlen1 : (b1 w).length = py := by
        change (play b w .white w).length = py
        rw [play_eq, List.length_append, List.length_singleton]; exact hlen
      rw [hlen1, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
  · exact fun h => hnow1 (hasFour_of_play_other (by decide) h)

/-- Helper: totalStones bound `totalStones b ≤ 7 * H` from `Valid H b`. -/
private theorem totalStones_le {H : Nat} {b : Board} (hv : Valid H b) : totalStones b ≤ 7 * H := by
  have h0 := hv 0; have h1 := hv 1; have h2 := hv 2; have h3 := hv 3
  have h4 := hv 4; have h5 := hv 5; have h6 := hv 6
  unfold totalStones; omega

private theorem totalStones_lt_of_col {H : Nat} {b : Board} (hv : Valid H b)
    {c : Fin 7} (hlt : (b c).length < H) : totalStones b < 7 * H := by
  have h0 := hv 0; have h1 := hv 1; have h2 := hv 2; have h3 := hv 3
  have h4 := hv 4; have h5 := hv 5; have h6 := hv 6
  refine fin7_cases (P := fun c => (b c).length < H → totalStones b < 7 * H)
    (fun _ => by unfold totalStones; omega)
    (fun _ => by unfold totalStones; omega)
    (fun _ => by unfold totalStones; omega)
    (fun _ => by unfold totalStones; omega)
    (fun _ => by unfold totalStones; omega)
    (fun _ => by unfold totalStones; omega)
    (fun _ => by unfold totalStones; omega) c hlt

/-- **Master `tempoCheck` Soundness Theorem**:
    Given `tempoCheck ... fuel both bo P V = true` and `PlanInv ... b` and `¬ HasFour H b .white`,
    Black has a forced win `Won H b`! Proved by strong induction on `7 * H - totalStones b`. -/
private theorem tempoCheck_sound {H : Nat} {cfg : C5Cfg} {B hf Ceff : Nat} {U : Fin 7 → Nat}
    {anchor : Fin 7} :
    ∀ (rem : Nat), ∀ (fuel both bo P V : Nat) (b : Board),
      7 * H - totalStones b ≤ rem →
      tempoCheck cfg hf (U 0) (U 1) (U 2) (U 3) (U 4) (U 5) (U 6) Ceff fuel both bo P V = true →
      PlanInv H cfg B hf Ceff U both bo P V anchor b →
      ¬ HasFour H b .white → Won H b := by
  intro rem
  induction rem with
  | zero =>
      intro fuel both bo P V b hrem _ inv _
      have hlt := totalStones_lt_of_col inv.valid inv.anchor_lt
      omega
  | succ rem ih =>
      intro fuel both bo P V b hrem htc inv hnow
      by_cases hblk : HasFour H b .black
      · exact won_of_hasFour_black hblk hnow
      · have hnf : ¬ BoardFull H b := fun hfull => Nat.ne_of_lt inv.anchor_lt (hfull anchor)
        refine won_step_white inv.turn_white hnow hnf ?_
        intro w hlw
        let b1 := play b w .white
        have htm1 : toMove b1 = .black := by
          change toMove (play b w .white) = .black; rw [toMove_play, inv.turn_white]; rfl
        have hval1 : Valid H b1 := valid_play inv.valid hlw
        have htot1 : totalStones b1 = totalStones b + 1 := totalStones_play b w .white
        have htot_lt : totalStones b < 7 * H := totalStones_lt_of_col inv.valid inv.anchor_lt
        -- Helper to step by Black playing in column `f` and applying IH on `b2 = play b1 f .black`
        have step_reply : ∀ (f : Fin 7) (hlf : Legal H b1 f) (hnow1 : ¬ HasFour H b1 .white)
            (fuel' both' bo' P' V' : Nat),
            tempoCheck cfg hf (U 0) (U 1) (U 2) (U 3) (U 4) (U 5) (U 6) Ceff fuel' both' bo' P' V' = true →
            PlanInv H cfg B hf Ceff U both' bo' P' V' anchor (play b1 f .black) →
            Won H b1 := by
          intro f hlf hnow1 fuel' both' bo' P' V' htc' inv'
          refine won_step_black htm1 hnow1 hlf ?_
          have hnow2 : ¬ HasFour H (play b1 f .black) .white :=
            fun h => hnow1 (hasFour_of_play_other (by decide) h)
          have hrem2 : 7 * H - totalStones (play b1 f .black) ≤ rem := by
            rw [totalStones_play, htot1]; omega
          exact ih fuel' both' bo' P' V' (play b1 f .black) hrem2 htc' inv' hnow2
        -- Helper to rebuild PlanInv after same-column Claimeven/Flipped reply (w, b w + 1)
        have same_col_inv : ∀ (hlw1 : Legal H b1 w)
            (hcov1 : CoverInv b1 (fun c r => r < cfg.boardH ∧ Ceff.testBit (idx19 c.val r) = true))
            (hPw : (b w).length < cfg.boardH → P.testBit (idx19 w.val (b w).length) = true)
            (hcol_w2 : PlanColState H cfg B hf Ceff U both bo P V (play b1 w .black) w),
            PlanInv H cfg B hf Ceff U both bo P V anchor (play b1 w .black) := by
          intro hlw1 hcov1 hPw hcol_w2
          let b2 := play b1 w .black
          have hval2 : Valid H b2 := valid_play hval1 hlw1
          have htm2 : toMove b2 = .white := by
            change toMove (play b1 w .black) = .white; rw [toMove_play, htm1]; rfl
          have hex2 : ∀ (c : Fin 7) (r : Nat), r < colH hf c.val →
              (stone (b2 c) r = some .black ↔ B.testBit (idx19 c.val r) = true) ∧
              (stone (b2 c) r = some .white ↔ B.testBit (idx19 c.val r) = false) := by
            intro c r hr
            have hge := (inv.cols c).height_ge inv.cf (inv.cv c)
            by_cases hcw : c = w
            · subst hcw
              have hst_eq : stone (b2 c) r = stone (b c) r := by
                change stone (play (play b c .white) c .black c) r = stone (b c) r
                rw [play_eq, play_eq, stone_append,
                    ite_eq_left (by rw [List.length_append, List.length_singleton]; omega),
                    stone_append, ite_eq_left (by omega)]
              rw [hst_eq]; exact inv.exact_below c r hr
            · have hst_eq : stone (b2 c) r = stone (b c) r := by
                change stone (play (play b w .white) w .black c) r = stone (b c) r
                rw [play_ne _ w c .black hcw, play_ne b w c .white hcw]
              rw [hst_eq]; exact inv.exact_below c r hr
          have hwp2 : ∀ (c : Fin 7) (r : Nat), r < cfg.boardH → stone (b2 c) r = some .white →
              P.testBit (idx19 c.val r) = true := by
            intro c r hr hst
            by_cases hcw : c = w
            · subst hcw
              change stone (play (play b c .white) c .black c) r = some .white at hst
              rw [play_eq, play_eq] at hst
              have hst1 := stone_append_other (by decide) hst
              rw [stone_append] at hst1
              by_cases hlt : r < (b c).length
              · rw [ite_eq_left hlt] at hst1; exact inv.white_in_P c r hr hst1
              · rw [ite_eq_right hlt] at hst1
                by_cases heq : r = (b c).length
                · subst heq; exact hPw hr
                · rw [ite_eq_right heq] at hst1; cases hst1
            · change stone (play (play b w .white) w .black c) r = some .white at hst
              rw [play_ne _ w c .black hcw, play_ne b w c .white hcw] at hst
              exact inv.white_in_P c r hr hst
          have hanc2 : (both.testBit anchor.val = false ∧ bo.testBit anchor.val = false ∧ (b2 anchor).length % 2 = 1) ∨
                       (both.testBit anchor.val = true ∧ colH hf anchor.val % 2 = 0) := by
            rcases inv.anchor_ok with ⟨hb, hbo, hodd⟩ | hright
            · left
              refine ⟨hb, hbo, ?_⟩
              by_cases hwa : anchor = w
              · subst hwa
                have hlen2 : (b2 anchor).length = (b anchor).length + 2 := by
                  change (play (play b anchor .white) anchor .black anchor).length = (b anchor).length + 2
                  rw [play_eq, play_eq, List.length_append, List.length_append]; simp
                omega
              · have hlen2 : (b2 anchor).length = (b anchor).length := by
                  change (play (play b w .white) w .black anchor).length = (b anchor).length
                  rw [play_ne _ w anchor .black hwa, play_ne b w anchor .white hwa]
                omega
            · exact Or.inr hright
          refine ⟨inv.cf, inv.Bocc, inv.cv, inv.Ceff_sub, hval2, htm2, hex2, inv.W_in_V,
                  inv.can_false, coverInv_play_black hcov1, hwp2, ?_, hanc2⟩
          intro c
          by_cases hcw : c = w
          · subst hcw; exact hcol_w2
          · exact (inv.cols c).mono (by change play (play b w .white) w .black c = b c
                                        rw [play_ne _ w c .black hcw, play_ne b w c .white hcw])
              rfl rfl (fun _ h => h) (fun _ h => h)
        -- Helper: common Claimeven White-move check when ClaimevenCol holds and r < H
        have claimeven_no_win_same : ∀ (hge : colH hf w.val ≤ (b w).length)
            (hpar : ((b w).length - colH hf w.val) % 2 = 0)
            (hcl : ClaimevenCol (colH hf w.val) (b w))
            (P' V' : Nat)
            (hP_sub : ∀ q, P.testBit q = true → P'.testBit q = true)
            (hV_sub : ∀ q, V.testBit q = true → V'.testBit q = true)
            (hcan' : canBitPar19 P' V' Ceff = false)
            (hPw : (b w).length < cfg.boardH → P'.testBit (idx19 w.val (b w).length) = true)
            (hVw_h : (b w).length = colH hf w.val → V'.testBit (idx19 w.val (colH hf w.val)) = true),
            ¬ HasFour H b1 .white ∧
            CoverInv b1 (fun c r => r < cfg.boardH ∧ Ceff.testBit (idx19 c.val r) = true) := by
          intro hge hpar hcl P' V' hP_sub hV_sub hcan' hPw hVw_h
          have hcl1 : ClaimevenCol (colH hf w.val) (b1 w) := by
            change ClaimevenCol (colH hf w.val) (play b w .white w)
            rw [play_eq]; exact claimeven_play_white hcl hge hpar
          have htop : (b w).length < cfg.boardH → Ceff.testBit (idx19 w.val (b w).length) = true →
              1 ≤ (b w).length ∧ stone (b w) ((b w).length - 1) = some .black := by
            intro hr hC
            by_cases heq : (b w).length = colH hf w.val
            · exact plan_top_cov_at_h inv w heq hr hC
            · have hgt : colH hf w.val < (b w).length := by omega
              have hst1 : stone (b1 w) (b w).length = some .white := by
                change stone (play b w .white w) (b w).length = some .white
                rw [play_eq, stone_append, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
              obtain ⟨hr1, hblk'⟩ := claimeven_cell_covered hcl1 hgt hst1
              change stone (play b w .white w) ((b w).length - 1) = some .black at hblk'
              rw [play_eq, stone_append, ite_eq_left (by omega)] at hblk'
              exact ⟨hr1, hblk'⟩
          have hcov1 : CoverInv b1 (fun c r => r < cfg.boardH ∧ Ceff.testBit (idx19 c.val r) = true) :=
            coverInv_play_white inv.cov (fun ⟨hr, hC⟩ => htop hr hC)
          refine ⟨plan_white_move_no_win inv hnow hblk w hlw hP_sub hV_sub hcan' hPw ?_ htop
            (fun hfx r hr14 hst => claimeven_cell_covered hcl1
              (by have := (colValid5_le_lowH inv.cf (inv.cv w)).2 hfx; omega) hst), hcov1⟩
          intro r heq hs0 hs1 hs2 _
          by_cases hlen_eq : (b w).length = colH hf w.val
          · exact plan_vert_at_h inv hV_sub w hlen_eq (hVw_h hlen_eq) r heq hs0 hs1 hs2
          · have hgt : colH hf w.val < (b w).length := by omega
            have hst1 : stone (b1 w) (b w).length = some .white := by
              change stone (play b w .white w) (b w).length = some .white
              rw [play_eq, stone_append, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
            obtain ⟨_, hblk'⟩ := claimeven_cell_covered hcl1 hgt hst1
            change stone (play b w .white w) ((b w).length - 1) = some .black at hblk'
            rw [play_eq, stone_append, ite_eq_left (by omega)] at hblk'
            exact plan_vert_of_prev_black heq hblk' hs2
        -- Helper: tempo-exchange step when White exhausts w ∈ both and Black plays free move f
        have tempo_exchange :
            ∀ (hbw : both.testBit w.val = true)
              (hnow1 : ¬ HasFour H b1 .white)
              (hcov1 : CoverInv b1 (fun c r => r < cfg.boardH ∧ Ceff.testBit (idx19 c.val r) = true))
              (P' V' : Nat)
              (hP_def : P' = if cfg.fixedH && isOddN (colH hf w.val) then
                               Nat.lor P (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 w.val) (Nat.sub cfg.cap 1)))
                             else P)
              (hV_def : V' = if cfg.fixedH && isOddN (colH hf w.val) && Nat.beq (colH hf w.val) (Nat.sub cfg.cap 1) then
                               Nat.lor V (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 w.val) (Nat.sub cfg.cap 1)))
                             else V)
              (hPw : (b w).length < cfg.boardH → P'.testBit (idx19 w.val (b w).length) = true)
              (hw_anc_odd : w = anchor → (b w).length % 2 = 0)
              (hcol_w_next : ∀ (both' bo' P'' : Nat),
                both'.testBit w.val = false → bo'.testBit w.val = false →
                (∀ q, P'.testBit q = true → P''.testBit q = true) →
                PlanColState H cfg B hf Ceff U both' bo' P'' V' b1 w),
            Won H b1 := by
          intro hbw hnow1 hcov1 P' V' hP_def hV_def hPw hw_anc_odd hcol_w_next
          have hboth_ne : both ≠ 0 := by
            intro hz; rw [hz, Nat.zero_testBit] at hbw; cases hbw
          have hfuel_pos : ∃ fuel', fuel = fuel' + 1 := by
            cases fuel with
            | zero =>
                unfold tempoCheck at htc
                rw [Nat.beq_eq] at htc; exact absurd htc hboth_ne
            | succ fuel' => exact ⟨fuel', rfl⟩
          obtain ⟨fuel', hfuel_eq⟩ := hfuel_pos
          subst hfuel_eq
          unfold tempoCheck at htc
          have hbeq0 : Nat.beq both 0 = false := by
            cases hb : Nat.beq both 0
            · rfl
            · rw [Nat.beq_eq] at hb; exact absurd hb hboth_ne
          rw [hbeq0] at htc; simp only [Bool.false_eq_true, ↓reduceIte] at htc
          obtain ⟨hcan_w, htryF⟩ := tempoCheckW_spec cfg hf U Ceff
            (tempoCheck cfg hf (U 0) (U 1) (U 2) (U 3) (U 4) (U 5) (U 6) Ceff fuel')
            both bo P V 7 (Nat.le_refl 7) htc w w.isLt hbw
          rw [← hP_def, ← hV_def] at hcan_w htryF
          obtain ⟨f, _, hf_in, hflat_f, htc_f⟩ := tempoTryF_spec U Ceff
            (tempoCheck cfg hf (U 0) (U 1) (U 2) (U 3) (U 4) (U 5) (U 6) Ceff fuel')
            (Nat.sub both (Nat.shiftLeft 1 w.val)) bo P' V' 7 (Nat.le_refl 7) htryF
          let rest := Nat.sub both (Nat.shiftLeft 1 w.val)
          let both' := Nat.sub rest (Nat.land rest (Nat.shiftLeft 1 f.val))
          let bo' := Nat.sub bo (Nat.land bo (Nat.shiftLeft 1 f.val))
          let P'' := Nat.lor P' (U f)
          have hP_sub_P' : ∀ q, P.testBit q = true → P'.testBit q = true := by
            intro q hq; rw [hP_def]; split
            · rw [testBit_lor, hq]; rfl
            · exact hq
          have hV_sub_V' : ∀ q, V.testBit q = true → V'.testBit q = true := by
            intro q hq; rw [hV_def]; split
            · rw [testBit_lor, hq]; rfl
            · exact hq
          have hP'_sub_P'' : ∀ q, P'.testBit q = true → P''.testBit q = true := by
            intro q hq; dsimp only [P'']; rw [testBit_lor, hq]; rfl
          have hrest_bit : ∀ q, rest.testBit q = (both.testBit q && decide (q ≠ w.val)) := by
            intro q; dsimp only [rest]
            rw [testBit_sub_of_subset (fun j hj => by rw [testBit_pow2, decide_eq_true_eq] at hj; subst hj; exact hbw),
                testBit_pow2]
            by_cases hqw : q = w.val <;> simp [hqw]
          have hboth'_bit : ∀ q, both'.testBit q = (both.testBit q && decide (q ≠ w.val) && decide (q ≠ f.val)) := by
            intro q; dsimp only [both']
            rw [testBit_sub_land, hrest_bit, testBit_pow2]
            by_cases hqf : q = f.val <;> simp [hqf]
          have hbo'_bit : ∀ q, bo'.testBit q = (bo.testBit q && decide (q ≠ f.val)) := by
            intro q; dsimp only [bo']
            rw [testBit_sub_land, testBit_pow2]
            by_cases hqf : q = f.val <;> simp [hqf]
          have hfw : f ≠ w := by
            intro heq; subst heq
            rw [testBit_lor, hrest_bit] at hf_in
            simp only [ne_eq, not_true_eq_false, decide_false, Bool.and_false, Bool.false_or] at hf_in
            cases inv.cols f with
            | closed hnb _ _ _ => rw [hnb] at hbw; cases hbw
            | flippedEven hnb _ _ _ _ _ _ => rw [hnb] at hbw; cases hbw
            | liveEven hnb _ _ _ _ _ _ _ => rw [hnb] at hbw; cases hbw
            | liveEvenPoison hnb _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [hnb] at hbw; cases hbw
            | liveOddBoth _ hnbo _ _ _ _ _ _ _ => rw [hnbo] at hf_in; cases hf_in
            | liveOddPoison hnb _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [hnb] at hbw; cases hbw
            | mode1Active _ hnbo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [hnbo] at hf_in; cases hf_in
            | mode1PoisonWait hnb _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [hnb] at hbw; cases hbw
            | mode1Flipped hnb _ _ _ _ _ _ _ _ _ _ _ _ => rw [hnb] at hbw; cases hbw
          have hcan'' : canBitPar19 P'' V' Ceff = false :=
            canBitPar19_of_flat_and_can hcan_w hflat_f
          have hb1_f : b1 f = b f := play_ne b w f .white hfw
          have hw_not_bo : bo.testBit w.val = false := by
            cases inv.cols w with
            | liveOddBoth _ hnbo _ _ _ _ _ _ _ => exact hnbo
            | mode1Active _ hnbo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact hnbo
            | closed hnb _ _ _ => rw [hnb] at hbw; cases hbw
            | flippedEven hnb _ _ _ _ _ _ => rw [hnb] at hbw; cases hbw
            | liveEven hnb _ _ _ _ _ _ _ => rw [hnb] at hbw; cases hbw
            | liveEvenPoison hnb _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [hnb] at hbw; cases hbw
            | liveOddPoison hnb _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [hnb] at hbw; cases hbw
            | mode1PoisonWait hnb _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [hnb] at hbw; cases hbw
            | mode1Flipped hnb _ _ _ _ _ _ _ _ _ _ _ _ => rw [hnb] at hbw; cases hbw
          -- Prove f is legal, f transitions cleanly, and anchor_ok is preserved!
          have hf_cases : Legal H b1 f ∧
              PlanColState H cfg B hf Ceff U both' bo' P'' V' (play b1 f .black) f ∧
              ((both'.testBit anchor.val = false ∧ bo'.testBit anchor.val = false ∧
                (play b1 f .black anchor).length % 2 = 1) ∨
               (both'.testBit anchor.val = true ∧ colH hf anchor.val % 2 = 0)) := by
            have hanc_other : f ≠ anchor →
                ((both'.testBit anchor.val = false ∧ bo'.testBit anchor.val = false ∧
                  (play b1 f .black anchor).length % 2 = 1) ∨
                 (both'.testBit anchor.val = true ∧ colH hf anchor.val % 2 = 0)) := by
              intro hfa
              by_cases hwa : w = anchor
              · subst hwa
                left
                have hlen_a : (play b1 f .black w).length = (b w).length + 1 := by
                  change (play (play b w .white) f .black w).length = (b w).length + 1
                  rw [play_ne _ f w .black hfw.symm, play_eq, List.length_append, List.length_singleton]
                have hev_a := hw_anc_odd rfl
                exact ⟨by rw [hboth'_bit]; simp, by rw [hbo'_bit, hw_not_bo]; rfl, by omega⟩
              · have hlen_eq : (play b1 f .black anchor).length = (b anchor).length := by
                  change (play (play b w .white) f .black anchor).length = (b anchor).length
                  rw [play_ne _ f anchor .black (Ne.symm hfa), play_ne b w anchor .white (Ne.symm hwa)]
                have hne_w : anchor.val ≠ w.val := fun h => hwa (Fin.ext h).symm
                have hne_f : anchor.val ≠ f.val := fun h => hfa (Fin.ext h).symm
                rcases inv.anchor_ok with ⟨hb_a, hbo_a, hodd_a⟩ | ⟨hb_a, hev_a⟩
                · left; exact ⟨by rw [hboth'_bit, hb_a]; rfl, by rw [hbo'_bit, hbo_a]; rfl, by omega⟩
                · right; exact ⟨by rw [hboth'_bit, hb_a]; simp [hne_w, hne_f], hev_a⟩
            cases inv.cols f with
            | closed hnb hnbo _ _ =>
                rw [testBit_lor, hrest_bit, hnb, hnbo] at hf_in; simp at hf_in
            | flippedEven hnb hnbo _ _ _ _ _ =>
                rw [testBit_lor, hrest_bit, hnb, hnbo] at hf_in; simp at hf_in
            | liveEven hnb hnbo _ _ _ _ _ _ =>
                rw [testBit_lor, hrest_bit, hnb, hnbo] at hf_in; simp at hf_in
            | liveEvenPoison hnb hnbo _ _ _ _ _ _ _ _ _ _ _ _ =>
                rw [testBit_lor, hrest_bit, hnb, hnbo] at hf_in; simp at hf_in
            | mode1PoisonWait hnb hnbo _ _ _ _ _ _ _ _ _ _ _ _ _ =>
                rw [testBit_lor, hrest_bit, hnb, hnbo] at hf_in; simp at hf_in
            | mode1Flipped hnb hnbo _ _ _ _ _ _ _ _ _ _ _ =>
                rw [testBit_lor, hrest_bit, hnb, hnbo] at hf_in; simp at hf_in
            | liveOddBoth hb_f _ hodd_f hge_f hpar_f hcl_f _ _ hU_f =>
                have hfa : f ≠ anchor := by
                  intro heq; subst heq
                  rcases inv.anchor_ok with ⟨hnb_a, _, _⟩ | ⟨_, hev_a⟩
                  · rw [hnb_a] at hb_f; cases hb_f
                  · omega
                have hlen_odd : (b f).length % 2 = 1 := by omega
                have hH_ev := inv.cf.H_even
                have hvf := inv.valid f
                have hleg_f : Legal H b1 f := by unfold Legal; rw [hb1_f]; omega
                have hlen2 : (play b1 f .black f).length = (b f).length + 1 := by
                  rw [play_eq, hb1_f, List.length_append, List.length_singleton]
                refine ⟨hleg_f, ?_, hanc_other hfa⟩
                refine .flippedEven (by rw [hboth'_bit]; simp) (by rw [hbo'_bit]; simp) hodd_f
                  (by omega) (by omega)
                  ⟨((b f).length - colH hf f.val) / 2, by omega, by
                    rw [play_eq, hb1_f]; exact claimeven_flip_black hcl_f hge_f hpar_f⟩ ?_
                intro r hr1 hr2 hr3 hr4
                have hr19 : r < 19 := Nat.lt_of_lt_of_le hr3 (Nat.le_trans inv.cf.boardH_le17 (by decide))
                dsimp only [P'']; rw [testBit_lor, Bool.or_eq_true]; right
                rw [hU_f, flipOwnCol19_testBit inv.cf f _ r hr19, decide_eq_true_eq]
                refine ⟨by omega, ?_⟩
                cases hfx : cfg.fixedH
                · have hu := inv.cf.univ_ge hfx; simp only [Bool.false_eq_true, ↓reduceIte]; omega
                · simp only [↓reduceIte]
                  have hfe := inv.cf.fixed_eq hfx
                  have hcap_ev := inv.cf.cap_even
                  have hr_ev : r % 2 = 0 := by omega
                  omega
            | liveOddPoison hnb_f hodd_f hge_f hpar_f hcl_f hU_f _ _ _ _ _ _ _ _ =>
                have hbo_f : bo.testBit f.val = true := by
                  rw [testBit_lor, hrest_bit, hnb_f] at hf_in; simpa using hf_in
                have hfa : f ≠ anchor := by
                  intro heq; subst heq
                  rcases inv.anchor_ok with ⟨_, hbo_a, _⟩ | ⟨hb_a, _⟩
                  · rw [hbo_a] at hbo_f; cases hbo_f
                  · rw [hb_a] at hnb_f; cases hnb_f
                have hlen_odd : (b f).length % 2 = 1 := by omega
                have hH_ev := inv.cf.H_even
                have hvf := inv.valid f
                have hleg_f : Legal H b1 f := by unfold Legal; rw [hb1_f]; omega
                have hlen2 : (play b1 f .black f).length = (b f).length + 1 := by
                  rw [play_eq, hb1_f, List.length_append, List.length_singleton]
                refine ⟨hleg_f, ?_, hanc_other hfa⟩
                refine .flippedEven (by rw [hboth'_bit]; simp) (by rw [hbo'_bit]; simp) hodd_f
                  (by omega) (by omega)
                  ⟨((b f).length - colH hf f.val) / 2, by omega, by
                    rw [play_eq, hb1_f]; exact claimeven_flip_black hcl_f hge_f hpar_f⟩ ?_
                intro r hr1 hr2 hr3 hr4
                have hr19 : r < 19 := Nat.lt_of_lt_of_le hr3 (Nat.le_trans inv.cf.boardH_le17 (by decide))
                dsimp only [P'']; rw [testBit_lor, Bool.or_eq_true]; right
                rw [hU_f hbo_f, flipOwnCol19_testBit inv.cf f _ r hr19, decide_eq_true_eq]
                refine ⟨by omega, ?_⟩
                cases hfx : cfg.fixedH
                · have hu := inv.cf.univ_ge hfx; simp only [Bool.false_eq_true, ↓reduceIte]; omega
                · simp only [↓reduceIte]
                  have hfe := inv.cf.fixed_eq hfx
                  have hcap_ev := inv.cf.cap_even
                  have hr_ev : r % 2 = 0 := by omega
                  omega
            | mode1Active _ _ hev_f hge_f hpar_f hcl_f y hy1 hy2 hy3 hy4 hle_f _ _ _ _ _ hU_f =>
                have hleg_f : Legal H b1 f := by
                  unfold Legal; rw [hb1_f]; have := inv.cf.lowH_le_H; omega
                have hlen2 : (play b1 f .black f).length = (b f).length + 1 := by
                  rw [play_eq, hb1_f, List.length_append, List.length_singleton]
                refine ⟨hleg_f, ?_, ?_⟩
                · refine .mode1Flipped (by rw [hboth'_bit]; simp) (by rw [hbo'_bit]; simp) hev_f
                    (by omega) (by omega)
                    ⟨((b f).length - colH hf f.val) / 2, by omega, by
                      rw [play_eq, hb1_f]; exact claimeven_flip_black hcl_f hge_f hpar_f⟩
                    y hy1 hy2 hy3 hy4 (by omega) ?_
                  intro r hr1 hr2
                  have hr19 : r < 19 := by
                    have := inv.cf.lowH_le_boardH; have := inv.cf.boardH_le17; omega
                  dsimp only [P'']; rw [testBit_lor, Bool.or_eq_true]; right
                  rw [hU_f]
                  have h19 : ∀ j, 19 ≤ j → (rangeMask (colH hf f.val) y).testBit j = false := by
                    intro j hj; rw [testBit_rangeMask]
                    have := inv.cf.lowH_le_boardH; have := inv.cf.boardH_le17
                    simp [show ¬ (j < y) by omega]
                  rw [testBit_shift19_mul hr19 h19, ite_eq_left rfl, testBit_rangeMask, decide_eq_true_eq]
                  exact ⟨hr1, hr2⟩
                · by_cases hfa : f = anchor
                  · subst hfa
                    left
                    exact ⟨by rw [hboth'_bit]; simp, by rw [hbo'_bit]; simp, by omega⟩
                  · exact hanc_other hfa
          obtain ⟨hleg_f, hcol_f2, hanc2⟩ := hf_cases
          let b2 := play b1 f .black
          refine step_reply f hleg_f hnow1 fuel' both' bo' P'' V' htc_f ?_
          have hval2 : Valid H b2 := valid_play hval1 hleg_f
          have htm2 : toMove b2 = .white := by
            change toMove (play b1 f .black) = .white; rw [toMove_play, htm1]; rfl
          have hex2 : ∀ (c : Fin 7) (r : Nat), r < colH hf c.val →
              (stone (b2 c) r = some .black ↔ B.testBit (idx19 c.val r) = true) ∧
              (stone (b2 c) r = some .white ↔ B.testBit (idx19 c.val r) = false) := by
            intro c r hr
            have hge := (inv.cols c).height_ge inv.cf (inv.cv c)
            have hst_eq : stone (b2 c) r = stone (b c) r := by
              change stone (play (play b w .white) f .black c) r = stone (b c) r
              by_cases hcf' : c = f
              · subst hcf'
                rw [play_eq, play_ne b w c .white hfw, stone_append, ite_eq_left (by omega)]
              · rw [play_ne _ f c .black hcf']
                by_cases hcw : c = w
                · subst hcw; rw [play_eq, stone_append, ite_eq_left (by omega)]
                · rw [play_ne b w c .white hcw]
            rw [hst_eq]; exact inv.exact_below c r hr
          have hwp2 : ∀ (c : Fin 7) (r : Nat), r < cfg.boardH → stone (b2 c) r = some .white →
              P''.testBit (idx19 c.val r) = true := by
            intro c r hr hst
            change stone (play b1 f .black c) r = some .white at hst
            have hst1 : stone (b1 c) r = some .white := by
              by_cases hcf' : c = f
              · subst hcf'; rw [play_eq] at hst; exact stone_append_other (by decide) hst
              · rwa [play_ne b1 f c .black hcf'] at hst
            by_cases hcw : c = w
            · subst hcw
              change stone (play b c .white c) r = some .white at hst1
              rw [play_eq, stone_append] at hst1
              by_cases hlt : r < (b c).length
              · rw [ite_eq_left hlt] at hst1; exact hP'_sub_P'' _ (hP_sub_P' _ (inv.white_in_P c r hr hst1))
              · rw [ite_eq_right hlt] at hst1
                by_cases heq : r = (b c).length
                · subst heq; exact hP'_sub_P'' _ (hPw hr)
                · rw [ite_eq_right heq] at hst1; cases hst1
            · change stone (play b w .white c) r = some .white at hst1
              rw [play_ne b w c .white hcw] at hst1
              exact hP'_sub_P'' _ (hP_sub_P' _ (inv.white_in_P c r hr hst1))
          refine ⟨inv.cf, inv.Bocc, inv.cv, inv.Ceff_sub, hval2, htm2, hex2,
                  fun c r hr hB => hV_sub_V' _ (inv.W_in_V c r hr hB),
                  hcan'', coverInv_play_black hcov1, hwp2, ?_, hanc2⟩
          intro c
          by_cases hcf' : c = f
          · subst hcf'; exact hcol_f2
          · by_cases hcw : c = w
            · subst hcw
              have hb2w : b2 c = b1 c := play_ne b1 f c .black hcf'
              exact (hcol_w_next both' bo' P'' (by rw [hboth'_bit]; simp)
                (by rw [hbo'_bit, hw_not_bo]; rfl) hP'_sub_P'').mono hb2w rfl rfl (fun _ h => h) (fun _ h => h)
            · have hb2c : b2 c = b c := by
                change play (play b w .white) f .black c = b c
                rw [play_ne _ f c .black hcf', play_ne b w c .white hcw]
              have hne_w : c.val ≠ w.val := fun h => hcw (Fin.ext h)
              have hne_f : c.val ≠ f.val := fun h => hcf' (Fin.ext h)
              exact (inv.cols c).mono hb2c (by rw [hboth'_bit]; simp [hne_w, hne_f])
                (by rw [hbo'_bit]; simp [hne_f])
                (fun q hq => hP'_sub_P'' q (hP_sub_P' q hq)) hV_sub_V'
        -- Now dispatch on all 9 cases of `inv.cols w`!
        cases inv.cols w with
        | closed _ _ hfull _ =>
            unfold Legal at hlw; omega
        | flippedEven hnb hnbo hodd hgt hpar hfl hPw =>
            obtain ⟨k, hk, hfl'⟩ := hfl
            have hfl1 : FlippedCol (colH hf w.val) k (b1 w) := by
              change FlippedCol (colH hf w.val) k (play b w .white w)
              rw [play_eq]; exact flipped_play_white hfl' hk hpar
            have hprev_blk : stone (b w) ((b w).length - 1) = some .black := by
              have hst1 : stone (b1 w) (b w).length = some .white := by
                change stone (play b w .white w) (b w).length = some .white
                rw [play_eq, stone_append, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
              obtain ⟨_, hblk'⟩ := flipped_cell_covered hfl1 hgt hst1
              change stone (play b w .white w) ((b w).length - 1) = some .black at hblk'
              rwa [play_eq, stone_append, ite_eq_left (by omega)] at hblk'
            have hnow1 : ¬ HasFour H b1 .white :=
              plan_white_move_no_win inv hnow hblk w hlw (fun _ h => h) (fun _ h => h) inv.can_false
                (fun hr => hPw _ (Nat.le_refl _) hlw hr hpar)
                (fun r heq _ _ hs2 _ => plan_vert_of_prev_black heq hprev_blk hs2)
                (fun _ _ => ⟨by omega, hprev_blk⟩)
                (fun hfx r hr14 hst => flipped_cell_covered hfl1
                  (by have := (colValid5_le_lowH inv.cf (inv.cv w)).2 hfx; omega) hst)
            have hcov1 : CoverInv b1 (fun c r => r < cfg.boardH ∧ Ceff.testBit (idx19 c.val r) = true) :=
              coverInv_play_white inv.cov (fun _ => ⟨by omega, hprev_blk⟩)
            have hH_ev := inv.cf.H_even
            have hlen_ev : (b w).length % 2 = 0 := by omega
            have hlw1 : Legal H b1 w := by
              unfold Legal; change (play b w .white w).length < H
              rw [play_eq, List.length_append, List.length_singleton]; unfold Legal at hlw; omega
            have hlen2 : (play b1 w .black w).length = (b w).length + 2 := by
              change (play (play b w .white) w .black w).length = (b w).length + 2
              rw [play_eq, play_eq, List.length_append, List.length_append]; simp
            have hfl2 : FlippedCol (colH hf w.val) k (play b1 w .black w) := by
              rw [play_eq]
              exact flipped_play_black hfl1 (by change colH hf w.val + 2 * k < (play b w .white w).length
                                                rw [play_eq, List.length_append, List.length_singleton]; omega)
                (by change ((play b w .white w).length - colH hf w.val) % 2 = 0
                    rw [play_eq, List.length_append, List.length_singleton]; omega)
            exact step_reply w hlw1 hnow1 fuel both bo P V htc
              (same_col_inv hlw1 hcov1 (fun hr => hPw _ (Nat.le_refl _) hlw hr hpar)
                (.flippedEven hnb hnbo hodd (by omega) (by omega) ⟨k, by omega, hfl2⟩
                  (fun r hr1 hr2 hr3 hr4 => hPw r (by omega) hr2 hr3 hr4)))
        | liveEven hnb hnbo hev hge hpar hcl hPw hVw =>
            have hH_ev := inv.cf.H_even
            have hlen_ev : (b w).length % 2 = 0 := by omega
            have hlw1 : Legal H b1 w := by
              unfold Legal; change (play b w .white w).length < H
              rw [play_eq, List.length_append, List.length_singleton]; unfold Legal at hlw; omega
            have hbh_lt : (b w).length = colH hf w.val → colH hf w.val < cfg.boardH := by
              intro heq; cases hfx : cfg.fixedH
              · have := (colValid5_le_lowH inv.cf (inv.cv w)).2 hfx
                have := inv.cf.univ_ge hfx; omega
              · have := inv.cf.fixed_eq hfx; unfold Legal at hlw; omega
            obtain ⟨hnow1, hcov1⟩ := claimeven_no_win_same hge hpar hcl P V (fun _ h => h) (fun _ h => h)
              inv.can_false (fun hr => hPw _ (Nat.le_refl _) hlw hr hpar) (fun heq => hVw heq (hbh_lt heq))
            have hlen2 : (play b1 w .black w).length = (b w).length + 2 := by
              change (play (play b w .white) w .black w).length = (b w).length + 2
              rw [play_eq, play_eq, List.length_append, List.length_append]; simp
            have hcl2 : ClaimevenCol (colH hf w.val) (play b1 w .black w) := by
              rw [play_eq]
              exact claimeven_play_black (by dsimp only [b1]; rw [play_eq]; exact claimeven_play_white hcl hge hpar)
                (by change colH hf w.val ≤ (play b w .white w).length
                    rw [play_eq, List.length_append, List.length_singleton]; omega)
                (by change ((play b w .white w).length - colH hf w.val) % 2 = 1
                    rw [play_eq, List.length_append, List.length_singleton]; omega)
            exact step_reply w hlw1 hnow1 fuel both bo P V htc
              (same_col_inv hlw1 hcov1 (fun hr => hPw _ (Nat.le_refl _) hlw hr hpar)
                (.liveEven hnb hnbo hev (by omega) (by omega) hcl2
                  (fun r hr1 hr2 hr3 hr4 => hPw r (by omega) hr2 hr3 hr4)
                  (fun h => by omega)))
        | liveEvenPoison hnb hnbo hev hge hpar hcl py hp1 hp2 hp3 hp4 hp5 hPw hVw =>
            have hbh_lt : (b w).length = colH hf w.val → colH hf w.val < cfg.boardH := by
              intro _; have := inv.cf.lowH_le_boardH; omega
            obtain ⟨hnow1, hcov1⟩ := claimeven_no_win_same hge hpar hcl P V (fun _ h => h) (fun _ h => h)
              inv.can_false (fun hr => hPw _ (Nat.le_refl _) hp5 hr hpar) (fun heq => hVw heq (hbh_lt heq))
            by_cases hhit : (b w).length + 1 = py
            · exact plan_black_poison_win inv w hlw hnow1 hp2 hhit hp4
            · have hlen_ev : (b w).length % 2 = 0 := by omega
              have hlw1 : Legal H b1 w := by
                unfold Legal; change (play b w .white w).length < H
                rw [play_eq, List.length_append, List.length_singleton]
                have := inv.cf.lowH_le_H; omega
              have hlen2 : (play b1 w .black w).length = (b w).length + 2 := by
                change (play (play b w .white) w .black w).length = (b w).length + 2
                rw [play_eq, play_eq, List.length_append, List.length_append]; simp
              have hcl2 : ClaimevenCol (colH hf w.val) (play b1 w .black w) := by
                rw [play_eq]
                exact claimeven_play_black (by dsimp only [b1]; rw [play_eq]; exact claimeven_play_white hcl hge hpar)
                  (by change colH hf w.val ≤ (play b w .white w).length
                      rw [play_eq, List.length_append, List.length_singleton]; omega)
                  (by change ((play b w .white w).length - colH hf w.val) % 2 = 1
                      rw [play_eq, List.length_append, List.length_singleton]; omega)
              exact step_reply w hlw1 hnow1 fuel both bo P V htc
                (same_col_inv hlw1 hcov1 (fun hr => hPw _ (Nat.le_refl _) hp5 hr hpar)
                  (.liveEvenPoison hnb hnbo hev (by omega) (by omega) hcl2 py hp1 hp2 hp3 hp4 (by omega)
                    (fun r hr1 hr2 hr3 hr4 => hPw r (by omega) hr2 hr3 hr4) (fun h => by omega)))
        | liveOddPoison hnb hodd hge hpar hcl hU py hp1 hp2 hp3 hp4 hp5 hPw hVw =>
            have hbh_lt : (b w).length = colH hf w.val → colH hf w.val < cfg.boardH := by
              intro _; have := inv.cf.lowH_le_boardH; omega
            obtain ⟨hnow1, hcov1⟩ := claimeven_no_win_same hge hpar hcl P V (fun _ h => h) (fun _ h => h)
              inv.can_false (fun hr => hPw _ (Nat.le_refl _) hp5 hr hpar) (fun heq => hVw heq (hbh_lt heq))
            by_cases hhit : (b w).length + 1 = py
            · exact plan_black_poison_win inv w hlw hnow1 hp2 hhit hp4
            · have hlen_odd : (b w).length % 2 = 1 := by omega
              have hlw1 : Legal H b1 w := by
                unfold Legal; change (play b w .white w).length < H
                rw [play_eq, List.length_append, List.length_singleton]
                have := inv.cf.lowH_le_H; omega
              have hlen2 : (play b1 w .black w).length = (b w).length + 2 := by
                change (play (play b w .white) w .black w).length = (b w).length + 2
                rw [play_eq, play_eq, List.length_append, List.length_append]; simp
              have hcl2 : ClaimevenCol (colH hf w.val) (play b1 w .black w) := by
                rw [play_eq]
                exact claimeven_play_black (by dsimp only [b1]; rw [play_eq]; exact claimeven_play_white hcl hge hpar)
                  (by change colH hf w.val ≤ (play b w .white w).length
                      rw [play_eq, List.length_append, List.length_singleton]; omega)
                  (by change ((play b w .white w).length - colH hf w.val) % 2 = 1
                      rw [play_eq, List.length_append, List.length_singleton]; omega)
              exact step_reply w hlw1 hnow1 fuel both bo P V htc
                (same_col_inv hlw1 hcov1 (fun hr => hPw _ (Nat.le_refl _) hp5 hr hpar)
                  (.liveOddPoison hnb hodd (by omega) (by omega) hcl2 hU py hp1 hp2 hp3 hp4 (by omega)
                    (fun r hr1 hr2 hr3 hr4 => hPw r (by omega) hr2 hr3 hr4) (fun h => by omega)))
        | liveOddBoth hbw hnbo hodd hge hpar hcl hPw hVw hU =>
            by_cases htop : (b w).length + 1 = H
            · -- White exhausts odd column w (plays row H - 1): tempo exchange!
              let P' := if cfg.fixedH && isOddN (colH hf w.val) then
                          Nat.lor P (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 w.val) (Nat.sub cfg.cap 1)))
                        else P
              let V' := if cfg.fixedH && isOddN (colH hf w.val) && Nat.beq (colH hf w.val) (Nat.sub cfg.cap 1) then
                          Nat.lor V (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 w.val) (Nat.sub cfg.cap 1)))
                        else V
              have hP_sub : ∀ q, P.testBit q = true → P'.testBit q = true := by
                intro q hq; dsimp only [P']; split
                · rw [testBit_lor, hq]; rfl
                · exact hq
              have hV_sub : ∀ q, V.testBit q = true → V'.testBit q = true := by
                intro q hq; dsimp only [V']; split
                · rw [testBit_lor, hq]; rfl
                · exact hq
              have hcan_w : canBitPar19 P' V' Ceff = false := by
                have hboth_ne : both ≠ 0 := by intro hz; rw [hz, Nat.zero_testBit] at hbw; cases hbw
                cases fuel with
                | zero => unfold tempoCheck at htc; rw [Nat.beq_eq] at htc; exact absurd htc hboth_ne
                | succ fuel' =>
                    unfold tempoCheck at htc
                    have hbeq0 : Nat.beq both 0 = false := by
                      cases hb : Nat.beq both 0
                      · rfl
                      · rw [Nat.beq_eq] at hb; exact absurd hb hboth_ne
                    rw [hbeq0] at htc; simp only [Bool.false_eq_true, ↓reduceIte] at htc
                    exact (tempoCheckW_spec cfg hf U Ceff
                      (tempoCheck cfg hf (U 0) (U 1) (U 2) (U 3) (U 4) (U 5) (U 6) Ceff fuel')
                      both bo P V 7 (Nat.le_refl 7) htc w w.isLt hbw).1
              have hPw' : (b w).length < cfg.boardH → P'.testBit (idx19 w.val (b w).length) = true := by
                intro hr
                cases hfx : cfg.fixedH
                · exact hP_sub _ (hPw _ (Nat.le_refl _) hlw hr hpar (fun h => by rw [hfx] at h; cases h))
                · have hfe := inv.cf.fixed_eq hfx
                  have hcond : (cfg.fixedH && isOddN (colH hf w.val)) = true := by
                    rw [hfx, isOddN_eq_mod, decide_eq_true hodd]; rfl
                  dsimp only [P']; rw [ite_eq_left hcond, testBit_lor, Bool.or_eq_true]; right
                  rw [testBit_pow2]; exact decide_eq_true (by unfold idx19; change 19 * w.val + (b w).length = 19 * w.val + (cfg.cap - 1); omega)
              have hVw' : (b w).length = colH hf w.val → V'.testBit (idx19 w.val (colH hf w.val)) = true := by
                intro heq
                cases hfx : cfg.fixedH
                · have h13 := (colValid5_le_lowH inv.cf (inv.cv w)).2 hfx
                  have hu := inv.cf.univ_ge hfx
                  have hcap6 := inv.cf.cap_ge6
                  exact hV_sub _ (hVw heq (by omega) (fun h => by rw [hfx] at h; cases h))
                · have hfe := inv.cf.fixed_eq hfx
                  have hheq : colH hf w.val = cfg.cap - 1 := by omega
                  have hcond : (cfg.fixedH && isOddN (colH hf w.val) && Nat.beq (colH hf w.val) (Nat.sub cfg.cap 1)) = true := by
                    rw [hfx, isOddN_eq_mod, decide_eq_true hodd, hheq]; simp
                  dsimp only [V']; rw [ite_eq_left hcond, testBit_lor, Bool.or_eq_true]; right
                  rw [testBit_pow2]; exact decide_eq_true (by unfold idx19; rw [hheq]; rfl)
              obtain ⟨hnow1, hcov1⟩ := claimeven_no_win_same hge hpar hcl P' V' hP_sub hV_sub hcan_w hPw' hVw'
              have hwa_imp : w = anchor → (b w).length % 2 = 0 := by
                intro heq; subst heq
                rcases inv.anchor_ok with ⟨hnb, _, _⟩ | ⟨_, hev_a⟩
                · rw [hnb] at hbw; cases hbw
                · omega
              exact tempo_exchange hbw hnow1 hcov1 P' V' rfl rfl hPw' hwa_imp
                (fun both' bo' P'' hnb' hnbo' _ => .closed hnb' hnbo'
                  (by change (play b w .white w).length = H
                      rw [play_eq, List.length_append, List.length_singleton]; exact htop)
                  (by change ClaimevenCol (colH hf w.val) (play b w .white w)
                      rw [play_eq]; exact claimeven_play_white hcl hge hpar))
            · -- (b w).length + 1 < H: same-column Claimeven reply!
              have hlw1 : Legal H b1 w := by
                unfold Legal; change (play b w .white w).length < H
                rw [play_eq, List.length_append, List.length_singleton]; unfold Legal at hlw; omega
              have hlt_top : cfg.fixedH = true → (b w).length < cfg.cap - 1 := by
                intro hfx; have hfe := inv.cf.fixed_eq hfx; unfold Legal at hlw; omega
              have hbh_lt : (b w).length = colH hf w.val → colH hf w.val < cfg.boardH := by
                intro heq; cases hfx : cfg.fixedH
                · have := (colValid5_le_lowH inv.cf (inv.cv w)).2 hfx
                  have := inv.cf.univ_ge hfx; omega
                · have := inv.cf.fixed_eq hfx; unfold Legal at hlw; omega
              obtain ⟨hnow1, hcov1⟩ := claimeven_no_win_same hge hpar hcl P V (fun _ h => h) (fun _ h => h)
                inv.can_false (fun hr => hPw _ (Nat.le_refl _) hlw hr hpar hlt_top)
                (fun heq => hVw heq (hbh_lt heq) (fun hfx => by rw [← heq]; exact hlt_top hfx))
              have hlen2 : (play b1 w .black w).length = (b w).length + 2 := by
                change (play (play b w .white) w .black w).length = (b w).length + 2
                rw [play_eq, play_eq, List.length_append, List.length_append]; simp
              have hcl2 : ClaimevenCol (colH hf w.val) (play b1 w .black w) := by
                rw [play_eq]
                exact claimeven_play_black (by dsimp only [b1]; rw [play_eq]; exact claimeven_play_white hcl hge hpar)
                  (by change colH hf w.val ≤ (play b w .white w).length
                      rw [play_eq, List.length_append, List.length_singleton]; omega)
                  (by change ((play b w .white w).length - colH hf w.val) % 2 = 1
                      rw [play_eq, List.length_append, List.length_singleton]; omega)
              exact step_reply w hlw1 hnow1 fuel both bo P V htc
                (same_col_inv hlw1 hcov1 (fun hr => hPw _ (Nat.le_refl _) hlw hr hpar hlt_top)
                  (.liveOddBoth hbw hnbo hodd (by omega) (by omega) hcl2
                    (fun r hr1 hr2 hr3 hr4 hr5 => hPw r (by omega) hr2 hr3 hr4 hr5)
                    (fun h => by omega) hU))
        | mode1Active hbw hnbo hev hge hpar hcl y hy1 hy2 hy3 hy4 hle hC2 hP_ev hP_top hV0 hV1 hU =>
            have hPw_cur : (b w).length < cfg.boardH → P.testBit (idx19 w.val (b w).length) = true :=
              fun _ => hP_ev _ hge (by omega) (by omega)
            obtain ⟨hnow1, hcov1⟩ := claimeven_no_win_same hge hpar hcl P V (fun _ h => h) (fun _ h => h)
              inv.can_false hPw_cur (fun _ => hV0)
            by_cases hhit : (b w).length = y - 2
            · -- White plays y - 2: tempo exchange, w transitions to mode1PoisonWait!
              have hodd_f : isOddN (colH hf w.val) = false := by
                rw [isOddN_eq_mod]; exact decide_eq_false (by omega)
              have hP_def : P = if cfg.fixedH && isOddN (colH hf w.val) then
                                  Nat.lor P (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 w.val) (Nat.sub cfg.cap 1)))
                                else P := by simp [hodd_f]
              have hV_def : V = if cfg.fixedH && isOddN (colH hf w.val) && Nat.beq (colH hf w.val) (Nat.sub cfg.cap 1) then
                                  Nat.lor V (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 w.val) (Nat.sub cfg.cap 1)))
                                else V := by simp [hodd_f]
              exact tempo_exchange hbw hnow1 hcov1 P V hP_def hV_def hPw_cur (fun _ => by omega)
                (fun both' bo' P'' hnb' hnbo' hPsub => .mode1PoisonWait hnb' hnbo' hev
                  (by change colH hf w.val ≤ (play b w .white w).length
                      rw [play_eq, List.length_append, List.length_singleton]; omega)
                  (by change ClaimevenCol (colH hf w.val) (play b w .white w)
                      rw [play_eq]; exact claimeven_play_white hcl hge hpar)
                  y hy1 hy2 hy3 hy4
                  (by change (play b w .white w).length = y - 1
                      rw [play_eq, List.length_append, List.length_singleton]; omega)
                  hC2 (hPsub _ hP_top) (fun _ => hV0) hV1)
            · -- (b w).length < y - 2: same-column Claimeven reply!
              have hlw1 : Legal H b1 w := by
                unfold Legal; change (play b w .white w).length < H
                rw [play_eq, List.length_append, List.length_singleton]
                have := inv.cf.lowH_le_H; omega
              have hlen2 : (play b1 w .black w).length = (b w).length + 2 := by
                change (play (play b w .white) w .black w).length = (b w).length + 2
                rw [play_eq, play_eq, List.length_append, List.length_append]; simp
              have hcl2 : ClaimevenCol (colH hf w.val) (play b1 w .black w) := by
                rw [play_eq]
                exact claimeven_play_black (by dsimp only [b1]; rw [play_eq]; exact claimeven_play_white hcl hge hpar)
                  (by change colH hf w.val ≤ (play b w .white w).length
                      rw [play_eq, List.length_append, List.length_singleton]; omega)
                  (by change ((play b w .white w).length - colH hf w.val) % 2 = 1
                      rw [play_eq, List.length_append, List.length_singleton]; omega)
              exact step_reply w hlw1 hnow1 fuel both bo P V htc
                (same_col_inv hlw1 hcov1 hPw_cur
                  (.mode1Active hbw hnbo hev (by omega) (by omega) hcl2 y hy1 hy2 hy3 hy4 (by omega)
                    hC2 hP_ev hP_top hV0 hV1 hU))
        | mode1PoisonWait _ _ hev hge hcl y hy1 hy2 hy3 hy4 hlen_eq hC2 hP_top hV0 hV1 =>
            -- White plays (w, y - 1): cannot win vertically or flatly, then Black plays (w, y) and wins!
            have hnow1 : ¬ HasFour H b1 .white := by
              refine plan_white_move_no_win inv hnow hblk w hlw (fun _ h => h) (fun _ h => h) inv.can_false
                (fun _ => by rw [hlen_eq]; exact hP_top) ?_
                (fun _ hC => by rw [hlen_eq, hC2] at hC; cases hC)
                (fun hfx r hr14 hst => by
                  exfalso
                  have hbd := stone_bound _ _ _ hst
                  change r < (play b w .white w).length at hbd
                  rw [play_eq, List.length_append, List.length_singleton, hlen_eq] at hbd
                  have hcap12 : cfg.cap ≤ 12 := by have := inv.cf.cap_le; simpa [hfx] using this
                  have hu := inv.cf.univ_ge hfx; omega)
              intro r heq hs0 hs1 hs2 _
              by_cases hy2_eq : y = colH hf w.val + 2
              · -- r + 3 = y - 1 = h + 1 ⇒ r, r+1 < h, r+2 = h, r+3 = h + 1
                have hb_lt : ∀ r', r' < colH hf w.val → stone (play b w .white w) r' = some .white →
                    V.testBit (idx19 w.val r') = true := by
                  intro r' hr' hst'
                  rw [play_eq, stone_append, ite_eq_left (by omega)] at hst'
                  exact inv.W_in_V w r' hr' ((inv.exact_below w r' hr').2.mp hst')
                have er2 : r + 2 = colH hf w.val := by omega
                have er3 : r + 3 = colH hf w.val + 1 := by omega
                refine ⟨hb_lt r (by omega) hs0, hb_lt (r + 1) (by omega) hs1, ?_, ?_⟩
                · rw [er2]; exact hV0 hy2_eq
                · rw [er3]; exact hV1 hy2_eq
              · -- y ≥ h + 4 ⇒ r + 1 = y - 3 > h, odd offset ⇒ ClaimevenCol gives stone (y - 3) = some .black!
                exfalso
                have hst_b : stone (b w) (r + 1) = some .white := by
                  rwa [play_eq, stone_append, ite_eq_left (by omega)] at hs1
                have hcl_r1 := hcl (r + 1) (by omega) (by omega)
                have hodd_r1 : (r + 1 - colH hf w.val) % 2 ≠ 0 := by omega
                simp only [hodd_r1, ↓reduceIte] at hcl_r1
                rw [hst_b] at hcl_r1; cases hcl_r1
            exact plan_black_poison_win inv w hlw hnow1 hy2 (by omega) hy4
        | mode1Flipped hnb hnbo hev hgt hpar hfl y hy1 hy2 hy3 hy4 hlen_lt hPw =>
            obtain ⟨k, hk, hfl'⟩ := hfl
            have hfl1 : FlippedCol (colH hf w.val) k (b1 w) := by
              change FlippedCol (colH hf w.val) k (play b w .white w)
              rw [play_eq]; exact flipped_play_white hfl' hk hpar
            have hprev_blk : stone (b w) ((b w).length - 1) = some .black := by
              have hst1 : stone (b1 w) (b w).length = some .white := by
                change stone (play b w .white w) (b w).length = some .white
                rw [play_eq, stone_append, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
              obtain ⟨_, hblk'⟩ := flipped_cell_covered hfl1 hgt hst1
              change stone (play b w .white w) ((b w).length - 1) = some .black at hblk'
              rwa [play_eq, stone_append, ite_eq_left (by omega)] at hblk'
            have hnow1 : ¬ HasFour H b1 .white :=
              plan_white_move_no_win inv hnow hblk w hlw (fun _ h => h) (fun _ h => h) inv.can_false
                (fun _ => hPw _ (Nat.le_of_lt hgt) hlen_lt)
                (fun r heq _ _ hs2 _ => plan_vert_of_prev_black heq hprev_blk hs2)
                (fun _ _ => ⟨by omega, hprev_blk⟩)
                (fun hfx r hr14 hst => flipped_cell_covered hfl1
                  (by have := (colValid5_le_lowH inv.cf (inv.cv w)).2 hfx; omega) hst)
            have hcov1 : CoverInv b1 (fun c r => r < cfg.boardH ∧ Ceff.testBit (idx19 c.val r) = true) :=
              coverInv_play_white inv.cov (fun _ => ⟨by omega, hprev_blk⟩)
            by_cases hhit : (b w).length + 1 = y
            · exact plan_black_poison_win inv w hlw hnow1 hy2 hhit hy4
            · have hlen_odd : (b w).length % 2 = 1 := by omega
              have hlw1 : Legal H b1 w := by
                unfold Legal; change (play b w .white w).length < H
                rw [play_eq, List.length_append, List.length_singleton]
                have := inv.cf.lowH_le_H; omega
              have hlen2 : (play b1 w .black w).length = (b w).length + 2 := by
                change (play (play b w .white) w .black w).length = (b w).length + 2
                rw [play_eq, play_eq, List.length_append, List.length_append]; simp
              have hfl2 : FlippedCol (colH hf w.val) k (play b1 w .black w) := by
                rw [play_eq]
                exact flipped_play_black hfl1 (by change colH hf w.val + 2 * k < (play b w .white w).length
                                                  rw [play_eq, List.length_append, List.length_singleton]; omega)
                  (by change ((play b w .white w).length - colH hf w.val) % 2 = 0
                      rw [play_eq, List.length_append, List.length_singleton]; omega)
              exact step_reply w hlw1 hnow1 fuel both bo P V htc
                (same_col_inv hlw1 hcov1 (fun _ => hPw _ (Nat.le_of_lt hgt) hlen_lt)
                  (.mode1Flipped hnb hnbo hev (by omega) (by omega) ⟨k, by omega, hfl2⟩
                    y hy1 hy2 hy3 hy4 (by omega) hPw))

/-- Helper: bit test of 7-term disjoint sum of single-bit flags `if p c then 1 <<< c else 0`. -/
private theorem testBit_sum7_bits (p : Nat → Bool) (i : Nat) :
    let mk (c : Nat) : Nat := if p c then Nat.shiftLeft 1 c else 0
    (Nat.add (Nat.add (Nat.add (mk 0) (mk 1)) (Nat.add (mk 2) (mk 3)))
             (Nat.add (Nat.add (mk 4) (mk 5)) (mk 6))).testBit i =
    (decide (i < 7) && p i) := by
  intro mk
  have hmk : ∀ c j, (mk c).testBit j = (p c && decide (j = c)) := by
    intro c j; dsimp only [mk]
    cases p c
    · simp
    · simp only [↓reduceIte, Bool.true_and]; exact testBit_pow2 c j
  have hdisj : ∀ a b, (∀ j, (a.testBit j && b.testBit j) = false) →
      ∀ j, (Nat.add a b).testBit j = (a.testBit j || b.testBit j) :=
    fun a b hd j => testBit_add_of_disjoint hd j
  have hd01 : ∀ j, ((mk 0).testBit j && (mk 1).testBit j) = false := by
    intro j; rw [hmk, hmk]; by_cases h : j = 0 <;> simp [h]
  have hd23 : ∀ j, ((mk 2).testBit j && (mk 3).testBit j) = false := by
    intro j; rw [hmk, hmk]; by_cases h : j = 2 <;> simp [h]
  have hd0123 : ∀ j, ((Nat.add (mk 0) (mk 1)).testBit j && (Nat.add (mk 2) (mk 3)).testBit j) = false := by
    intro j; rw [hdisj _ _ hd01, hdisj _ _ hd23, hmk, hmk, hmk, hmk]
    by_cases h0 : j = 0 <;> by_cases h1 : j = 1 <;> by_cases h2 : j = 2 <;> by_cases h3 : j = 3 <;>
    simp_all <;> omega
  have hd45 : ∀ j, ((mk 4).testBit j && (mk 5).testBit j) = false := by
    intro j; rw [hmk, hmk]; by_cases h : j = 4 <;> simp [h]
  have hd456 : ∀ j, ((Nat.add (mk 4) (mk 5)).testBit j && (mk 6).testBit j) = false := by
    intro j; rw [hdisj _ _ hd45, hmk, hmk, hmk]
    by_cases h4 : j = 4 <;> by_cases h5 : j = 5 <;> by_cases h6 : j = 6 <;> simp_all <;> omega
  have hdall : ∀ j, ((Nat.add (Nat.add (mk 0) (mk 1)) (Nat.add (mk 2) (mk 3))).testBit j &&
                     (Nat.add (Nat.add (mk 4) (mk 5)) (mk 6)).testBit j) = false := by
    intro j
    rw [hdisj _ _ hd0123, hdisj _ _ hd01, hdisj _ _ hd23, hdisj _ _ hd456, hdisj _ _ hd45]
    simp only [hmk]
    by_cases h0 : j = 0 <;> by_cases h1 : j = 1 <;> by_cases h2 : j = 2 <;> by_cases h3 : j = 3 <;>
    by_cases h4 : j = 4 <;> by_cases h5 : j = 5 <;> by_cases h6 : j = 6 <;> simp_all <;> omega
  rw [hdisj _ _ hdall, hdisj _ _ hd0123, hdisj _ _ hd01, hdisj _ _ hd23,
      hdisj _ _ hd456, hdisj _ _ hd45]
  simp only [hmk]
  by_cases hi : i < 7
  · match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => simp
    | _ + 7, h => omega
  · simp [hi, show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega,
          show i ≠ 3 by omega, show i ≠ 4 by omega, show i ≠ 5 by omega, show i ≠ 6 by omega]

private def mkPlanOdd (hf : Nat) : Nat :=
  let mkOdd (c h f : Nat) : Nat := if isLive5 f && isOddN h then Nat.shiftLeft 1 c else 0
  Nat.add (Nat.add (Nat.add (mkOdd 0 (colH hf 0) (colF hf 0)) (mkOdd 1 (colH hf 1) (colF hf 1)))
                   (Nat.add (mkOdd 2 (colH hf 2) (colF hf 2)) (mkOdd 3 (colH hf 3) (colF hf 3))))
          (Nat.add (Nat.add (mkOdd 4 (colH hf 4) (colF hf 4)) (mkOdd 5 (colH hf 5) (colF hf 5)))
                   (mkOdd 6 (colH hf 6) (colF hf 6)))

private def mkPlanFrz (hf : Nat) (py : Fin 7 → Nat) : Nat :=
  let mkFrz (c h f pyv : Nat) : Nat :=
    if isLive5 f && isOddN h && !(Nat.beq pyv 0) then Nat.shiftLeft 1 c else 0
  Nat.add (Nat.add (Nat.add (mkFrz 0 (colH hf 0) (colF hf 0) (py 0)) (mkFrz 1 (colH hf 1) (colF hf 1) (py 1)))
                   (Nat.add (mkFrz 2 (colH hf 2) (colF hf 2) (py 2)) (mkFrz 3 (colH hf 3) (colF hf 3) (py 3))))
          (Nat.add (Nat.add (mkFrz 4 (colH hf 4) (colF hf 4) (py 4)) (mkFrz 5 (colH hf 5) (colF hf 5) (py 5)))
                   (mkFrz 6 (colH hf 6) (colF hf 6) (py 6)))

private theorem testBit_mkPlanOdd (hf : Nat) (c : Fin 7) :
    (mkPlanOdd hf).testBit c.val = (isLive5 (colF hf c.val) && isOddN (colH hf c.val)) := by
  have h := testBit_sum7_bits (fun d => isLive5 (colF hf d) && isOddN (colH hf d)) c.val
  simpa [mkPlanOdd, c.isLt] using h

private theorem testBit_mkPlanFrz (hf : Nat) (py : Fin 7 → Nat) (c : Fin 7) :
    (mkPlanFrz hf py).testBit c.val =
      (isLive5 (colF hf c.val) && isOddN (colH hf c.val) && !(Nat.beq (py c) 0)) := by
  let frzP : Nat → Bool := fun d =>
    if hd : d < 7 then isLive5 (colF hf d) && isOddN (colH hf d) && !(Nat.beq (py ⟨d, hd⟩) 0)
    else false
  have h := testBit_sum7_bits frzP c.val
  have heq : mkPlanFrz hf py =
      Nat.add (Nat.add (Nat.add (if frzP 0 then Nat.shiftLeft 1 0 else 0) (if frzP 1 then Nat.shiftLeft 1 1 else 0))
                       (Nat.add (if frzP 2 then Nat.shiftLeft 1 2 else 0) (if frzP 3 then Nat.shiftLeft 1 3 else 0)))
              (Nat.add (Nat.add (if frzP 4 then Nat.shiftLeft 1 4 else 0) (if frzP 5 then Nat.shiftLeft 1 5 else 0))
                       (if frzP 6 then Nat.shiftLeft 1 6 else 0)) := rfl
  rw [heq, h, decide_eq_true c.isLt, Bool.true_and]
  dsimp only [frzP]; rw [dite_eq_left c.isLt]

private theorem mkPlanFrz_sub_odd (hf : Nat) (py : Fin 7 → Nat) :
    ∀ i, (mkPlanFrz hf py).testBit i = true → (mkPlanOdd hf).testBit i = true := by
  intro i hi
  by_cases hi7 : i < 7
  · let c : Fin 7 := ⟨i, hi7⟩
    have hf' := testBit_mkPlanFrz hf py c; rw [hf'] at hi
    rw [Bool.and_eq_true] at hi
    exact (testBit_mkPlanOdd hf c).trans hi.1
  · exfalso
    let frzP : Nat → Bool := fun d =>
      if hd : d < 7 then isLive5 (colF hf d) && isOddN (colH hf d) && !(Nat.beq (py ⟨d, hd⟩) 0)
      else false
    have h := testBit_sum7_bits frzP i
    have heq : mkPlanFrz hf py =
        Nat.add (Nat.add (Nat.add (if frzP 0 then Nat.shiftLeft 1 0 else 0) (if frzP 1 then Nat.shiftLeft 1 1 else 0))
                         (Nat.add (if frzP 2 then Nat.shiftLeft 1 2 else 0) (if frzP 3 then Nat.shiftLeft 1 3 else 0)))
                (Nat.add (Nat.add (if frzP 4 then Nat.shiftLeft 1 4 else 0) (if frzP 5 then Nat.shiftLeft 1 5 else 0))
                         (if frzP 6 then Nat.shiftLeft 1 6 else 0)) := rfl
    rw [heq, h, decide_eq_false hi7, Bool.false_and] at hi; cases hi

private theorem testBit_bothBase (hf : Nat) (py : Fin 7 → Nat) (c : Fin 7) :
    (Nat.sub (mkPlanOdd hf) (mkPlanFrz hf py)).testBit c.val =
      (isLive5 (colF hf c.val) && isOddN (colH hf c.val) && Nat.beq (py c) 0) := by
  rw [testBit_sub_of_subset (mkPlanFrz_sub_odd hf py), testBit_mkPlanOdd hf c, testBit_mkPlanFrz hf py c]
  cases isLive5 (colF hf c.val) <;> cases isOddN (colH hf c.val) <;> cases Nat.beq (py c) 0 <;> rfl

private theorem existing_white_in_ow {H : Nat} {cfg : C5Cfg} {s175 : Nat}
    {py : Fin 7 → Nat} {b : Board}
    (ctx : StepCtx H cfg s175 py b) (hblk : ¬ HasFour H b .black)
    (c : Fin 7) (r : Nat) (hge : colH (stateHF s175) c.val ≤ r) (hr : r < cfg.boardH)
    (hw : stone (b c) r = some .white) :
    (ownCol19Y cfg c.val (colH (stateHF s175) c.val) (colF (stateHF s175) c.val) (py c)).testBit (idx19 c.val r) = true := by
  have hwp := matches5_white_in_WP ctx hblk c r hr hw
  unfold mkWP at hwp
  have hr19 : r < 19 := Nat.lt_of_lt_of_le hr (Nat.le_trans ctx.cf.boardH_le17 (by decide))
  rw [testBit_lor, Bool.or_eq_true] at hwp
  rcases hwp with hW | hswp
  · rw [testBit_W_eq ctx.Bocc c r hr19, decide_eq_true_eq] at hW; omega
  · let g : Nat → Nat := fun d =>
      if hd : d < 7 then
        if isSealed5 cfg.cap (colH (stateHF s175) d) (colF (stateHF s175) d) then
          ownCol19Y cfg d (colH (stateHF s175) d) (colF (stateHF s175) d) (py ⟨d, hd⟩)
        else 0
      else 0
    have hg_zero : ∀ d < 7, ∀ c' < 7, ∀ r' < 19, d ≠ c' → (g d).testBit (idx19 c' r') = false := by
      intro d hd c' hc' r' hr' hne
      dsimp only [g]; rw [dite_eq_left hd]; split
      · exact ownCol19Y_other_zero ctx.cf d _ _ _ ⟨c', hc'⟩ r' hr' hne
      · exact Nat.zero_testBit _
    change (Nat.lor (Nat.lor (Nat.lor (g 0) (g 1)) (Nat.lor (g 2) (g 3)))
                    (Nat.lor (Nat.lor (g 4) (g 5)) (g 6))).testBit (idx19 c.val r) = true at hswp
    rw [testBit_or7_cols g hg_zero c r hr19] at hswp
    dsimp only [g] at hswp; rw [dite_eq_left c.isLt] at hswp
    cases hs : isSealed5 cfg.cap (colH (stateHF s175) c.val) (colF (stateHF s175) c.val)
    · simp [hs] at hswp
    · simp [hs] at hswp; exact hswp

private theorem std_planColState {H : Nat} {cfg : C5Cfg} {s175 : Nat}
    {py : Fin 7 → Nat} {b : Board}
    (ctx : StepCtx H cfg s175 py b) (hblk : ¬ HasFour H b .black)
    (Ceff : Nat) (U : Fin 7 → Nat) (both bo P_tot V_tot : Nat) (c : Fin 7)
    (hbc : both.testBit c.val = (Nat.sub (mkPlanOdd (stateHF s175)) (mkPlanFrz (stateHF s175) py)).testBit c.val)
    (hbo_f : (mkPlanFrz (stateHF s175) py).testBit c.val = false → bo.testBit c.val = false)
    (hUc : U c = flipOwnCol19 cfg c.val (colH (stateHF s175) c.val))
    (hP_ow : ∀ r < cfg.boardH,
      (ownCol19Y cfg c.val (colH (stateHF s175) c.val) (colF (stateHF s175) c.val) (py c)).testBit (idx19 c.val r) = true →
      P_tot.testBit (idx19 c.val r) = true)
    (hV_ow : ∀ r < cfg.boardH,
      (Nat.land (ownCol19Y cfg c.val (colH (stateHF s175) c.val) (colF (stateHF s175) c.val) (py c))
                (nextCellCol19 cfg.boardH c.val (colH (stateHF s175) c.val))).testBit (idx19 c.val r) = true →
      V_tot.testBit (idx19 c.val r) = true) :
    PlanColState H cfg (stateB s175) (stateHF s175) Ceff U both bo P_tot V_tot b c := by
  have hge_c := ctx.m.height_ge c
  have hcs := ctx.m.col_sem c; dsimp only at hcs
  have hf4 := colF_lt (stateHF s175) c.val
  match hf_eq : colF (stateHF s175) c.val, hf4 with
  | 1, _ =>
      simp only [hf_eq] at hcs
      have hnb : both.testBit c.val = false := by rw [hbc, testBit_bothBase, hf_eq]; rfl
      have hnbo : bo.testBit c.val = false := hbo_f (by rw [testBit_mkPlanFrz, hf_eq]; rfl)
      exact .closed hnb hnbo hcs.1 hcs.2.1
  | 2, _ =>
      simp only [hf_eq] at hcs
      have hnb : both.testBit c.val = false := by rw [hbc, testBit_bothBase, hf_eq]; rfl
      have hnbo : bo.testBit c.val = false := hbo_f (by rw [testBit_mkPlanFrz, hf_eq]; rfl)
      obtain ⟨hodd, hpar, k, hk, hfl⟩ := hcs
      refine .flippedEven hnb hnbo hodd (by omega) hpar ⟨k, hk, hfl⟩ ?_
      intro r hr1 hr2 hr3 hr4
      apply hP_ow r hr3
      rw [ownCol19Y_col_bit ctx.cf c _ _ _ r hr3, hf_eq]
      simp only [↓reduceIte, decide_eq_true_eq]
      refine ⟨by omega, ?_⟩
      cases hfx : cfg.fixedH
      · have hu := ctx.cf.univ_ge hfx; simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [↓reduceIte]
        have hfe := ctx.cf.fixed_eq hfx; have hcap_ev := ctx.cf.cap_even; omega
  | 0, _ | 3, _ =>
      have hcl_ev : ((b c).length - colH (stateHF s175) c.val) % 2 = 0 ∧ ClaimevenCol (colH (stateHF s175) c.val) (b c) := by
        simp only [hf_eq] at hcs
        try (
          by_cases hlt : colH (stateHF s175) c.val < cfg.cap
          · rw [ite_eq_left hlt] at hcs; exact ⟨by omega, claimeven_of_eq hcs⟩
          · rw [ite_eq_right hlt] at hcs; exact hcs)
        try exact hcs
      have hlv : isLive5 (colF (stateHF s175) c.val) = true := by rw [hf_eq]; decide
      have hfne2 : colF (stateHF s175) c.val ≠ 2 := by omega
      have hfne1 : ¬ (cfg.fixedH = true ∧ colF (stateHF s175) c.val = 1) := by omega
      by_cases hpar_h : colH (stateHF s175) c.val % 2 = 0
      · have hodd_f : isOddN (colH (stateHF s175) c.val) = false := by
          rw [isOddN_eq_mod]; exact decide_eq_false (by omega)
        have hnb : both.testBit c.val = false := by rw [hbc, testBit_bothBase, hodd_f]; simp
        have hnbo : bo.testBit c.val = false := hbo_f (by rw [testBit_mkPlanFrz, hodd_f]; simp)
        by_cases hpy0 : py c = 0
        · refine .liveEven hnb hnbo hpar_h hge_c hcl_ev.1 hcl_ev.2 ?_ ?_
          · intro r hr1 hr2 hr3 hr4
            apply hP_ow r hr3
            rw [ownCol19Y_col_bit ctx.cf c _ _ _ r hr3, ite_eq_right hfne2, ite_eq_right hfne1, decide_eq_true_eq]
            exact ⟨by omega, by simpa [hpy0] using hr3, by omega, fun _ _ ho => by omega⟩
          · intro _ hbh
            apply hV_ow _ hbh
            have h19 : colH (stateHF s175) c.val < 19 := Nat.lt_of_lt_of_le hbh (Nat.le_trans ctx.cf.boardH_le17 (by decide))
            rw [testBit_land, ownCol19Y_col_bit ctx.cf c _ _ _ _ hbh, ite_eq_right hfne2, ite_eq_right hfne1,
                nextCellCol19_testBit (Nat.le_trans ctx.cf.boardH_le17 (by decide)) c.val _ c.val _ h19]
            rw [decide_eq_true ⟨Nat.le_refl _, by simpa [hpy0] using hbh, rfl, fun _ _ ho => by omega⟩,
                decide_eq_true ⟨hbh, rfl, rfl⟩]; rfl
        · obtain ⟨_, hp1, hp2, hp_par, hp4⟩ := poisonValid_spec (ctx.pv c) hpy0
          have hlt_py := poisonValid_length_lt ctx.cf ctx.Bocc ctx.cv
            (fun d r' hr' hB => (ctx.m.exact_below d r' hr').1.mpr hB)
            hblk hcl_ev.2 hcl_ev.1 (ctx.pv c) hpy0
          refine .liveEvenPoison hnb hnbo hpar_h hge_c hcl_ev.1 hcl_ev.2
            (py c) hp1 hp2 (by omega) hp4 hlt_py ?_ ?_
          · intro r hr1 hr2 hr3 hr4
            apply hP_ow r hr3
            rw [ownCol19Y_col_bit ctx.cf c _ _ _ r hr3, ite_eq_right hfne2, ite_eq_right hfne1, decide_eq_true_eq]
            exact ⟨by omega, by rw [ite_eq_right hpy0]; exact Nat.lt_min.mpr ⟨hr3, hr2⟩, by omega, fun _ _ ho => by omega⟩
          · intro _ hbh
            apply hV_ow _ hbh
            have h19 : colH (stateHF s175) c.val < 19 := Nat.lt_of_lt_of_le hbh (Nat.le_trans ctx.cf.boardH_le17 (by decide))
            rw [testBit_land, ownCol19Y_col_bit ctx.cf c _ _ _ _ hbh, ite_eq_right hfne2, ite_eq_right hfne1,
                nextCellCol19_testBit (Nat.le_trans ctx.cf.boardH_le17 (by decide)) c.val _ c.val _ h19]
            rw [decide_eq_true ⟨Nat.le_refl _, by rw [ite_eq_right hpy0]; exact Nat.lt_min.mpr ⟨hbh, hp1⟩, rfl, fun _ _ ho => by omega⟩,
                decide_eq_true ⟨hbh, rfl, rfl⟩]; rfl
      · have hodd_h : colH (stateHF s175) c.val % 2 = 1 := by omega
        have hodd_t : isOddN (colH (stateHF s175) c.val) = true := by rw [isOddN_eq_mod, decide_eq_true hodd_h]
        by_cases hpy0 : py c = 0
        · have hbt : both.testBit c.val = true := by rw [hbc, testBit_bothBase, hlv, hodd_t, hpy0]; rfl
          have hnbo : bo.testBit c.val = false := hbo_f (by rw [testBit_mkPlanFrz, hpy0]; simp)
          refine .liveOddBoth hbt hnbo hodd_h hge_c hcl_ev.1 hcl_ev.2 ?_ ?_ hUc
          · intro r hr1 hr2 hr3 hr4 hr5
            apply hP_ow r hr3
            rw [ownCol19Y_col_bit ctx.cf c _ _ _ r hr3, ite_eq_right hfne2, ite_eq_right hfne1, decide_eq_true_eq]
            exact ⟨by omega, by simpa [hpy0] using hr3, by omega, fun hfx _ _ => hr5 hfx⟩
          · intro _ hbh hr5
            apply hV_ow _ hbh
            have h19 : colH (stateHF s175) c.val < 19 := Nat.lt_of_lt_of_le hbh (Nat.le_trans ctx.cf.boardH_le17 (by decide))
            rw [testBit_land, ownCol19Y_col_bit ctx.cf c _ _ _ _ hbh, ite_eq_right hfne2, ite_eq_right hfne1,
                nextCellCol19_testBit (Nat.le_trans ctx.cf.boardH_le17 (by decide)) c.val _ c.val _ h19]
            rw [decide_eq_true ⟨Nat.le_refl _, by simpa [hpy0] using hbh, rfl, fun hfx _ _ => hr5 hfx⟩,
                decide_eq_true ⟨hbh, rfl, rfl⟩]; rfl
        · obtain ⟨_, hp1, hp2, hp_par, hp4⟩ := poisonValid_spec (ctx.pv c) hpy0
          have hlt_py := poisonValid_length_lt ctx.cf ctx.Bocc ctx.cv
            (fun d r' hr' hB => (ctx.m.exact_below d r' hr').1.mpr hB)
            hblk hcl_ev.2 hcl_ev.1 (ctx.pv c) hpy0
          have hnb : both.testBit c.val = false := by
            have hbeq0 : Nat.beq (py c) 0 = false := by
              cases hb : Nat.beq (py c) 0
              · rfl
              · rw [Nat.beq_eq] at hb; exact absurd hb hpy0
            rw [hbc, testBit_bothBase, hbeq0]; simp
          refine .liveOddPoison hnb hodd_h hge_c hcl_ev.1 hcl_ev.2 (fun _ => hUc)
            (py c) hp1 hp2 (by omega) hp4 hlt_py ?_ ?_
          · intro r hr1 hr2 hr3 hr4
            apply hP_ow r hr3
            rw [ownCol19Y_col_bit ctx.cf c _ _ _ r hr3, ite_eq_right hfne2, ite_eq_right hfne1, decide_eq_true_eq]
            refine ⟨by omega, by rw [ite_eq_right hpy0]; exact Nat.lt_min.mpr ⟨hr3, hr2⟩, by omega, fun hfx _ _ => ?_⟩
            have hfe := ctx.cf.fixed_eq hfx; omega
          · intro _ hbh
            apply hV_ow _ hbh
            have h19 : colH (stateHF s175) c.val < 19 := Nat.lt_of_lt_of_le hbh (Nat.le_trans ctx.cf.boardH_le17 (by decide))
            rw [testBit_land, ownCol19Y_col_bit ctx.cf c _ _ _ _ hbh, ite_eq_right hfne2, ite_eq_right hfne1,
                nextCellCol19_testBit (Nat.le_trans ctx.cf.boardH_le17 (by decide)) c.val _ c.val _ h19]
            have htop : cfg.fixedH = true → isLive5 (colF (stateHF s175) c.val) = true → colH (stateHF s175) c.val % 2 = 1 →
                colH (stateHF s175) c.val < cfg.cap - 1 := by
              intro hfx _ _; have hfe := ctx.cf.fixed_eq hfx; omega
            rw [decide_eq_true ⟨Nat.le_refl _, by rw [ite_eq_right hpy0]; exact Nat.lt_min.mpr ⟨hbh, hp1⟩, rfl, htop⟩,
                decide_eq_true ⟨hbh, rfl, rfl⟩]; rfl

private def mkPlan0P (cfg : C5Cfg) (W hf : Nat) (py : Fin 7 → Nat) : Nat :=
  let ow (c : Fin 7) := ownCol19Y cfg c.val (colH hf c.val) (colF hf c.val) (py c)
  Nat.lor W (Nat.lor (Nat.lor (Nat.lor (ow 0) (ow 1)) (Nat.lor (ow 2) (ow 3)))
                     (Nat.lor (Nat.lor (ow 4) (ow 5)) (ow 6)))

private def mkPlan0V (cfg : C5Cfg) (W hf : Nat) (py : Fin 7 → Nat) : Nat :=
  let ow (c : Fin 7) := ownCol19Y cfg c.val (colH hf c.val) (colF hf c.val) (py c)
  Nat.lor W (Nat.lor (Nat.lor (Nat.lor (Nat.land (ow 0) (nextCellCol19 cfg.boardH 0 (colH hf 0)))
                                       (Nat.land (ow 1) (nextCellCol19 cfg.boardH 1 (colH hf 1))))
                              (Nat.lor (Nat.land (ow 2) (nextCellCol19 cfg.boardH 2 (colH hf 2)))
                                       (Nat.land (ow 3) (nextCellCol19 cfg.boardH 3 (colH hf 3)))))
                     (Nat.lor (Nat.lor (Nat.land (ow 4) (nextCellCol19 cfg.boardH 4 (colH hf 4)))
                                       (Nat.land (ow 5) (nextCellCol19 cfg.boardH 5 (colH hf 5))))
                              (Nat.land (ow 6) (nextCellCol19 cfg.boardH 6 (colH hf 6)))))

private theorem testBit_or7_mem (f : Fin 7 → Nat) (c : Fin 7) (k : Nat) (h : (f c).testBit k = true) :
    (Nat.lor (Nat.lor (Nat.lor (f 0) (f 1)) (Nat.lor (f 2) (f 3)))
             (Nat.lor (Nat.lor (f 4) (f 5)) (f 6))).testBit k = true := by
  rw [testBit_or7]
  revert h
  exact fin7_cases
    (P := fun c => (f c).testBit k = true →
      ((f 0).testBit k || (f 1).testBit k || (f 2).testBit k || (f 3).testBit k ||
       (f 4).testBit k || (f 5).testBit k || (f 6).testBit k) = true)
    (fun h => by rw [h]; rfl)
    (fun h => by rw [h]; simp only [Bool.or_true, Bool.true_or])
    (fun h => by rw [h]; simp only [Bool.or_true, Bool.true_or])
    (fun h => by rw [h]; simp only [Bool.or_true, Bool.true_or])
    (fun h => by rw [h]; simp only [Bool.or_true, Bool.true_or])
    (fun h => by rw [h]; simp only [Bool.or_true, Bool.true_or])
    (fun h => by rw [h]; simp only [Bool.or_true]) c

private theorem tempoCheck_congr_U
    {cfg : C5Cfg} {hf u0 u1 u2 u3 u4 u5 u6 v0 v1 v2 v3 v4 v5 v6 C fuel both bo P V : Nat}
    (h0 : u0 = v0) (h1 : u1 = v1) (h2 : u2 = v2) (h3 : u3 = v3)
    (h4 : u4 = v4) (h5 : u5 = v5) (h6 : u6 = v6)
    (htc : tempoCheck cfg hf u0 u1 u2 u3 u4 u5 u6 C fuel both bo P V = true) :
    tempoCheck cfg hf v0 v1 v2 v3 v4 v5 v6 C fuel both bo P V = true := by
  subst h0; subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; exact htc

private theorem checkPlan5_mode0_sound {H : Nat} {cfg : C5Cfg} {s175 : Nat}
    {py : Fin 7 → Nat} {b : Board} {m : Nat}
    (ctx : StepCtx H cfg s175 py b) (hnow : ¬ HasFour H b .white) (hblk : ¬ HasFour H b .black)
    (hm_lt : m < 7)
    (hfrz_ne0 : Nat.beq (Nat.land (mkPlanFrz (stateHF s175) py) (Nat.shiftLeft 1 m)) 0 = false)
    (hcan : canBitPar19 (mkPlan0P cfg (Nat.xor (occMask (stateHF s175)) (stateB s175)) (stateHF s175) py)
                        (mkPlan0V cfg (Nat.xor (occMask (stateHF s175)) (stateB s175)) (stateHF s175) py)
                        (mkC cfg (stateB s175) (stateHF s175)) = false)
    (htc : tempoCheck cfg (stateHF s175)
        (flipOwnCol19 cfg 0 (colH (stateHF s175) 0)) (flipOwnCol19 cfg 1 (colH (stateHF s175) 1))
        (flipOwnCol19 cfg 2 (colH (stateHF s175) 2)) (flipOwnCol19 cfg 3 (colH (stateHF s175) 3))
        (flipOwnCol19 cfg 4 (colH (stateHF s175) 4)) (flipOwnCol19 cfg 5 (colH (stateHF s175) 5))
        (flipOwnCol19 cfg 6 (colH (stateHF s175) 6)) (mkC cfg (stateB s175) (stateHF s175)) 4
        (Nat.sub (mkPlanOdd (stateHF s175)) (mkPlanFrz (stateHF s175) py))
        (Nat.sub (mkPlanFrz (stateHF s175) py) (Nat.shiftLeft 1 m))
        (mkPlan0P cfg (Nat.xor (occMask (stateHF s175)) (stateB s175)) (stateHF s175) py)
        (mkPlan0V cfg (Nat.xor (occMask (stateHF s175)) (stateB s175)) (stateHF s175) py) = true) :
    Won H b := by
  let fm_fin : Fin 7 := ⟨m, hm_lt⟩
  let P := mkPlan0P cfg (Nat.xor (occMask (stateHF s175)) (stateB s175)) (stateHF s175) py
  let V := mkPlan0V cfg (Nat.xor (occMask (stateHF s175)) (stateB s175)) (stateHF s175) py
  let C := mkC cfg (stateB s175) (stateHF s175)
  let U0 : Fin 7 → Nat := fun c => flipOwnCol19 cfg c.val (colH (stateHF s175) c.val)
  let bothBase := Nat.sub (mkPlanOdd (stateHF s175)) (mkPlanFrz (stateHF s175) py)
  let bo0 := Nat.sub (mkPlanFrz (stateHF s175) py) (Nat.shiftLeft 1 m)
  have hfrz_m : (mkPlanFrz (stateHF s175) py).testBit m = true := by
    cases hb : (mkPlanFrz (stateHF s175) py).testBit m
    · exfalso
      have hz : Nat.land (mkPlanFrz (stateHF s175) py) (Nat.shiftLeft 1 m) = 0 := by
        apply Nat.eq_of_testBit_eq; intro j
        rw [testBit_land, testBit_pow2, Nat.zero_testBit]
        by_cases hj : j = m
        · subst hj; rw [hb]; rfl
        · simp [hj]
      rw [hz] at hfrz_ne0; cases hfrz_ne0
    · rfl
  have hbo0_bit : ∀ i, bo0.testBit i = ((mkPlanFrz (stateHF s175) py).testBit i && decide (i ≠ m)) := by
    intro i; dsimp only [bo0]
    rw [testBit_sub_of_subset (fun j hj => by rw [testBit_pow2, decide_eq_true_eq] at hj; subst hj; exact hfrz_m),
        testBit_pow2]
    by_cases hjm : i = m <;> simp [hjm]
  have hP_ow : ∀ c : Fin 7, ∀ r < cfg.boardH,
      (ownCol19Y cfg c.val (colH (stateHF s175) c.val) (colF (stateHF s175) c.val) (py c)).testBit (idx19 c.val r) = true →
      P.testBit (idx19 c.val r) = true := by
    intro c r _ how
    dsimp only [P]; unfold mkPlan0P; rw [testBit_lor, Bool.or_eq_true]; right
    exact testBit_or7_mem
      (fun d : Fin 7 => ownCol19Y cfg d.val (colH (stateHF s175) d.val) (colF (stateHF s175) d.val) (py d))
      c (idx19 c.val r) how
  have hV_ow : ∀ c : Fin 7, ∀ r < cfg.boardH,
      (Nat.land (ownCol19Y cfg c.val (colH (stateHF s175) c.val) (colF (stateHF s175) c.val) (py c))
                (nextCellCol19 cfg.boardH c.val (colH (stateHF s175) c.val))).testBit (idx19 c.val r) = true →
      V.testBit (idx19 c.val r) = true := by
    intro c r _ hv
    dsimp only [V]; unfold mkPlan0V; rw [testBit_lor, Bool.or_eq_true]; right
    exact testBit_or7_mem
      (fun d : Fin 7 => Nat.land (ownCol19Y cfg d.val (colH (stateHF s175) d.val) (colF (stateHF s175) d.val) (py d))
                                 (nextCellCol19 cfg.boardH d.val (colH (stateHF s175) d.val)))
      c (idx19 c.val r) hv
  have hinv : PlanInv H cfg (stateB s175) (stateHF s175) C U0 bothBase bo0 P V fm_fin b := by
    refine ⟨ctx.cf, ctx.Bocc, ctx.cv, (fun _ h => h), ctx.m.valid, ctx.m.turn_white, ctx.m.exact_below,
            ?_, hcan, coverInv_of_matches5 ctx.cf ctx.m ctx.Bocc, ?_, ?_, ?_⟩
    · intro c r hr hBf
      have hr19 : r < 19 := Nat.lt_trans hr (Nat.lt_trans (colH_lt _ _) (by decide))
      dsimp only [V]; unfold mkPlan0V; rw [testBit_lor, Bool.or_eq_true]; left
      rw [testBit_W_eq ctx.Bocc c r hr19, decide_eq_true_eq]; exact ⟨hr, hBf⟩
    · intro c r hr hw
      have hr19 : r < 19 := Nat.lt_of_lt_of_le hr (Nat.le_trans ctx.cf.boardH_le17 (by decide))
      by_cases hlt : r < colH (stateHF s175) c.val
      · dsimp only [P]; unfold mkPlan0P; rw [testBit_lor, Bool.or_eq_true]; left
        rw [testBit_W_eq ctx.Bocc c r hr19, decide_eq_true_eq]
        exact ⟨hlt, (ctx.m.exact_below c r hlt).2.mp hw⟩
      · exact hP_ow c r hr (existing_white_in_ow ctx hblk c r (by omega) hr hw)
    · intro c
      exact std_planColState ctx hblk C U0 bothBase bo0 P V c rfl
        (fun h => by rw [hbo0_bit, h]; rfl) rfl (hP_ow c) (hV_ow c)
    · left
      have hfm_spec := testBit_mkPlanFrz (stateHF s175) py fm_fin
      rw [hfrz_m] at hfm_spec
      have hfm_parts := hfm_spec.symm
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hfm_parts
      have hnb_m : bothBase.testBit fm_fin.val = false := by
        dsimp only [bothBase]; rw [testBit_bothBase, hfm_parts.2]; simp
      have hnbo_m : bo0.testBit fm_fin.val = false := by rw [hbo0_bit]; simp [fm_fin]
      have hodd_hm : colH (stateHF s175) fm_fin.val % 2 = 1 := by
        have := hfm_parts.1.2; rw [isOddN_eq_mod, decide_eq_true_eq] at this; exact this
      have hlen_odd : (b fm_fin).length % 2 = 1 := by
        have hcs := ctx.m.col_sem fm_fin; dsimp only at hcs
        have hge := ctx.m.height_ge fm_fin
        have hf03 := (isLive5_iff (colF_lt (stateHF s175) fm_fin.val)).mp hfm_parts.1.1
        rcases hf03 with hf0 | hf3
        · simp only [hf0] at hcs
          by_cases hlt : colH (stateHF s175) fm_fin.val < cfg.cap
          · rw [ite_eq_left hlt] at hcs; omega
          · rw [ite_eq_right hlt] at hcs; omega
        · simp only [hf3] at hcs; omega
      exact ⟨hnb_m, hnbo_m, hlen_odd⟩
  have htc' : tempoCheck cfg (stateHF s175) (U0 0) (U0 1) (U0 2) (U0 3) (U0 4) (U0 5) (U0 6)
      C 4 bothBase bo0 P V = true :=
    tempoCheck_congr_U rfl rfl rfl rfl rfl rfl rfl htc
  exact tempoCheck_sound (7 * H - totalStones b) 4 bothBase bo0 P V b (Nat.le_refl _) htc' hinv hnow

private def mkPlan1Mine (hf m y : Nat) : Nat :=
  let mineCol := Nat.lor (Nat.land evenColMask (rangeMask (colH hf m) (Nat.sub y 1)))
                         (Nat.shiftLeft 1 (Nat.sub y 1))
  Nat.shiftLeft mineCol (Nat.mul 19 m)

private def mkPlan1Q (cfg : C5Cfg) (W hf m y : Nat) (py : Fin 7 → Nat) : Nat :=
  let ow (c : Fin 7) := ownCol19Y cfg c.val (colH hf c.val) (colF hf c.val) (py c)
  let pickOw (c : Fin 7) : Nat := if Nat.beq c.val m then 0 else ow c
  Nat.lor (Nat.lor W (mkPlan1Mine hf m y))
          (Nat.lor (Nat.lor (Nat.lor (pickOw 0) (pickOw 1)) (Nat.lor (pickOw 2) (pickOw 3)))
                   (Nat.lor (Nat.lor (pickOw 4) (pickOw 5)) (pickOw 6)))

private def mkPlan1VV (cfg : C5Cfg) (W hf m y : Nat) (py : Fin 7 → Nat) : Nat :=
  let shM := Nat.mul 19 m
  let vM := Nat.land (mkPlan1Mine hf m y)
              (Nat.lor (Nat.shiftLeft 1 (Nat.add shM (colH hf m)))
                       (Nat.shiftLeft 1 (Nat.add shM (Nat.add (colH hf m) 1))))
  let ow (c : Fin 7) := ownCol19Y cfg c.val (colH hf c.val) (colF hf c.val) (py c)
  let pickV (c : Fin 7) : Nat := if Nat.beq c.val m then 0 else Nat.land (ow c) (nextCellCol19 cfg.boardH c.val (colH hf c.val))
  Nat.lor (Nat.lor W vM)
          (Nat.lor (Nat.lor (Nat.lor (pickV 0) (pickV 1)) (Nat.lor (pickV 2) (pickV 3)))
                   (Nat.lor (Nat.lor (pickV 4) (pickV 5)) (pickV 6)))

private def mkPlan1C2 (C m y : Nat) : Nat :=
  Nat.sub C (Nat.land C (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 m) (Nat.sub y 1))))

private def mkPlan1U (cfg : C5Cfg) (hf m y : Nat) (c : Fin 7) : Nat :=
  if Nat.beq m c.val then Nat.shiftLeft (rangeMask (colH hf m) y) (Nat.mul 19 m)
  else flipOwnCol19 cfg c.val (colH hf c.val)

private theorem checkPlan5_mode1_sound {H : Nat} {cfg : C5Cfg} {s175 : Nat}
    {py : Fin 7 → Nat} {b : Board} {m y : Nat}
    (ctx : StepCtx H cfg s175 py b) (hnow : ¬ HasFour H b .white) (hblk : ¬ HasFour H b .black)
    (hm_lt : m < 7)
    (hfm0 : colF (stateHF s175) m = 0)
    (hhm_lt : colH (stateHF s175) m < cfg.cap)
    (hhm_ev : colH (stateHF s175) m % 2 = 0)
    (hy_ge : colH (stateHF s175) m + 2 ≤ y)
    (hy_lt : y < cfg.lowH)
    (hy_ev : y % 2 = 0)
    (hy_rf : realFourLit (Nat.lor (stateB s175) (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 m) y))) = true)
    (hcan : canBitPar19 (mkPlan1Q cfg (Nat.xor (occMask (stateHF s175)) (stateB s175)) (stateHF s175) m y py)
                        (mkPlan1VV cfg (Nat.xor (occMask (stateHF s175)) (stateB s175)) (stateHF s175) m y py)
                        (mkPlan1C2 (mkC cfg (stateB s175) (stateHF s175)) m y) = false)
    (htc : tempoCheck cfg (stateHF s175)
        (mkPlan1U cfg (stateHF s175) m y 0) (mkPlan1U cfg (stateHF s175) m y 1)
        (mkPlan1U cfg (stateHF s175) m y 2) (mkPlan1U cfg (stateHF s175) m y 3)
        (mkPlan1U cfg (stateHF s175) m y 4) (mkPlan1U cfg (stateHF s175) m y 5)
        (mkPlan1U cfg (stateHF s175) m y 6)
        (mkPlan1C2 (mkC cfg (stateB s175) (stateHF s175)) m y) 4
        (Nat.lor (Nat.sub (mkPlanOdd (stateHF s175)) (mkPlanFrz (stateHF s175) py)) (Nat.shiftLeft 1 m))
        (mkPlanFrz (stateHF s175) py)
        (mkPlan1Q cfg (Nat.xor (occMask (stateHF s175)) (stateB s175)) (stateHF s175) m y py)
        (mkPlan1VV cfg (Nat.xor (occMask (stateHF s175)) (stateB s175)) (stateHF s175) m y py) = true) :
    Won H b := by
  let fm_fin : Fin 7 := ⟨m, hm_lt⟩
  let W := Nat.xor (occMask (stateHF s175)) (stateB s175)
  let C := mkC cfg (stateB s175) (stateHF s175)
  let Q := mkPlan1Q cfg W (stateHF s175) m y py
  let VV := mkPlan1VV cfg W (stateHF s175) m y py
  let C2 := mkPlan1C2 C m y
  let U1 := mkPlan1U cfg (stateHF s175) m y
  let bothBase := Nat.sub (mkPlanOdd (stateHF s175)) (mkPlanFrz (stateHF s175) py)
  let frz := mkPlanFrz (stateHF s175) py
  have hy19 : y < 19 := by have := ctx.cf.lowH_le_boardH; have := ctx.cf.boardH_le17; omega
  have hC2_sub : ∀ q, C2.testBit q = true → C.testBit q = true := by
    intro q hq; dsimp only [C2] at hq; unfold mkPlan1C2 at hq
    rw [testBit_sub_land, Bool.and_eq_true] at hq; exact hq.1
  have hC2_ym1 : C2.testBit (idx19 m (y - 1)) = false := by
    dsimp only [C2]; unfold mkPlan1C2; rw [testBit_sub_land, testBit_pow2]
    have : idx19 m (y - 1) = Nat.add (Nat.mul 19 m) (Nat.sub y 1) := rfl
    rw [this]; simp
  have hbm_len : (b fm_fin).length = colH (stateHF s175) m := by
    have hcs := ctx.m.col_sem fm_fin; dsimp only at hcs
    have hfm' : colF (stateHF s175) fm_fin.val = 0 := hfm0
    have hhm' : colH (stateHF s175) fm_fin.val < cfg.cap := hhm_lt
    simp only [hfm'] at hcs
    rwa [ite_eq_left hhm'] at hcs
  have hmine19 : ∀ j, 19 ≤ j →
      (Nat.lor (Nat.land evenColMask (rangeMask (colH (stateHF s175) m) (Nat.sub y 1)))
               (Nat.shiftLeft 1 (Nat.sub y 1))).testBit j = false := by
    intro j hj
    rw [testBit_lor, testBit_land, testBit_evenColMask, testBit_pow2]
    have hne : j ≠ Nat.sub y 1 := by change j ≠ y - 1; omega
    rw [decide_eq_false (show ¬ (j < 18 ∧ j % 2 = 0) by omega), decide_eq_false hne]; rfl
  have hmine_bit : ∀ r < 19, (mkPlan1Mine (stateHF s175) m y).testBit (idx19 m r) =
      decide ((colH (stateHF s175) m ≤ r ∧ r < y - 1 ∧ r % 2 = 0) ∨ r = y - 1) := by
    intro r hr19; unfold mkPlan1Mine
    rw [testBit_shift19_mul hr19 hmine19, ite_eq_left rfl,
        testBit_lor, testBit_land, testBit_evenColMask, testBit_rangeMask, testBit_pow2]
    by_cases hr1 : r = y - 1
    · have hr1' : r = Nat.sub y 1 := hr1
      rw [decide_eq_true hr1', Bool.or_true, decide_eq_true (Or.inr hr1)]
    · have hr1' : r ≠ Nat.sub y 1 := hr1
      rw [decide_eq_false hr1', Bool.or_false]
      by_cases h2 : colH (stateHF s175) m ≤ r ∧ r < y - 1 ∧ r % 2 = 0
      · have hr18 : r < 18 := by omega
        rw [decide_eq_true ⟨hr18, h2.2.2⟩, decide_eq_true ⟨h2.1, h2.2.1⟩, decide_eq_true (Or.inl h2)]; rfl
      · have hnot : ¬ ((colH (stateHF s175) m ≤ r ∧ r < y - 1 ∧ r % 2 = 0) ∨ r = y - 1) := by
          intro hor; rcases hor with h' | h'
          · exact h2 h'
          · exact hr1 h'
        rw [decide_eq_false hnot]
        by_cases h1 : r < 18 ∧ r % 2 = 0
        · have h2' : ¬ (colH (stateHF s175) m ≤ r ∧ r < Nat.sub y 1) := by
            intro hc; exact h2 ⟨hc.1, hc.2, h1.2⟩
          rw [decide_eq_true h1, decide_eq_false h2']; rfl
        · rw [decide_eq_false h1]; rfl
  have hcov_b : CoverInv b (fun c r => r < cfg.boardH ∧ C2.testBit (idx19 c.val r) = true) :=
    fun c r ⟨hr, hC2⟩ hw => coverInv_of_matches5 ctx.cf ctx.m ctx.Bocc c r ⟨hr, hC2_sub _ hC2⟩ hw
  have hQ_ow : ∀ c : Fin 7, c.val ≠ m → ∀ r < cfg.boardH,
      (ownCol19Y cfg c.val (colH (stateHF s175) c.val) (colF (stateHF s175) c.val) (py c)).testBit (idx19 c.val r) = true →
      Q.testBit (idx19 c.val r) = true := by
    intro c hne r hr how
    have hr19 : r < 19 := Nat.lt_of_lt_of_le hr (Nat.le_trans ctx.cf.boardH_le17 (by decide))
    dsimp only [Q]; unfold mkPlan1Q; rw [testBit_lor, Bool.or_eq_true]; right
    let g : Nat → Nat := fun d => if hd : d < 7 then
      (if Nat.beq d m then 0 else ownCol19Y cfg d (colH (stateHF s175) d) (colF (stateHF s175) d) (py ⟨d, hd⟩)) else 0
    have hg0 : ∀ d < 7, ∀ c' < 7, ∀ r' < 19, d ≠ c' → (g d).testBit (idx19 c' r') = false := by
      intro d hd c' hc' r' hr' hdne; dsimp only [g]; rw [dite_eq_left hd]
      split
      · exact Nat.zero_testBit _
      · exact ownCol19Y_other_zero ctx.cf d _ _ _ ⟨c', hc'⟩ r' hr' hdne
    change (Nat.lor (Nat.lor (Nat.lor (g 0) (g 1)) (Nat.lor (g 2) (g 3)))
                    (Nat.lor (Nat.lor (g 4) (g 5)) (g 6))).testBit (idx19 c.val r) = true
    rw [testBit_or7_cols g hg0 c r hr19]
    dsimp only [g]; rw [dite_eq_left c.isLt]
    have hbn : Nat.beq c.val m = false := by
      cases hb : Nat.beq c.val m
      · rfl
      · exact absurd (Nat.beq_eq.mp hb) hne
    rw [hbn]; exact how
  have hVV_ow : ∀ c : Fin 7, c.val ≠ m → ∀ r < cfg.boardH,
      (Nat.land (ownCol19Y cfg c.val (colH (stateHF s175) c.val) (colF (stateHF s175) c.val) (py c))
                (nextCellCol19 cfg.boardH c.val (colH (stateHF s175) c.val))).testBit (idx19 c.val r) = true →
      VV.testBit (idx19 c.val r) = true := by
    intro c hne r hr hv
    have hr19 : r < 19 := Nat.lt_of_lt_of_le hr (Nat.le_trans ctx.cf.boardH_le17 (by decide))
    dsimp only [VV]; unfold mkPlan1VV; rw [testBit_lor, Bool.or_eq_true]; right
    let g : Nat → Nat := fun d => if hd : d < 7 then
      (if Nat.beq d m then 0 else Nat.land (ownCol19Y cfg d (colH (stateHF s175) d) (colF (stateHF s175) d) (py ⟨d, hd⟩))
                                           (nextCellCol19 cfg.boardH d (colH (stateHF s175) d))) else 0
    have hg0 : ∀ d < 7, ∀ c' < 7, ∀ r' < 19, d ≠ c' → (g d).testBit (idx19 c' r') = false := by
      intro d hd c' hc' r' hr' hdne; dsimp only [g]; rw [dite_eq_left hd]
      split
      · exact Nat.zero_testBit _
      · rw [testBit_land, ownCol19Y_other_zero ctx.cf d _ _ _ ⟨c', hc'⟩ r' hr' hdne]; rfl
    change (Nat.lor (Nat.lor (Nat.lor (g 0) (g 1)) (Nat.lor (g 2) (g 3)))
                    (Nat.lor (Nat.lor (g 4) (g 5)) (g 6))).testBit (idx19 c.val r) = true
    rw [testBit_or7_cols g hg0 c r hr19]
    dsimp only [g]; rw [dite_eq_left c.isLt]
    have hbn : Nat.beq c.val m = false := by
      cases hb : Nat.beq c.val m
      · rfl
      · exact absurd (Nat.beq_eq.mp hb) hne
    rw [hbn]; exact hv
  have hinv : PlanInv H cfg (stateB s175) (stateHF s175) C2 U1 (Nat.lor bothBase (Nat.shiftLeft 1 m)) frz Q VV fm_fin b := by
    refine ⟨ctx.cf, ctx.Bocc, ctx.cv, hC2_sub, ctx.m.valid, ctx.m.turn_white, ctx.m.exact_below,
            ?_, hcan, hcov_b, ?_, ?_, ?_⟩
    · intro c r hr hBf
      have hr19 : r < 19 := Nat.lt_trans hr (Nat.lt_trans (colH_lt _ _) (by decide))
      dsimp only [VV]; unfold mkPlan1VV; rw [testBit_lor, testBit_lor, Bool.or_eq_true, Bool.or_eq_true]; left; left
      rw [testBit_W_eq ctx.Bocc c r hr19, decide_eq_true_eq]; exact ⟨hr, hBf⟩
    · intro c r hr hw
      have hr19 : r < 19 := Nat.lt_of_lt_of_le hr (Nat.le_trans ctx.cf.boardH_le17 (by decide))
      by_cases hlt : r < colH (stateHF s175) c.val
      · dsimp only [Q]; unfold mkPlan1Q; rw [testBit_lor, testBit_lor, Bool.or_eq_true, Bool.or_eq_true]; left; left
        rw [testBit_W_eq ctx.Bocc c r hr19, decide_eq_true_eq]
        exact ⟨hlt, (ctx.m.exact_below c r hlt).2.mp hw⟩
      · by_cases hcm : c = fm_fin
        · subst hcm
          have hbd := stone_bound _ _ _ hw
          have hfm_val : fm_fin.val = m := rfl
          rw [hfm_val] at hlt; omega
        · exact hQ_ow c (fun h => hcm (Fin.ext h)) r hr (existing_white_in_ow ctx hblk c r (by omega) hr hw)
    · intro c
      by_cases hcm : c = fm_fin
      · subst hcm
        have hfm_val : fm_fin.val = m := rfl
        have hfrz_m : frz.testBit fm_fin.val = false := by
          dsimp only [frz]; rw [testBit_mkPlanFrz, hfm_val, isOddN_eq_mod, decide_eq_false (by omega)]; simp
        have hboth_m : (Nat.lor bothBase (Nat.shiftLeft 1 m)).testBit fm_fin.val = true := by
          rw [testBit_lor, testBit_pow2, hfm_val]; simp
        have hUm_eq : U1 fm_fin = Nat.shiftLeft (rangeMask (colH (stateHF s175) fm_fin.val) y) (Nat.mul 19 fm_fin.val) := by
          dsimp only [U1]; unfold mkPlan1U; rw [hfm_val, Nat.beq_refl]; rfl
        have hhm19 : colH (stateHF s175) m < 19 := by omega
        have hhm1_19 : colH (stateHF s175) m + 1 < 19 := by omega
        refine .mode1Active hboth_m hfrz_m hhm_ev (by rw [hbm_len, hfm_val]; exact Nat.le_refl _)
          (by rw [hbm_len, hfm_val]; simp) (claimeven_of_eq hbm_len) y hy_ge hy_lt hy_ev hy_rf
          (by rw [hbm_len]; omega) hC2_ym1 ?_ ?_ ?_ ?_ hUm_eq
        · intro r hr1 hr2 hr3
          dsimp only [Q]; unfold mkPlan1Q; rw [testBit_lor, testBit_lor, Bool.or_eq_true, Bool.or_eq_true]; left; right
          change (mkPlan1Mine (stateHF s175) m y).testBit (idx19 m r) = true
          rw [hmine_bit r (by omega), decide_eq_true_eq]; exact Or.inl ⟨hr1, hr2, hr3⟩
        · dsimp only [Q]; unfold mkPlan1Q; rw [testBit_lor, testBit_lor, Bool.or_eq_true, Bool.or_eq_true]; left; right
          change (mkPlan1Mine (stateHF s175) m y).testBit (idx19 m (y - 1)) = true
          rw [hmine_bit (y - 1) (by omega), decide_eq_true_eq]; exact Or.inr rfl
        · dsimp only [VV]; unfold mkPlan1VV; rw [testBit_lor, testBit_lor, Bool.or_eq_true, Bool.or_eq_true]; left; right
          change (Nat.land (mkPlan1Mine (stateHF s175) m y) _).testBit (idx19 m (colH (stateHF s175) m)) = true
          rw [testBit_land, hmine_bit _ hhm19, testBit_lor, testBit_pow2]
          rw [decide_eq_true (Or.inl ⟨Nat.le_refl _, by omega, hhm_ev⟩),
              decide_eq_true (show idx19 m (colH (stateHF s175) m) = Nat.add (Nat.mul 19 m) (colH (stateHF s175) m) from rfl)]
          rfl
        · intro hy2_eq
          dsimp only [VV]; unfold mkPlan1VV; rw [testBit_lor, testBit_lor, Bool.or_eq_true, Bool.or_eq_true]; left; right
          change (Nat.land (mkPlan1Mine (stateHF s175) m y) _).testBit (idx19 m (colH (stateHF s175) m + 1)) = true
          rw [testBit_land, hmine_bit _ hhm1_19, testBit_lor, testBit_pow2, testBit_pow2]
          have hy2' : y = colH (stateHF s175) m + 2 := hy2_eq
          rw [decide_eq_true (Or.inr (by omega)),
              decide_eq_true (show idx19 m (colH (stateHF s175) m + 1) = Nat.add (Nat.mul 19 m) (Nat.add (colH (stateHF s175) m) 1) from rfl)]
          simp
      · have hne : c.val ≠ m := fun h => hcm (Fin.ext h)
        have hbn : Nat.beq m c.val = false := by
          cases hb : Nat.beq m c.val
          · rfl
          · exact absurd (Nat.beq_eq.mp hb).symm hne
        exact std_planColState ctx hblk C2 U1 (Nat.lor bothBase (Nat.shiftLeft 1 m)) frz Q VV c
          (by rw [testBit_lor, testBit_pow2, decide_eq_false hne, Bool.or_false])
          (fun h => h) (by dsimp only [U1]; unfold mkPlan1U; rw [hbn]; rfl) (hQ_ow c hne) (hVV_ow c hne)
    · right
      exact ⟨by rw [testBit_lor, testBit_pow2]; simp [fm_fin], hhm_ev⟩
  exact tempoCheck_sound (7 * H - totalStones b) 4
    (Nat.lor bothBase (Nat.shiftLeft 1 m)) frz Q VV b (Nat.le_refl _) htc hinv hnow

/-- **Soundness of `checkPlan5`** (both Mode 0 and Mode 1, both `fixedH = true` and `fixedH = false`). -/
private theorem checkPlan5_sound {H : Nat} {cfg : C5Cfg} {s175 : Nat}
    {py : Fin 7 → Nat} {b : Board} {planBits : Nat}
    (ctx : StepCtx H cfg s175 py b)
    (hnow : ¬ HasFour H b .white)
    (hplan :
      let B := stateB s175
      let hf := stateHF s175
      let W := Nat.xor (occMask hf) B
      let C := mkC cfg B hf
      checkPlan5 cfg B W hf C
        (colH hf 0) (colH hf 1) (colH hf 2) (colH hf 3) (colH hf 4) (colH hf 5) (colH hf 6)
        (colF hf 0) (colF hf 1) (colF hf 2) (colF hf 3) (colF hf 4) (colF hf 5) (colF hf 6)
        (py 0) (py 1) (py 2) (py 3) (py 4) (py 5) (py 6)
        (ownCol19Y cfg 0 (colH hf 0) (colF hf 0) (py 0))
        (ownCol19Y cfg 1 (colH hf 1) (colF hf 1) (py 1))
        (ownCol19Y cfg 2 (colH hf 2) (colF hf 2) (py 2))
        (ownCol19Y cfg 3 (colH hf 3) (colF hf 3) (py 3))
        (ownCol19Y cfg 4 (colH hf 4) (colF hf 4) (py 4))
        (ownCol19Y cfg 5 (colH hf 5) (colF hf 5) (py 5))
        (ownCol19Y cfg 6 (colH hf 6) (colF hf 6) (py 6))
        planBits = true) :
    Won H b := by
  by_cases hblk : HasFour H b .black
  · exact won_of_hasFour_black hblk hnow
  · dsimp only at hplan
    unfold checkPlan5 at hplan
    dsimp only at hplan
    generalize hmode_eq : Nat.land planBits 1 = mode at hplan
    generalize hm_eq : Nat.land (Nat.shiftRight planBits 1) 7 = m at hplan
    generalize hy_eq : Nat.land (Nat.shiftRight planBits 4) 15 = y at hplan
    clear hmode_eq hm_eq hy_eq
    have hm_lt : m < 7 := by
      cases hle : Nat.ble 7 m
      · exact nat_ble_false hle
      · rw [hle] at hplan; simp at hplan
    have hble_m : Nat.ble 7 m = false := by
      cases hb : Nat.ble 7 m
      · rfl
      · have := nat_ble_true hb; omega
    rw [hble_m] at hplan
    simp only [Bool.false_eq_true, ↓reduceIte] at hplan
    cases hmode : Nat.beq mode 0
    · rw [hmode] at hplan; simp only [Bool.false_eq_true, ↓reduceIte] at hplan
      have hbad_f : (!(Nat.beq (colF (stateHF s175) m) 0) || Nat.ble cfg.cap (colH (stateHF s175) m) ||
          isOddN (colH (stateHF s175) m) || Nat.ble y (Nat.add (colH (stateHF s175) m) 1) ||
          Nat.ble cfg.lowH y || isOddN y ||
          !(realFourLit (Nat.lor (stateB s175) (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 m) y))))) = false := by
        cases hcond : (!(Nat.beq (colF (stateHF s175) m) 0) || Nat.ble cfg.cap (colH (stateHF s175) m) ||
            isOddN (colH (stateHF s175) m) || Nat.ble y (Nat.add (colH (stateHF s175) m) 1) ||
            Nat.ble cfg.lowH y || isOddN y ||
            !(realFourLit (Nat.lor (stateB s175) (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 m) y)))))
        · rfl
        · rw [hcond] at hplan; cases hplan
      rw [hbad_f] at hplan; simp only [Bool.false_eq_true, ↓reduceIte] at hplan
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hbad_f
      have hfm0 : colF (stateHF s175) m = 0 := Nat.beq_eq.mp hbad_f.1.1.1.1.1.1
      have hhm_lt : colH (stateHF s175) m < cfg.cap := nat_ble_false hbad_f.1.1.1.1.1.2
      have hhm_ev : colH (stateHF s175) m % 2 = 0 := by
        have := hbad_f.1.1.1.1.2; rw [isOddN_eq_mod, decide_eq_false_iff_not] at this; omega
      have hy_ge : colH (stateHF s175) m + 2 ≤ y := by
        have := nat_ble_false hbad_f.1.1.1.2; change colH (stateHF s175) m + 1 < y at this; omega
      have hy_lt : y < cfg.lowH := nat_ble_false hbad_f.1.1.2
      have hy_ev : y % 2 = 0 := by
        have := hbad_f.1.2; rw [isOddN_eq_mod, decide_eq_false_iff_not] at this; omega
      have hy_rf : realFourLit (Nat.lor (stateB s175) (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 m) y))) = true :=
        hbad_f.2
      change (if canLit (mkPlan1Q cfg (Nat.xor (occMask (stateHF s175)) (stateB s175)) (stateHF s175) m y py)
                        (mkPlan1VV cfg (Nat.xor (occMask (stateHF s175)) (stateB s175)) (stateHF s175) m y py)
                        (mkPlan1C2 (mkC cfg (stateB s175) (stateHF s175)) m y) = true then false
              else tempoCheck cfg (stateHF s175)
                (mkPlan1U cfg (stateHF s175) m y 0) (mkPlan1U cfg (stateHF s175) m y 1)
                (mkPlan1U cfg (stateHF s175) m y 2) (mkPlan1U cfg (stateHF s175) m y 3)
                (mkPlan1U cfg (stateHF s175) m y 4) (mkPlan1U cfg (stateHF s175) m y 5)
                (mkPlan1U cfg (stateHF s175) m y 6)
                (mkPlan1C2 (mkC cfg (stateB s175) (stateHF s175)) m y) 4
                (Nat.lor (Nat.sub (mkPlanOdd (stateHF s175)) (mkPlanFrz (stateHF s175) py)) (Nat.shiftLeft 1 m))
                (mkPlanFrz (stateHF s175) py)
                (mkPlan1Q cfg (Nat.xor (occMask (stateHF s175)) (stateB s175)) (stateHF s175) m y py)
                (mkPlan1VV cfg (Nat.xor (occMask (stateHF s175)) (stateB s175)) (stateHF s175) m y py)) = true at hplan
      cases hcan1 : canLit (mkPlan1Q cfg (Nat.xor (occMask (stateHF s175)) (stateB s175)) (stateHF s175) m y py)
                           (mkPlan1VV cfg (Nat.xor (occMask (stateHF s175)) (stateB s175)) (stateHF s175) m y py)
                           (mkPlan1C2 (mkC cfg (stateB s175) (stateHF s175)) m y)
      · rw [hcan1] at hplan; simp only [Bool.false_eq_true, ↓reduceIte] at hplan
        rw [canLit_eq] at hcan1
        exact checkPlan5_mode1_sound ctx hnow hblk hm_lt hfm0 hhm_lt hhm_ev hy_ge hy_lt hy_ev hy_rf hcan1 hplan
      · rw [hcan1] at hplan; cases hplan
    · rw [hmode] at hplan; simp only [↓reduceIte] at hplan
      have hfrz_ne0 : Nat.beq (Nat.land (mkPlanFrz (stateHF s175) py) (Nat.shiftLeft 1 m)) 0 = false := by
        cases h0 : Nat.beq (Nat.land (mkPlanFrz (stateHF s175) py) (Nat.shiftLeft 1 m)) 0
        · rfl
        · change (if Nat.beq (Nat.land (mkPlanFrz (stateHF s175) py) (Nat.shiftLeft 1 m)) 0 = true then false else _) = true at hplan
          rw [h0] at hplan; cases hplan
      change (if Nat.beq (Nat.land (mkPlanFrz (stateHF s175) py) (Nat.shiftLeft 1 m)) 0 = true then false
              else !(canLit (mkPlan0P cfg (Nat.xor (occMask (stateHF s175)) (stateB s175)) (stateHF s175) py)
                            (mkPlan0V cfg (Nat.xor (occMask (stateHF s175)) (stateB s175)) (stateHF s175) py)
                            (mkC cfg (stateB s175) (stateHF s175))) &&
                   tempoCheck cfg (stateHF s175)
                     (flipOwnCol19 cfg 0 (colH (stateHF s175) 0)) (flipOwnCol19 cfg 1 (colH (stateHF s175) 1))
                     (flipOwnCol19 cfg 2 (colH (stateHF s175) 2)) (flipOwnCol19 cfg 3 (colH (stateHF s175) 3))
                     (flipOwnCol19 cfg 4 (colH (stateHF s175) 4)) (flipOwnCol19 cfg 5 (colH (stateHF s175) 5))
                     (flipOwnCol19 cfg 6 (colH (stateHF s175) 6)) (mkC cfg (stateB s175) (stateHF s175)) 4
                     (Nat.sub (mkPlanOdd (stateHF s175)) (mkPlanFrz (stateHF s175) py))
                     (Nat.sub (mkPlanFrz (stateHF s175) py) (Nat.shiftLeft 1 m))
                     (mkPlan0P cfg (Nat.xor (occMask (stateHF s175)) (stateB s175)) (stateHF s175) py)
                     (mkPlan0V cfg (Nat.xor (occMask (stateHF s175)) (stateB s175)) (stateHF s175) py)) = true at hplan
      rw [hfrz_ne0] at hplan
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hplan
      exact checkPlan5_mode0_sound ctx hnow hblk hm_lt hfrz_ne0 (by rw [← canLit_eq]; exact hplan.1) hplan.2

/-! ## Section 7: `tag = 2` (`applySealMask`, `stepActionCol`, `check5Step`) Soundness -/

private theorem applySealMask_go_spec :
    ∀ (n cur rem sHF : Nat),
      n ≤ 7 →
      (∀ i, 42 ≤ i → cur.testBit i = false) →
      applySealMask.go n cur rem = some sHF →
      (∀ i, 42 ≤ i → sHF.testBit i = false) ∧
      (∀ c : Fin 7, colH sHF c.val = colH cur c.val ∧
        (colF sHF c.val = colF cur c.val ∨ (colF cur c.val = 0 ∧ colF sHF c.val = 3)))
  | 0, cur, _, sHF, _, hhi, h => by
      simp only [applySealMask.go, Option.some.injEq] at h
      subst h
      exact ⟨hhi, fun c => ⟨rfl, Or.inl rfl⟩⟩
  | c' + 1, cur, rem, sHF, hle, hhi, h => by
      unfold applySealMask.go at h
      cases hrem : Nat.beq (Nat.land rem 1) 1
      · rw [hrem] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        exact applySealMask_go_spec c' cur (Nat.shiftRight rem 1) sHF (by omega) hhi h
      · rw [hrem] at h; simp only [↓reduceIte] at h
        cases hf0 : Nat.beq (colF cur (Nat.sub 6 c')) 0
        · rw [hf0] at h; cases h
        · rw [hf0] at h; simp only [↓reduceIte] at h
          have hf0_eq : colF cur (Nat.sub 6 c') = 0 := Nat.beq_eq.mp hf0
          have hidx_lt : Nat.sub 6 c' < 7 := by change 6 - c' < 7; omega
          have hhi' := setColHF_high_zero hidx_lt (colH_lt cur (Nat.sub 6 c')) (by decide : 3 < 4) hhi
          obtain ⟨hs_hi, hs_col⟩ :=
            applySealMask_go_spec c' (setColHF cur (Nat.sub 6 c') (colH cur (Nat.sub 6 c')) 3)
              (Nat.shiftRight rem 1) sHF (by omega) hhi' h
          refine ⟨hs_hi, fun c => ?_⟩
          obtain ⟨hH, hF⟩ := hs_col c
          by_cases hce : c.val = Nat.sub 6 c'
          · rw [hce, colH_setColHF_eq (colH_lt cur _) (by decide : 3 < 4)] at hH
            rw [hce, colF_setColHF_eq (colH_lt cur _) (by decide : 3 < 4)] at hF
            rw [hce, hf0_eq]
            rcases hF with hF3 | ⟨h30, _⟩
            · exact ⟨hH, Or.inr ⟨rfl, hF3⟩⟩
            · omega
          · rw [colH_setColHF_ne hce (colH_lt cur _) (by decide : 3 < 4)] at hH
            rw [colF_setColHF_ne hce (colH_lt cur _) (by decide : 3 < 4)] at hF
            exact ⟨hH, hF⟩

private theorem applySealMask_spec {rHF sealM sHF : Nat}
    (hhi : ∀ i, 42 ≤ i → rHF.testBit i = false)
    (h : applySealMask rHF sealM = some sHF) :
    (∀ i, 42 ≤ i → sHF.testBit i = false) ∧
    (∀ c : Fin 7, colH sHF c.val = colH rHF c.val ∧
      (colF sHF c.val = colF rHF c.val ∨ (colF rHF c.val = 0 ∧ colF sHF c.val = 3))) := by
  unfold applySealMask at h
  cases h0 : Nat.beq sealM 0
  · rw [h0] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact applySealMask_go_spec 7 rHF sealM sHF (Nat.le_refl _) hhi h
  · rw [h0] at h; simp only [↓reduceIte, Option.some.injEq] at h
    subst h
    exact ⟨hhi, fun _ => ⟨rfl, Or.inl rfl⟩⟩

private theorem applySealMask_matches5 {H : Nat} {cfg : C5Cfg} {rB rHF sealM sHF : Nat} {b : Board}
    (hrB : ∀ i, 133 ≤ i → rB.testBit i = false)
    (hrHF : ∀ i, 42 ≤ i → rHF.testBit i = false)
    (hseal : applySealMask rHF sealM = some sHF)
    (hm : Matches5 H cfg (packState175 rB rHF) b) :
    Matches5 H cfg (packState175 rB sHF) b := by
  obtain ⟨hs_hi, hs_col⟩ := applySealMask_spec hrHF hseal
  have hB1 : stateB (packState175 rB rHF) = rB := stateB_packState175 hrB
  have hB2 : stateB (packState175 rB sHF) = rB := stateB_packState175 hrB
  have hHF1 : stateHF (packState175 rB rHF) = rHF := stateHF_packState175 hrB hrHF
  have hHF2 : stateHF (packState175 rB sHF) = sHF := stateHF_packState175 hrB hs_hi
  refine ⟨hm.valid, hm.turn_white, ?_, ?_, ?_⟩
  · intro c; rw [hHF2, (hs_col c).1]; have := hm.height_ge c; rwa [hHF1] at this
  · intro c r hr
    rw [hB2]; rw [hHF2, (hs_col c).1] at hr
    have := hm.exact_below c r (by rwa [hHF1])
    rwa [hB1] at this
  · intro c
    have hcs := hm.col_sem c; dsimp only at hcs ⊢
    rw [hHF1] at hcs; rw [hHF2, (hs_col c).1]
    rcases (hs_col c).2 with hFeq | ⟨hF0, hF3⟩
    · rw [hFeq]; exact hcs
    · rw [hF0] at hcs; rw [hF3]
      simp only at hcs ⊢
      by_cases hlt : colH rHF c.val < cfg.cap
      · rw [ite_eq_left hlt] at hcs
        exact ⟨by rw [hcs]; simp, claimeven_of_eq hcs⟩
      · rw [ite_eq_right hlt] at hcs; exact hcs

private theorem check5Step_colValid5 {dag : C5Dag} {i s175 ps ps' : Nat}
    (h : check5Step dag i s175 ps = some ps') (c : Fin 7) :
    colValid5 dag.cfg (colH (stateHF s175) c.val) (colF (stateHF s175) c.val) = true := by
  unfold check5Step at h
  dsimp only at h
  change (if !(Nat.beq (Nat.land (stateB s175) (occMask (stateHF s175))) (stateB s175) &&
               colValid5 dag.cfg (colH (stateHF s175) 0) (colF (stateHF s175) 0) &&
               colValid5 dag.cfg (colH (stateHF s175) 1) (colF (stateHF s175) 1) &&
               colValid5 dag.cfg (colH (stateHF s175) 2) (colF (stateHF s175) 2) &&
               colValid5 dag.cfg (colH (stateHF s175) 3) (colF (stateHF s175) 3) &&
               colValid5 dag.cfg (colH (stateHF s175) 4) (colF (stateHF s175) 4) &&
               colValid5 dag.cfg (colH (stateHF s175) 5) (colF (stateHF s175) 5) &&
               colValid5 dag.cfg (colH (stateHF s175) 6) (colF (stateHF s175) 6)) then none
          else _) = some ps' at h
  have hcond : (Nat.beq (Nat.land (stateB s175) (occMask (stateHF s175))) (stateB s175) &&
               colValid5 dag.cfg (colH (stateHF s175) 0) (colF (stateHF s175) 0) &&
               colValid5 dag.cfg (colH (stateHF s175) 1) (colF (stateHF s175) 1) &&
               colValid5 dag.cfg (colH (stateHF s175) 2) (colF (stateHF s175) 2) &&
               colValid5 dag.cfg (colH (stateHF s175) 3) (colF (stateHF s175) 3) &&
               colValid5 dag.cfg (colH (stateHF s175) 4) (colF (stateHF s175) 4) &&
               colValid5 dag.cfg (colH (stateHF s175) 5) (colF (stateHF s175) 5) &&
               colValid5 dag.cfg (colH (stateHF s175) 6) (colF (stateHF s175) 6)) = true := by
    cases hc : (Nat.beq (Nat.land (stateB s175) (occMask (stateHF s175))) (stateB s175) &&
               colValid5 dag.cfg (colH (stateHF s175) 0) (colF (stateHF s175) 0) &&
               colValid5 dag.cfg (colH (stateHF s175) 1) (colF (stateHF s175) 1) &&
               colValid5 dag.cfg (colH (stateHF s175) 2) (colF (stateHF s175) 2) &&
               colValid5 dag.cfg (colH (stateHF s175) 3) (colF (stateHF s175) 3) &&
               colValid5 dag.cfg (colH (stateHF s175) 4) (colF (stateHF s175) 4) &&
               colValid5 dag.cfg (colH (stateHF s175) 5) (colF (stateHF s175) 5) &&
               colValid5 dag.cfg (colH (stateHF s175) 6) (colF (stateHF s175) 6))
    · rw [hc] at h; simp at h
    · rfl
  simp only [Bool.and_eq_true] at hcond
  exact fin7_cases (P := fun c => colValid5 dag.cfg (colH (stateHF s175) c.val) (colF (stateHF s175) c.val) = true)
    hcond.1.1.1.1.1.1.2 hcond.1.1.1.1.1.2 hcond.1.1.1.1.2
    hcond.1.1.1.2 hcond.1.1.2 hcond.1.2 hcond.2 c

private theorem colValid5_zero_one_false {cfg : C5Cfg} {H : Nat} (cf : CfgFacts cfg H) :
    colValid5 cfg 0 1 = false := by
  unfold colValid5
  cases hfx : cfg.fixedH
  · simp only [Bool.false_eq_true, ↓reduceIte]; rfl
  · simp only [↓reduceIte]
    cases hb : Nat.beq 0 cfg.cap
    · rfl
    · have := Nat.beq_eq.mp hb; have := cf.cap_ge6; omega

private theorem impossible_child_colH0_colF1 {dag : C5Dag} {H childIdx rB rHF sealM sHF : Nat}
    {mir : Bool} {c : Fin 7}
    (cf : CfgFacts dag.cfg H)
    (hrB : ∀ i, 133 ≤ i → rB.testBit i = false)
    (hrHF : ∀ i, 42 ≤ i → rHF.testBit i = false)
    (hseal : applySealMask rHF sealM = some sHF)
    (hH0 : colH rHF c.val = 0) (hF1 : colF rHF c.val = 1)
    (hstep : ∀ s', s' = (if mir then mirrorState175 (packState175 rB sHF) else packState175 rB sHF) →
      s' ≠ 0 → ∃ ps0 ps1, check5Step dag childIdx s' ps0 = some ps1) :
    False := by
  obtain ⟨hs_hi, hs_col⟩ := applySealMask_spec hrHF hseal
  have hH_s : colH sHF c.val = 0 := by rw [(hs_col c).1, hH0]
  have hF_s : colF sHF c.val = 1 := by
    rcases (hs_col c).2 with heq | ⟨h0, _⟩
    · rw [heq, hF1]
    · rw [hF1] at h0; cases h0
  let exp175 := packState175 rB sHF
  have hHF_exp : stateHF exp175 = sHF := stateHF_packState175 hrB hs_hi
  let expMatch := if mir then mirrorState175 exp175 else exp175
  let d : Fin 7 := if mir then c.rev else c
  have hHd : colH (stateHF expMatch) d.val = 0 ∧ colF (stateHF expMatch) d.val = 1 := by
    cases mir
    · simp only [expMatch, d, Bool.false_eq_true, ↓reduceIte, hHF_exp]; exact ⟨hH_s, hF_s⟩
    · simp only [expMatch, d, ↓reduceIte]
      have hm_hf : stateHF (mirrorState175 exp175) = mirrorHF (stateHF exp175) := by
        unfold mirrorState175
        exact stateHF_packState175 (mirrorB19_high_zero _) (mirrorHF_high_zero _)
      rw [hm_hf, hHF_exp, colH_mirrorHF sHF c.rev, colF_mirrorHF sHF c.rev, Fin.rev_rev]
      exact ⟨hH_s, hF_s⟩
  have hne0 : expMatch ≠ 0 := by
    intro hz
    have := hHd.2; rw [hz] at this; unfold stateHF colF at this; simp at this
  obtain ⟨ps0, ps1, hchk⟩ := hstep expMatch rfl hne0
  have hcv := check5Step_colValid5 hchk d
  rw [hHd.1, hHd.2, colValid5_zero_one_false cf] at hcv
  cases hcv

private theorem colExtraVDef_zero_of_P_zero {cfg : C5Cfg} {H : Nat} (cf : CfgFacts cfg H)
    (c h f py : Nat) (h0 : colExtraPDef cfg c h f py = 0) :
    colExtraVDef cfg c h f py = 0 := by
  unfold colExtraPDef at h0
  unfold colExtraVDef
  cases hse : isSealed5 cfg.cap h f
  · rw [hse] at h0; simp only [Bool.not_false, ↓reduceIte] at h0
    have hbit := congrArg (fun x => x.testBit (Nat.add (Nat.mul 19 c) h)) h0
    rw [testBit_pow2, Nat.zero_testBit] at hbit
    simp at hbit
  · rw [hse] at h0; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h0 ⊢
    cases hcV : (cfg.fixedH && isLive5 f && isOddN h && Nat.beq h (Nat.sub cfg.cap 1) && Nat.beq py 0)
    · rfl
    · simp only [Bool.and_eq_true] at hcV
      have heq : h = cfg.cap - 1 := Nat.beq_eq.mp hcV.1.2
      have hle : h + 1 ≤ cfg.cap := by have := cf.cap_ge6; omega
      have hcP : (cfg.fixedH && isLive5 f && isOddN h && Nat.ble (Nat.add h 1) cfg.cap && Nat.beq py 0) = true := by
        rw [hcV.1.1.1.1, hcV.1.1.1.2, hcV.1.1.2, Nat.ble_eq_true_of_le hle, hcV.2]; rfl
      rw [hcP] at h0; simp only [↓reduceIte] at h0
      have hbit := congrArg (fun x => x.testBit (Nat.add (Nat.mul 19 c) (Nat.sub cfg.cap 1))) h0
      rw [testBit_pow2, Nat.zero_testBit] at hbit
      simp at hbit

private theorem nat_lor_zero (x : Nat) : Nat.lor x 0 = x := by
  apply Nat.eq_of_testBit_eq; intro i; rw [testBit_lor, Nat.zero_testBit, Bool.or_false]

private theorem safeAll_extract {H : Nat} {cfg : C5Cfg} {s175 : Nat} {py : Fin 7 → Nat}
    (cf : CfgFacts cfg H)
    (hsafe :
      let B := stateB s175
      let hf := stateHF s175
      let W := Nat.xor (occMask hf) B
      let C := mkC cfg B hf
      let WP := mkWP cfg W hf py
      let WV := mkWV cfg W hf py
      let xp (c : Fin 7) := colExtraPDef cfg c.val (colH hf c.val) (colF hf c.val) (py c)
      let xv (c : Fin 7) := colExtraVDef cfg c.val (colH hf c.val) (colF hf c.val) (py c)
      let exP := Nat.lor (Nat.lor (Nat.lor (xp 0) (xp 1)) (Nat.lor (xp 2) (xp 3)))
                         (Nat.lor (Nat.lor (xp 4) (xp 5)) (xp 6))
      let exV := Nat.lor (Nat.lor (Nat.lor (xv 0) (xv 1)) (Nat.lor (xv 2) (xv 3)))
                         (Nat.lor (Nat.lor (xv 4) (xv 5)) (xv 6))
      (if !(canLit (Nat.lor WP exP) (Nat.lor WV exV) C) then true
       else if canLit WP WV C then false
       else
         let safe1 (c : Fin 7) : Bool :=
           if Nat.beq (xp c) 0 then true else !(canLit (Nat.lor WP (xp c)) (Nat.lor WV (xv c)) C)
         safe1 0 && safe1 1 && safe1 2 && safe1 3 && safe1 4 && safe1 5 && safe1 6) = true) :
    ∀ w : Fin 7,
      canBitPar19
        (Nat.lor (mkWP cfg (Nat.xor (occMask (stateHF s175)) (stateB s175)) (stateHF s175) py)
                 (colExtraPDef cfg w.val (colH (stateHF s175) w.val) (colF (stateHF s175) w.val) (py w)))
        (Nat.lor (mkWV cfg (Nat.xor (occMask (stateHF s175)) (stateB s175)) (stateHF s175) py)
                 (colExtraVDef cfg w.val (colH (stateHF s175) w.val) (colF (stateHF s175) w.val) (py w)))
        (mkC cfg (stateB s175) (stateHF s175)) = false := by
  dsimp only at hsafe
  let WP := mkWP cfg (Nat.xor (occMask (stateHF s175)) (stateB s175)) (stateHF s175) py
  let WV := mkWV cfg (Nat.xor (occMask (stateHF s175)) (stateB s175)) (stateHF s175) py
  let C := mkC cfg (stateB s175) (stateHF s175)
  let xp : Fin 7 → Nat := fun c => colExtraPDef cfg c.val (colH (stateHF s175) c.val) (colF (stateHF s175) c.val) (py c)
  let xv : Fin 7 → Nat := fun c => colExtraVDef cfg c.val (colH (stateHF s175) c.val) (colF (stateHF s175) c.val) (py c)
  let exP := Nat.lor (Nat.lor (Nat.lor (xp 0) (xp 1)) (Nat.lor (xp 2) (xp 3)))
                     (Nat.lor (Nat.lor (xp 4) (xp 5)) (xp 6))
  let exV := Nat.lor (Nat.lor (Nat.lor (xv 0) (xv 1)) (Nat.lor (xv 2) (xv 3)))
                     (Nat.lor (Nat.lor (xv 4) (xv 5)) (xv 6))
  intro w
  cases hfast : canLit (Nat.lor WP exP) (Nat.lor WV exV) C
  · rw [canLit_eq] at hfast
    have hsubP : ∀ k, (Nat.lor WP (xp w)).testBit k = true → (Nat.lor WP exP).testBit k = true := by
      intro k hk
      rw [testBit_lor, Bool.or_eq_true] at hk ⊢
      rcases hk with h1 | h2
      · exact Or.inl h1
      · right; dsimp only [exP]; rw [testBit_or7]
        revert h2
        refine fin7_cases (P := fun w => (xp w).testBit k = true →
          ((xp 0).testBit k || (xp 1).testBit k || (xp 2).testBit k || (xp 3).testBit k ||
           (xp 4).testBit k || (xp 5).testBit k || (xp 6).testBit k) = true)
          (fun h => by rw [h]; simp only [Bool.true_or])
          (fun h => by rw [h]; simp only [Bool.or_true, Bool.true_or])
          (fun h => by rw [h]; simp only [Bool.or_true, Bool.true_or])
          (fun h => by rw [h]; simp only [Bool.or_true, Bool.true_or])
          (fun h => by rw [h]; simp only [Bool.or_true, Bool.true_or])
          (fun h => by rw [h]; simp only [Bool.or_true, Bool.true_or])
          (fun h => by rw [h]; simp only [Bool.or_true]) w
    have hsubV : ∀ k, (Nat.lor WV (xv w)).testBit k = true → (Nat.lor WV exV).testBit k = true := by
      intro k hk
      rw [testBit_lor, Bool.or_eq_true] at hk ⊢
      rcases hk with h1 | h2
      · exact Or.inl h1
      · right; dsimp only [exV]; rw [testBit_or7]
        revert h2
        refine fin7_cases (P := fun w => (xv w).testBit k = true →
          ((xv 0).testBit k || (xv 1).testBit k || (xv 2).testBit k || (xv 3).testBit k ||
           (xv 4).testBit k || (xv 5).testBit k || (xv 6).testBit k) = true)
          (fun h => by rw [h]; simp only [Bool.true_or])
          (fun h => by rw [h]; simp only [Bool.or_true, Bool.true_or])
          (fun h => by rw [h]; simp only [Bool.or_true, Bool.true_or])
          (fun h => by rw [h]; simp only [Bool.or_true, Bool.true_or])
          (fun h => by rw [h]; simp only [Bool.or_true, Bool.true_or])
          (fun h => by rw [h]; simp only [Bool.or_true, Bool.true_or])
          (fun h => by rw [h]; simp only [Bool.or_true]) w
    exact canBitPar19_mono hsubP hsubV hfast
  · change (if !(canLit (Nat.lor WP exP) (Nat.lor WV exV) C) then true
       else if canLit WP WV C then false
       else
         let safe1 (c : Fin 7) : Bool :=
           if Nat.beq (xp c) 0 then true else !(canLit (Nat.lor WP (xp c)) (Nat.lor WV (xv c)) C)
         safe1 0 && safe1 1 && safe1 2 && safe1 3 && safe1 4 && safe1 5 && safe1 6) = true at hsafe
    rw [hfast] at hsafe; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hsafe
    cases hbase : canLit WP WV C
    · rw [hbase] at hsafe; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hsafe
      have hw : (if Nat.beq (xp w) 0 = true then true else !(canLit (Nat.lor WP (xp w)) (Nat.lor WV (xv w)) C)) = true :=
        fin7_cases (P := fun c => (if Nat.beq (xp c) 0 = true then true else !(canLit (Nat.lor WP (xp c)) (Nat.lor WV (xv c)) C)) = true)
          hsafe.1.1.1.1.1.1 hsafe.1.1.1.1.1.2 hsafe.1.1.1.1.2
          hsafe.1.1.1.2 hsafe.1.1.2 hsafe.1.2 hsafe.2 w
      cases hz : Nat.beq (xp w) 0
      · rw [hz] at hw; simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hw
        rwa [← canLit_eq]
      · have hxp0 : xp w = 0 := Nat.beq_eq.mp hz
        have hxv0 : xv w = 0 := colExtraVDef_zero_of_P_zero cf _ _ _ _ hxp0
        change canBitPar19 (Nat.lor WP (xp w)) (Nat.lor WV (xv w)) C = false
        rw [hxp0, hxv0, nat_lor_zero, nat_lor_zero, ← canLit_eq]; exact hbase
    · rw [hbase] at hsafe; cases hsafe

private theorem stepActionCol_hadAct {dag : C5Dag} {H i s175 : Nat} {py : Fin 7 → Nat} {b : Board}
    {sym : Bool} {c : Fin 7} {ps ps' : Nat}
    (ctx : StepCtx H dag.cfg s175 py b)
    (hstep : stepActionCol dag i (stateB s175) (stateHF s175) sym c.val
               (colH (stateHF s175) c.val) (colF (stateHF s175) c.val) (py c) ps = some (true, ps')) :
    ¬ BoardFull H b := by
  unfold stepActionCol at hstep
  dsimp only at hstep
  let openAct := !(isSealed5 dag.cfg.cap (colH (stateHF s175) c.val) (colF (stateHF s175) c.val))
  let closeAct := !openAct && isLive5 (colF (stateHF s175) c.val) && isOddN (colH (stateHF s175) c.val) &&
    Nat.beq (py c) 0 && !(dag.cfg.fixedH && Nat.ble dag.cfg.cap (colH (stateHF s175) c.val))
  have hact : openAct = true ∨ closeAct = true := by
    cases ho : openAct
    · cases hc : closeAct
      · change (if !openAct && !closeAct then some (false, ps) else _) = some (true, ps') at hstep
        rw [ho, hc] at hstep; simp at hstep
      · exact Or.inr rfl
    · exact Or.inl rfl
  intro hfull
  have hlen : (b c).length = H := hfull c
  rcases hact with ho | hc
  · have hns : isSealed5 dag.cfg.cap (colH (stateHF s175) c.val) (colF (stateHF s175) c.val) = false := by
      dsimp only [openAct] at ho
      cases hs : isSealed5 dag.cfg.cap (colH (stateHF s175) c.val) (colF (stateHF s175) c.val)
      · rfl
      · rw [hs] at ho; cases ho
    obtain ⟨hf0, hlt⟩ := (isSealed5_iff dag.cfg.cap _ _).mp hns
    have hcs := ctx.m.col_sem c; dsimp only at hcs
    simp only [hf0, hlt, ↓reduceIte] at hcs
    have hcap_le_H : dag.cfg.cap ≤ H := by
      cases hfx : dag.cfg.fixedH
      · have := ctx.cf.univ_ge hfx; omega
      · have := ctx.cf.fixed_eq hfx; omega
    omega
  · simp only [closeAct, Bool.and_eq_true] at hc
    have hlv := (isLive5_iff (colF_lt (stateHF s175) c.val)).mp hc.1.1.1.2
    have hodd : colH (stateHF s175) c.val % 2 = 1 := by
      have := hc.1.1.2; rw [isOddN_eq_mod, decide_eq_true_eq] at this; exact this
    have hcs := ctx.m.col_sem c; dsimp only at hcs
    have hge := ctx.m.height_ge c
    have hHev := ctx.cf.H_even
    rcases hlv with hf0 | hf3
    · rw [hf0] at hcs; simp only at hcs
      by_cases hlt : colH (stateHF s175) c.val < dag.cfg.cap
      · rw [ite_eq_left hlt] at hcs; omega
      · rw [ite_eq_right hlt] at hcs; omega
    · rw [hf3] at hcs; simp only at hcs; omega

private theorem stepActionCol_play_win {dag : C5Dag} {H i s175 : Nat} {py : Fin 7 → Nat} {b : Board}
    {sym : Bool} {c : Fin 7} {a : Bool} {ps ps' : Nat}
    (ctx : StepCtx H dag.cfg s175 py b)
    (hstep : stepActionCol dag i (stateB s175) (stateHF s175) sym c.val
               (colH (stateHF s175) c.val) (colF (stateHF s175) c.val) (py c) ps = some (a, ps'))
    (hact : isSealed5 dag.cfg.cap (colH (stateHF s175) c.val) (colF (stateHF s175) c.val) = false ∨
            (isLive5 (colF (stateHF s175) c.val) = true ∧
             colH (stateHF s175) c.val % 2 = 1 ∧
             py c = 0 ∧
             ¬ (dag.cfg.fixedH = true ∧ dag.cfg.cap ≤ colH (stateHF s175) c.val) ∧
             (b c).length + 1 = H))
    (hnosym : !(sym && Nat.ble 4 c.val) = true)
    (hnow1 : ¬ HasFour H (play b c .white) .white)
    (hchild : ∀ childIdx < i,
      let s' := PTree.get175 dag.chunkLog dag.stateDepth dag.stateTree childIdx
      (s' ≠ 0 → ∃ ps0 ps1, check5Step dag childIdx s' ps0 = some ps1) ∧
      (∀ b', Matches5 H dag.cfg s' b' → ¬ HasFour H b' .white → Won H b')) :
    Won H (play b c .white) := by
  let cfg := dag.cfg
  let B := stateB s175
  let hf := stateHF s175
  let h := colH hf c.val
  let f := colF hf c.val
  let b1 := play b c .white
  have hhf_hi : ∀ k, 42 ≤ k → hf.testBit k = false := by
    intro k hk; dsimp only [hf]; rw [testBit_stateHF]; simp [show ¬ (k < 42) by omega]
  have hB_hi : ∀ k, 133 ≤ k → B.testBit k = false := by
    intro k hk; dsimp only [B]; rw [testBit_stateB]; simp [show ¬ (k < 133) by omega]
  unfold stepActionCol at hstep
  dsimp only at hstep
  let openAct := !(isSealed5 cfg.cap h f)
  let closeAct := !openAct && isLive5 f && isOddN h && Nat.beq (py c) 0 &&
    !(cfg.fixedH && Nat.ble cfg.cap h)
  have hcap16 : cfg.cap ≤ 16 := by
    have hcl : cfg.cap ≤ if cfg.fixedH = true then 16 else 12 := ctx.cf.cap_le
    cases hfx : cfg.fixedH <;> simp only [hfx, ↓reduceIte, Bool.false_eq_true] at hcl <;> omega
  have hcap_le_H : cfg.cap ≤ H := by
    dsimp only [cfg]
    cases hfx : dag.cfg.fixedH
    · have := ctx.cf.univ_ge hfx; omega
    · have := ctx.cf.fixed_eq hfx; omega
  have hopen_iff : openAct = true → f = 0 ∧ h < cfg.cap := by
    intro ho
    have hns : isSealed5 cfg.cap h f = false := by
      dsimp only [openAct] at ho; cases hs : isSealed5 cfg.cap h f
      · rfl
      · rw [hs] at ho; cases ho
    exact (isSealed5_iff cfg.cap _ _).mp hns
  have hev_hi : ∀ j, 19 ≤ j → (Nat.land evenColMask (rangeMask h cfg.cap)).testBit j = false := by
    intro j hj; rw [testBit_land, testBit_evenColMask, decide_eq_false (by omega)]; rfl
  have hact_bool : openAct = true ∨ (openAct = false ∧ closeAct = true ∧ (b c).length + 1 = H) := by
    rcases hact with hns | ⟨hlv, hodd, hpy0, hnfx, htop⟩
    · left; dsimp only [openAct]; rw [hns]; rfl
    · cases ho : openAct
      · right
        have hfx_b : (!(cfg.fixedH && Nat.ble cfg.cap h)) = true := by
          cases hfx : cfg.fixedH
          · rfl
          · simp only [Bool.true_and, Bool.not_eq_true']
            cases hle : Nat.ble cfg.cap h
            · rfl
            · exact absurd ⟨hfx, nat_ble_true hle⟩ hnfx
        refine ⟨rfl, ?_, htop⟩
        dsimp only [closeAct]
        rw [ho, hlv, isOddN_eq_mod, decide_eq_true hodd, hpy0, hfx_b]; rfl
      · exact Or.inl rfl
  have hno_skip1 : (!openAct && !closeAct) = false := by
    rcases hact_bool with ho | ⟨ho, hc, _⟩
    · rw [ho]; rfl
    · rw [ho, hc]; rfl
  have hno_skip2 : (sym && Nat.ble 4 c.val) = false := by
    cases hb : (sym && Nat.ble 4 c.val)
    · rfl
    · rw [hb] at hnosym; cases hnosym
  change (if !openAct && !closeAct then some (false, ps)
    else if sym && Nat.ble 4 c.val then some (true, ps)
    else _) = some (a, ps') at hstep
  rw [hno_skip1, hno_skip2] at hstep
  simp only [Bool.false_eq_true, ↓reduceIte] at hstep
  -- Legality and basic properties of b1
  have hleg_c : Legal H b c := by
    unfold Legal
    rcases hact_bool with ho | ⟨_, _, htop⟩
    · obtain ⟨hf0, hlt⟩ := hopen_iff ho
      have hcs := ctx.m.col_sem c; dsimp only at hcs
      dsimp only [cfg, hf, h, f] at hf0 hlt
      rw [hf0] at hcs; simp only at hcs; rw [ite_eq_left hlt] at hcs
      have hleH : dag.cfg.cap ≤ H := hcap_le_H
      change (b c).length < H; omega
    · omega
  have hval1 : Valid H b1 := valid_play ctx.m.valid hleg_c
  have htm1 : toMove b1 = .black := by
    change toMove (play b c .white) = .black; rw [toMove_play, ctx.m.turn_white]; rfl
  -- Define tB, tHF, fresh matching stepActionCol
  let tB := if openAct then B
    else if cfg.fixedH then Nat.lor B (Nat.shiftLeft (Nat.land evenColMask (rangeMask h cfg.cap)) (Nat.mul 19 c.val))
    else B
  let tHF := if openAct then setColHF hf c.val (Nat.add h 1) f
    else if cfg.fixedH then setColHF hf c.val cfg.cap 1
    else setColHF hf c.val h 1
  let fresh := if openAct && !cfg.fixedH && Nat.beq (Nat.add h 1) cfg.cap then c.val else 7
  -- Properties of tB: high bits 0, and every set bit is < cfg.lowH and black in b1
  have htB_hi : ∀ k, 133 ≤ k → tB.testBit k = false := by
    intro k hk; dsimp only [tB]
    split
    · exact hB_hi k hk
    · split
      · rw [testBit_lor, hB_hi k hk, Bool.false_or, testBit_shiftLeft]
        by_cases hge : Nat.mul 19 c.val ≤ k
        · rw [decide_eq_true hge, Bool.true_and, testBit_land, testBit_rangeMask]
          have hc7 := c.isLt
          have hnot : ¬ (h ≤ k - Nat.mul 19 c.val ∧ k - Nat.mul 19 c.val < cfg.cap) := by
            change ¬ (h ≤ k - 19 * c.val ∧ k - 19 * c.val < cfg.cap); omega
          rw [decide_eq_false hnot, Bool.and_false]
        · rw [decide_eq_false hge]; rfl
      · exact hB_hi k hk
  have htB_black : ∀ k, tB.testBit k = true →
      ∃ d : Fin 7, ∃ r' < cfg.lowH, k = idx19 d.val r' ∧ stone (b1 d) r' = some .black := by
    have hB_blk : ∀ k, B.testBit k = true →
        ∃ d : Fin 7, ∃ r' < cfg.lowH, k = idx19 d.val r' ∧ stone (b1 d) r' = some .black := by
      intro k hk
      have hocc : (occMask hf).testBit k = true := ctx.Bocc k hk
      have hk133 : k < 133 := Classical.byContradiction fun hge => by
        rw [hB_hi k (by omega)] at hk; cases hk
      let d : Fin 7 := ⟨k / 19, by omega⟩
      let r' := k % 19
      have hk_eq : k = idx19 d.val r' := by unfold idx19; dsimp only [d, r']; omega
      have hr19 : r' < 19 := Nat.mod_lt k (by decide)
      rw [hk_eq, testBit_occMask_idx19 hf d r' hr19, decide_eq_true_eq] at hocc
      have hrL : r' < cfg.lowH := Nat.lt_of_lt_of_le hocc (colValid5_le_lowH ctx.cf (ctx.cv d)).1
      have hst : stone (b d) r' = some .black := (ctx.m.exact_below d r' hocc).1.mpr (by rwa [← hk_eq])
      refine ⟨d, r', hrL, hk_eq, ?_⟩
      by_cases hdc : d = c
      · subst hdc; change stone (play b d .white d) r' = some .black
        rw [play_eq, stone_append, ite_eq_left (Nat.lt_of_lt_of_le hocc (ctx.m.height_ge d))]; exact hst
      · change stone (play b c .white d) r' = some .black
        rw [play_ne b c d .white hdc]; exact hst
    intro k hk; dsimp only [tB] at hk
    cases ho : openAct
    · rw [ho] at hk; simp only [Bool.false_eq_true, ↓reduceIte] at hk
      cases hfx : cfg.fixedH
      · rw [hfx] at hk; simp only [Bool.false_eq_true, ↓reduceIte] at hk; exact hB_blk k hk
      · rw [hfx] at hk; simp only [↓reduceIte, testBit_lor, Bool.or_eq_true] at hk
        rcases hk with hBk | hex
        · exact hB_blk k hBk
        · rw [testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, testBit_land,
              Bool.and_eq_true, testBit_evenColMask, testBit_rangeMask, decide_eq_true_eq,
              decide_eq_true_eq] at hex
          rcases hact_bool with ho' | ⟨_, hc, htop⟩
          · rw [ho] at ho'; cases ho'
          · simp only [closeAct, Bool.and_eq_true] at hc
            have hlv := (isLive5_iff (colF_lt hf c.val)).mp hc.1.1.1.2
            have hodd : h % 2 = 1 := by
              have := hc.1.1.2; rw [isOddN_eq_mod, decide_eq_true_eq] at this; exact this
            have hfe := ctx.cf.fixed_eq hfx
            let r' := k - Nat.mul 19 c.val
            have hge_k : 19 * c.val ≤ k := hex.1
            have hk_eq : k = idx19 c.val r' := by unfold idx19; dsimp only [r']; change k = 19 * c.val + (k - 19 * c.val); omega
            have hrL : r' < cfg.lowH := by rw [hfe.2.2]; exact hex.2.2.2
            have hcl_b : ClaimevenCol h (b c) := by
              have hcs := ctx.m.col_sem c; dsimp only at hcs
              rcases hlv with hf0 | hf3
              · rw [hf0] at hcs; simp only at hcs
                by_cases hlt : h < cfg.cap
                · rw [ite_eq_left hlt] at hcs; exact claimeven_of_eq hcs
                · rw [ite_eq_right hlt] at hcs; exact hcs.2
              · rw [hf3] at hcs; exact hcs.2
            have hlt_bc : r' < (b c).length := by
              have hr_lt_cap : r' < cfg.cap := hex.2.2.2
              have hcap_eq_H : cfg.cap = H := hfe.1.symm
              have hr_ev : r' % 2 = 0 := hex.2.1.2
              have hHev := ctx.cf.H_even
              omega
            have hst_b := hcl_b r' hlt_bc hex.2.2.1
            have hrodd : (r' - h) % 2 ≠ 0 := by have := hex.2.1.2; omega
            rw [ite_eq_right hrodd] at hst_b
            refine ⟨c, r', hrL, hk_eq, ?_⟩
            change stone (play b c .white c) r' = some .black
            rw [play_eq, stone_append, ite_eq_left hlt_bc]; exact hst_b
    · rw [ho] at hk; simp only [↓reduceIte] at hk; exact hB_blk k hk
  -- Overflow analysis for tHF
  let tOverflow : Prop := (openAct = true ∧ h + 1 = 16) ∨ (openAct = false ∧ cfg.fixedH = true ∧ cfg.cap = 16)
  have htHF_hi : ∀ k, 42 ≤ k → tHF.testBit k = false := by
    dsimp only [tHF]
    cases ho : openAct
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hfx : cfg.fixedH
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact setColHF_high_zero c.isLt (colH_lt hf c.val) (by decide) hhf_hi
      · simp only [↓reduceIte]
        by_cases h16 : cfg.cap = 16
        · rw [h16, setColHF_16_eq (Or.inr rfl)]
          exact setColHF_high_zero c.isLt (by decide) (by decide) hhf_hi
        · exact setColHF_high_zero c.isLt (by omega) (by decide) hhf_hi
    · simp only [↓reduceIte]
      obtain ⟨hf0, hlt⟩ := hopen_iff ho
      by_cases h16 : h + 1 = 16
      · rw [show Nat.add h 1 = 16 from h16, setColHF_16_eq (Or.inl hf0)]
        exact setColHF_high_zero c.isLt (by decide) (by decide) hhf_hi
      · exact setColHF_high_zero c.isLt (by change h + 1 < 16; omega) (colF_lt hf c.val) hhf_hi
  have htHF_ne : ∀ d : Fin 7, d ≠ c → colH tHF d.val = colH hf d.val ∧ colF tHF d.val = colF hf d.val := by
    intro d hdc
    have hne : d.val ≠ c.val := fun e => hdc (Fin.ext e)
    dsimp only [tHF]
    cases ho : openAct
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hfx : cfg.fixedH
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨colH_setColHF_ne hne (colH_lt hf c.val) (by decide),
               colF_setColHF_ne hne (colH_lt hf c.val) (by decide)⟩
      · simp only [↓reduceIte]
        by_cases h16 : cfg.cap = 16
        · rw [h16, setColHF_16_eq (Or.inr rfl)]
          exact ⟨colH_setColHF_ne hne (by decide) (by decide),
                 colF_setColHF_ne hne (by decide) (by decide)⟩
        · exact ⟨colH_setColHF_ne hne (by omega) (by decide),
                 colF_setColHF_ne hne (by omega) (by decide)⟩
    · simp only [↓reduceIte]
      obtain ⟨hf0, hlt⟩ := hopen_iff ho
      by_cases h16 : h + 1 = 16
      · rw [show Nat.add h 1 = 16 from h16, setColHF_16_eq (Or.inl hf0)]
        exact ⟨colH_setColHF_ne hne (by decide) (by decide),
               colF_setColHF_ne hne (by decide) (by decide)⟩
      · exact ⟨colH_setColHF_ne hne (by change h + 1 < 16; omega) (colF_lt hf c.val),
               colF_setColHF_ne hne (by change h + 1 < 16; omega) (colF_lt hf c.val)⟩
  have htHF_ov : tOverflow → colH tHF c.val = 0 ∧ colF tHF c.val = 1 := by
    intro hov; dsimp only [tHF]
    rcases hov with ⟨ho, h16⟩ | ⟨ho, hfx, h16⟩
    · obtain ⟨hf0, _⟩ := hopen_iff ho
      rw [ho]; simp only [↓reduceIte]
      rw [show Nat.add h 1 = 16 from h16, setColHF_16_eq (Or.inl hf0)]
      exact ⟨colH_setColHF_eq (by decide) (by decide), colF_setColHF_eq (by decide) (by decide)⟩
    · rw [ho, hfx, h16]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [setColHF_16_eq (Or.inr rfl)]
      exact ⟨colH_setColHF_eq (by decide) (by decide), colF_setColHF_eq (by decide) (by decide)⟩
  have htHF_no_ov : ¬ tOverflow →
      (openAct = true → colH tHF c.val = h + 1 ∧ colF tHF c.val = 0) ∧
      (openAct = false → colF tHF c.val = 1 ∧ colH tHF c.val = if cfg.fixedH then cfg.cap else h) := by
    intro hnov
    constructor
    · intro ho
      obtain ⟨hf0, hlt⟩ := hopen_iff ho
      have hne16 : h + 1 ≠ 16 := fun h16 => hnov (Or.inl ⟨ho, h16⟩)
      dsimp only [tHF]; rw [ho]; simp only [↓reduceIte]
      exact ⟨colH_setColHF_eq (by change h + 1 < 16; omega) (colF_lt hf c.val),
             by rw [colF_setColHF_eq (by change h + 1 < 16; omega) (colF_lt hf c.val)]; exact hf0⟩
    · intro ho
      dsimp only [tHF]; rw [ho]; simp only [Bool.false_eq_true, ↓reduceIte]
      cases hfx : cfg.fixedH
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨colF_setColHF_eq (colH_lt hf c.val) (by decide),
               colH_setColHF_eq (colH_lt hf c.val) (by decide)⟩
      · simp only [↓reduceIte]
        have hne16 : cfg.cap ≠ 16 := fun h16 => hnov (Or.inr ⟨ho, hfx, h16⟩)
        exact ⟨colF_setColHF_eq (by omega) (by decide),
               colH_setColHF_eq (by omega) (by decide)⟩
  -- Helper: if `isOpenT d = true`, then `(b1 fd).length = colH tHF d ∧ colH tHF d < H`
  let isOpenT (d : Nat) : Bool :=
    let hd := colH tHF d
    Nat.beq (colF tHF d) 0 && (Nat.ble (Nat.add hd 1) cfg.cap || Nat.beq d fresh)
  have hisOpenT_spec : ∀ fd : Fin 7, isOpenT fd.val = true →
      (b1 fd).length = colH tHF fd.val ∧ colH tHF fd.val < H ∧ colF tHF fd.val = 0 := by
    intro fd hop
    dsimp only [isOpenT] at hop
    simp only [Bool.and_eq_true, Nat.beq_eq, Bool.or_eq_true] at hop
    by_cases hfc : fd = c
    · subst hfc
      have hnov : ¬ tOverflow := by
        intro hov; have := (htHF_ov hov).2; rw [hop.1] at this; cases this
      cases ho : openAct
      · have := (htHF_no_ov hnov).2 ho; rw [hop.1] at this; cases this.1
      · obtain ⟨hf0, hlt⟩ := hopen_iff ho
        have hcs := ctx.m.col_sem fd; dsimp only at hcs
        dsimp only [cfg, hf, h, f] at hf0 hlt
        rw [hf0] at hcs; simp only at hcs; rw [ite_eq_left hlt] at hcs
        have htH := (htHF_no_ov hnov).1 ho
        have hlen1 : (b1 fd).length = colH tHF fd.val := by
          rw [htH.1]; change (play b fd .white fd).length = h + 1
          rw [play_eq, List.length_append, List.length_singleton, hcs]
        have hltH : colH tHF fd.val < H := by
          rcases hop.2 with hltc | hfr
          · have h1 := nat_ble_true hltc
            change colH tHF fd.val + 1 ≤ cfg.cap at h1
            omega
          · dsimp only [fresh] at hfr
            cases hcond : (openAct && !cfg.fixedH && Nat.beq (Nat.add h 1) cfg.cap)
            · rw [hcond] at hfr; simp at hfr; have := fd.isLt; omega
            · simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq] at hcond
              have hu := ctx.cf.univ_ge hcond.1.2
              have hcap_eq : dag.cfg.cap = cfg.cap := rfl
              have h1 : h + 1 = cfg.cap := hcond.2
              rw [htH.1]; omega
        exact ⟨hlen1, hltH, hop.1⟩
    · have hne_val : fd.val ≠ c.val := fun e => hfc (Fin.ext e)
      have ht_eq := htHF_ne fd hfc
      have hne_fr : fd.val ≠ fresh := by
        dsimp only [fresh]; split
        · exact hne_val
        · have := fd.isLt; omega
      have hltc : colH hf fd.val < cfg.cap := by
        rcases hop.2 with hle | hfr
        · have := nat_ble_true hle; rw [ht_eq.1] at this; change colH hf fd.val + 1 ≤ cfg.cap at this; omega
        · exact absurd hfr hne_fr
      have hf0 : colF hf fd.val = 0 := by rw [← ht_eq.2]; exact hop.1
      have hcs := ctx.m.col_sem fd; dsimp only at hcs
      have hltc' : colH hf fd.val < cfg.cap := hltc
      dsimp only [hf, cfg] at hf0 hltc
      rw [hf0] at hcs; simp only at hcs; rw [ite_eq_left hltc] at hcs
      refine ⟨?_, ?_, hop.1⟩
      · change (play b c .white fd).length = colH tHF fd.val
        rw [play_ne b c fd .white hfc, hcs, ht_eq.1]
      · rw [ht_eq.1]; omega
  -- Helper: when `¬ tOverflow`, `b1` satisfies exact_below and col_sem w.r.t. `(tB, tHF)` at every column `d`
  have hb1_col_ok : ¬ tOverflow → ∀ d : Fin 7,
      colH tHF d.val ≤ (b1 d).length ∧
      (∀ r' < colH tHF d.val,
        (stone (b1 d) r' = some .black ↔ tB.testBit (idx19 d.val r') = true) ∧
        (stone (b1 d) r' = some .white ↔ tB.testBit (idx19 d.val r') = false)) ∧
      (match colF tHF d.val with
       | 0 => if colH tHF d.val < cfg.cap then (b1 d).length = colH tHF d.val
              else ((b1 d).length - colH tHF d.val) % 2 = 0 ∧ ClaimevenCol (colH tHF d.val) (b1 d)
       | 1 => (b1 d).length = H ∧ ClaimevenCol (colH tHF d.val) (b1 d) ∧
              (if cfg.fixedH then colH tHF d.val = H else colH tHF d.val % 2 = 1)
       | 2 => colH tHF d.val % 2 = 1 ∧ ((b1 d).length - colH tHF d.val) % 2 = 1 ∧
              ∃ k : Nat, colH tHF d.val + 2 * k < (b1 d).length ∧ FlippedCol (colH tHF d.val) k (b1 d)
       | _ => ((b1 d).length - colH tHF d.val) % 2 = 0 ∧ ClaimevenCol (colH tHF d.val) (b1 d)) := by
    intro hnov d
    by_cases hdc : d = c
    · subst hdc
      cases ho : openAct
      · rcases hact_bool with ho' | ⟨_, hc, htop⟩
        · rw [ho] at ho'; cases ho'
        · simp only [closeAct, Bool.and_eq_true] at hc
          have hlv := (isLive5_iff (colF_lt hf d.val)).mp hc.1.1.1.2
          have hodd : h % 2 = 1 := by
            have := hc.1.1.2; rw [isOddN_eq_mod, decide_eq_true_eq] at this; exact this
          have hcl_b : ClaimevenCol h (b d) := by
            have hcs := ctx.m.col_sem d; dsimp only at hcs
            rcases hlv with hf0 | hf3
            · rw [hf0] at hcs; simp only at hcs
              by_cases hlt : h < cfg.cap
              · rw [ite_eq_left hlt] at hcs; exact claimeven_of_eq hcs
              · rw [ite_eq_right hlt] at hcs; exact hcs.2
            · rw [hf3] at hcs; exact hcs.2
          have hlen1 : (b1 d).length = H := by
            change (play b d .white d).length = H
            rw [play_eq, List.length_append, List.length_singleton]; exact htop
          have hcl1 : ClaimevenCol h (b1 d) := by
            have hev_b : ((b d).length - h) % 2 = 0 := by
              have hHev := ctx.cf.H_even; have := ctx.m.height_ge d; omega
            change ClaimevenCol h (play b d .white d)
            rw [play_eq]; exact claimeven_play_white hcl_b (ctx.m.height_ge d) hev_b
          obtain ⟨htF, htH⟩ := (htHF_no_ov hnov).2 ho
          cases hfx : cfg.fixedH
          · rw [hfx] at htH; simp only [Bool.false_eq_true, ↓reduceIte] at htH
            refine ⟨by rw [htH]; have hge_d : h ≤ (b d).length := ctx.m.height_ge d; omega, ?_, ?_⟩
            · intro r' hr'; rw [htH] at hr'
              have htB_eq : tB = B := by dsimp only [tB]; rw [ho, hfx]; rfl
              rw [htB_eq]
              have hst1 : stone (b1 d) r' = stone (b d) r' := by
                change stone (play b d .white d) r' = stone (b d) r'
                rw [play_eq, stone_append, ite_eq_left (Nat.lt_of_lt_of_le hr' (ctx.m.height_ge d))]
              rw [hst1]; exact ctx.m.exact_below d r' hr'
            · rw [htF, htH]; simp only [Bool.false_eq_true, ↓reduceIte]
              exact ⟨hlen1, hcl1, hodd⟩
          · rw [hfx] at htH; simp only [↓reduceIte] at htH
            have hfe := ctx.cf.fixed_eq hfx
            refine ⟨by rw [htH, hlen1, hfe.1]; exact Nat.le_refl _, ?_, ?_⟩
            · intro r' hr'; rw [htH] at hr'
              have hr19 : r' < 19 := by omega
              have htB_bit : tB.testBit (idx19 d.val r') =
                  (B.testBit (idx19 d.val r') || (decide (r' % 2 = 0) && decide (h ≤ r' ∧ r' < cfg.cap))) := by
                dsimp only [tB]; rw [ho, hfx]; simp only [Bool.false_eq_true, ↓reduceIte]
                rw [testBit_lor, testBit_shift19_mul hr19 hev_hi, ite_eq_left rfl,
                    testBit_land, testBit_evenColMask, testBit_rangeMask]
                have hr18 : r' < 18 := by omega
                by_cases hev : r' % 2 = 0
                · rw [decide_eq_true ⟨hr18, hev⟩, decide_eq_true hev]
                · rw [decide_eq_false (by omega), decide_eq_false hev]
              by_cases hr_lt : r' < h
              · have hst1 : stone (b1 d) r' = stone (b d) r' := by
                  change stone (play b d .white d) r' = stone (b d) r'
                  rw [play_eq, stone_append, ite_eq_left (Nat.lt_of_lt_of_le hr_lt (ctx.m.height_ge d))]
                have hn : ¬ (h ≤ r' ∧ r' < cfg.cap) := by omega
                rw [hst1, htB_bit, decide_eq_false hn, Bool.and_false, Bool.or_false]
                exact ctx.m.exact_below d r' hr_lt
              · have hB0 : B.testBit (idx19 d.val r') = false := by
                  cases hb : B.testBit (idx19 d.val r')
                  · rfl
                  · exfalso
                    have hocc := ctx.Bocc (idx19 d.val r') hb
                    rw [testBit_occMask_idx19 hf d r' hr19, decide_eq_true_eq] at hocc
                    omega
                have hin : h ≤ r' ∧ r' < cfg.cap := ⟨by omega, hr'⟩
                rw [htB_bit, hB0, Bool.false_or, decide_eq_true hin, Bool.and_true]
                have hst := hcl1 r' (by rw [hlen1, hfe.1]; exact hr') (by omega)
                by_cases hrev : r' % 2 = 0
                · have hrodd : (r' - h) % 2 ≠ 0 := by omega
                  rw [ite_eq_right hrodd] at hst
                  rw [hst, decide_eq_true hrev]; constructor <;> simp
                · have hrev' : (r' - h) % 2 = 0 := by omega
                  rw [ite_eq_left hrev'] at hst
                  rw [hst, decide_eq_false hrev]; constructor <;> simp
            · rw [htF, htH]; simp only [↓reduceIte]
              exact ⟨hlen1, claimeven_of_eq (by rw [hlen1, hfe.1]), hfe.1.symm⟩
      · obtain ⟨hf0, hlt⟩ := hopen_iff ho
        have hcs := ctx.m.col_sem d; dsimp only at hcs
        dsimp only [cfg, hf, h, f] at hf0 hlt
        rw [hf0] at hcs; simp only at hcs; rw [ite_eq_left hlt] at hcs
        have hlen1 : (b1 d).length = h + 1 := by
          change (play b d .white d).length = h + 1
          rw [play_eq, List.length_append, List.length_singleton, hcs]
        obtain ⟨htH, htF⟩ := (htHF_no_ov hnov).1 ho
        have htB_eq : tB = B := by dsimp only [tB]; rw [ho]; rfl
        refine ⟨by rw [htH, hlen1]; exact Nat.le_refl _, ?_, ?_⟩
        · intro r' hr'; rw [htH] at hr'; rw [htB_eq]
          by_cases hrh : r' < h
          · have hst1 : stone (b1 d) r' = stone (b d) r' := by
              change stone (play b d .white d) r' = stone (b d) r'
              rw [play_eq, stone_append, ite_eq_left (by rw [hcs]; exact hrh)]
            rw [hst1]; exact ctx.m.exact_below d r' hrh
          · have heq : r' = h := by omega
            subst heq
            have hst1 : stone (b1 d) h = some .white := by
              change stone (play b d .white d) h = some .white
              rw [play_eq, stone_append, hcs, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
            have hB0 : B.testBit (idx19 d.val h) = false := by
              cases hb : B.testBit (idx19 d.val h)
              · rfl
              · exfalso
                have hr19 : h < 19 := Nat.lt_trans (colH_lt hf d.val) (by decide)
                have hocc := ctx.Bocc (idx19 d.val h) hb
                rw [testBit_occMask_idx19 hf d h hr19, decide_eq_true_eq] at hocc
                omega
            rw [hst1, hB0]; constructor <;> simp
        · rw [htF, htH]; simp only
          by_cases hlt1 : h + 1 < cfg.cap
          · rw [ite_eq_left hlt1]; exact hlen1
          · rw [ite_eq_right hlt1]; exact ⟨by rw [hlen1]; simp, claimeven_of_eq hlen1⟩
    · have ht_eq := htHF_ne d hdc
      have hb1_eq : b1 d = b d := play_ne b c d .white hdc
      have htB_bit : ∀ r' < 19, tB.testBit (idx19 d.val r') = B.testBit (idx19 d.val r') := by
        intro r' hr19; dsimp only [tB]
        split
        · rfl
        · split
          · rw [testBit_lor, testBit_shift19_mul hr19 hev_hi]
            have hne : c.val ≠ d.val := fun e => hdc (Fin.ext e.symm)
            rw [ite_eq_right hne, Bool.or_false]
          · rfl
      refine ⟨by rw [ht_eq.1, hb1_eq]; exact ctx.m.height_ge d, ?_, ?_⟩
      · intro r' hr'; rw [ht_eq.1] at hr'
        have hr19 : r' < 19 := Nat.lt_trans hr' (Nat.lt_trans (colH_lt hf d.val) (by decide))
        rw [hb1_eq, htB_bit r' hr19]
        exact ctx.m.exact_below d r' hr'
      · rw [ht_eq.1, ht_eq.2, hb1_eq]
        exact ctx.m.col_sem d
  -- Now dispatch on `r = Nat.land ps 15`!
  let r := Nat.land ps 15
  let ps1 := Nat.shiftRight ps 4
  change (if Nat.beq r 15 then
      let d := Nat.land ps1 7
      let hd := colH tHF d
      if Nat.ble (Nat.add d 1) 7 && isOpenT d && Nat.ble (Nat.add hd 1) cfg.lowH &&
         realFourLit (Nat.lor tB (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 d) hd))) then
        some (true, Nat.shiftRight ps1 3)
      else none
    else if Nat.ble 14 r then none
    else
      let sealM := Nat.land ps1 127
      let mir := Nat.beq (Nat.land (Nat.shiftRight ps1 7) 1) 1
      let childIdx := Nat.land (Nat.shiftRight ps1 8) mask26
      let ps2 := Nat.shiftRight ps1 34
      let replyRes : Option (Nat × Nat) :=
        if Nat.ble (Nat.add r 1) 7 then
          if isOpenT r then
            let hr := colH tHF r
            some (Nat.lor tB (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 r) hr)),
                  setColHF tHF r (Nat.add hr 1) 0)
          else none
        else
          let d := Nat.sub r 7
          let hd := colH tHF d
          let fd := colF tHF d
          if !isOpenT d && isLive5 fd && isOddN hd && isSealed5 cfg.cap hd fd &&
             !(cfg.fixedH && Nat.ble cfg.cap hd) then
            some (tB, setColHF tHF d hd 2)
          else none
      match replyRes with
      | none => none
      | some (rB, rHF) =>
          match applySealMask rHF sealM with
          | none => none
          | some sHF =>
              let exp175 := packState175 rB sHF
              let expMatch := if mir then mirrorState175 exp175 else exp175
              let got175 := PTree.get175 dag.chunkLog dag.stateDepth dag.stateTree childIdx
              if Nat.ble (Nat.add childIdx 1) i && Nat.beq got175 expMatch then
                some (true, ps2)
              else none) = some (a, ps') at hstep
  cases hr15 : Nat.beq r 15
  · rw [hr15] at hstep; simp only [Bool.false_eq_true, ↓reduceIte] at hstep
    cases hr14 : Nat.ble 14 r
    · rw [hr14] at hstep; simp only [Bool.false_eq_true, ↓reduceIte] at hstep
      have hr_lt14 : r < 14 := nat_ble_false hr14
      let sealM := Nat.land ps1 127
      let mir := Nat.beq (Nat.land (Nat.shiftRight ps1 7) 1) 1
      let childIdx := Nat.land (Nat.shiftRight ps1 8) mask26
      -- Helper to close from `rB, rHF, b2` once `Matches5 H cfg (packState175 rB rHF) b2` is built
      have finish_reply : ∀ (fr : Fin 7) (rB rHF sHF : Nat),
          Legal H b1 fr →
          (∀ k, 133 ≤ k → rB.testBit k = false) →
          (∀ k, 42 ≤ k → rHF.testBit k = false) →
          applySealMask rHF sealM = some sHF →
          Nat.ble (Nat.add childIdx 1) i = true →
          Nat.beq (PTree.get175 dag.chunkLog dag.stateDepth dag.stateTree childIdx)
                  (if mir then mirrorState175 (packState175 rB sHF) else packState175 rB sHF) = true →
          Matches5 H cfg (packState175 rB rHF) (play b1 fr .black) →
          Won H b1 := by
        intro fr rB rHF sHF hleg_r hrB_hi hrHF_hi hseal hci hgot hm2
        have hm_seal := applySealMask_matches5 hrB_hi hrHF_hi hseal hm2
        have hci_lt : childIdx < i := by have := nat_ble_true hci; change childIdx + 1 ≤ i at this; omega
        have hgot_eq : PTree.get175 dag.chunkLog dag.stateDepth dag.stateTree childIdx =
            if mir then mirrorState175 (packState175 rB sHF) else packState175 rB sHF := Nat.beq_eq.mp hgot
        have hnow2 : ¬ HasFour H (play b1 fr .black) .white := fun hw => hnow1 (hasFour_of_play_other (by decide) hw)
        have hwon2 : Won H (play b1 fr .black) := by
          cases hmir : mir
          · rw [hmir] at hgot_eq; simp only [Bool.false_eq_true, ↓reduceIte] at hgot_eq
            exact (hchild childIdx hci_lt).2 (play b1 fr .black) (by rw [hgot_eq]; exact hm_seal) hnow2
          · rw [hmir] at hgot_eq; simp only [↓reduceIte] at hgot_eq
            have hm_mir := matches5_mirror_to hm_seal
            have hnow2m : ¬ HasFour H (mirrorBoard (play b1 fr .black)) .white := fun hw =>
              hnow2 ((hasFour_mirrorBoard_iff _ .white).mp hw)
            have hwm := (hchild childIdx hci_lt).2 (mirrorBoard (play b1 fr .black))
              (by rw [hgot_eq]; exact hm_mir) hnow2m
            have hwb := won_mirrorBoard hwm
            rwa [mirrorBoard_involutive] at hwb
        exact won_step_black htm1 hnow1 hleg_r hwon2
      -- Case split on `r < 7` vs `7 ≤ r < 14`
      cases hr7 : Nat.ble (Nat.add r 1) 7
      · -- Branch C: `7 ≤ r < 14`, flip sealed odd live column `d = r - 7`
        rw [hr7] at hstep; simp only [Bool.false_eq_true, ↓reduceIte] at hstep
        have hr_ge7 : 7 ≤ r := by have := nat_ble_false hr7; change 7 < r + 1 at this; omega
        let d := Nat.sub r 7
        have hd_lt7 : d < 7 := by change r - 7 < 7; omega
        let fd : Fin 7 := ⟨d, hd_lt7⟩
        cases hcondC : (!isOpenT d && isLive5 (colF tHF d) && isOddN (colH tHF d) &&
                        isSealed5 cfg.cap (colH tHF d) (colF tHF d) &&
                        !(cfg.fixedH && Nat.ble cfg.cap (colH tHF d)))
        · rw [hcondC] at hstep; simp at hstep
        · rw [hcondC] at hstep; simp only [↓reduceIte] at hstep
          cases hseal : applySealMask (setColHF tHF d (colH tHF d) 2) sealM with
          | none => rw [hseal] at hstep; cases hstep
          | some sHF =>
              rw [hseal] at hstep; dsimp only at hstep
              have hci_got : Nat.ble (Nat.add childIdx 1) i = true ∧
                  Nat.beq (PTree.get175 dag.chunkLog dag.stateDepth dag.stateTree childIdx)
                    (if mir then mirrorState175 (packState175 tB sHF) else packState175 tB sHF) = true := by
                cases hc : (Nat.ble (Nat.add childIdx 1) i &&
                  Nat.beq (PTree.get175 dag.chunkLog dag.stateDepth dag.stateTree childIdx)
                    (if mir then mirrorState175 (packState175 tB sHF) else packState175 tB sHF))
                · rw [hc] at hstep; cases hstep
                · exact Bool.and_eq_true _ _ |>.mp hc
              have hci_lt : childIdx < i := by have := nat_ble_true hci_got.1; change childIdx + 1 ≤ i at this; omega
              have hrHF_hi : ∀ k, 42 ≤ k → (setColHF tHF d (colH tHF d) 2).testBit k = false :=
                setColHF_high_zero hd_lt7 (colH_lt tHF d) (by decide) htHF_hi
              simp only [Bool.and_eq_true] at hcondC
              have hlv_d : isLive5 (colF tHF d) = true := hcondC.1.1.1.2
              have hodd_d : colH tHF d % 2 = 1 := by
                have := hcondC.1.1.2; rw [isOddN_eq_mod, decide_eq_true_eq] at this; exact this
              have hse_d : isSealed5 cfg.cap (colH tHF d) (colF tHF d) = true := hcondC.1.2
              -- Rule out tOverflow
              have hnov : ¬ tOverflow := by
                intro hov
                obtain ⟨hH0, hF1⟩ := htHF_ov hov
                have hne_dc : c.val ≠ d := by
                  intro heq; rw [← heq, hF1] at hlv_d; cases hlv_d
                have hH0' : colH (setColHF tHF d (colH tHF d) 2) c.val = 0 := by
                  rw [colH_setColHF_ne hne_dc (colH_lt tHF d) (by decide), hH0]
                have hF1' : colF (setColHF tHF d (colH tHF d) 2) c.val = 1 := by
                  rw [colF_setColHF_ne hne_dc (colH_lt tHF d) (by decide), hF1]
                exact impossible_child_colH0_colF1 (childIdx := childIdx) ctx.cf htB_hi hrHF_hi hseal hH0' hF1'
                  (fun s' hs' hne0 => by
                    rw [← Nat.beq_eq.mp hci_got.2] at hs'; rw [hs'] at hne0 ⊢
                    exact (hchild childIdx hci_lt).1 hne0)
              obtain ⟨hge_d, hex_d, hsem_d⟩ := hb1_col_ok hnov fd
              have hcl_d : ((b1 fd).length - colH tHF d) % 2 = 0 ∧ ClaimevenCol (colH tHF d) (b1 fd) := by
                rcases (isLive5_iff (colF_lt tHF d)).mp hlv_d with hf0 | hf3
                · rw [hf0] at hsem_d; simp only at hsem_d
                  have hnlt : ¬ (colH tHF d < cfg.cap) := by
                    intro hlt
                    have := (isSealed5_iff cfg.cap (colH tHF d) (colF tHF d)).mpr ⟨hf0, hlt⟩
                    rw [this] at hse_d; cases hse_d
                  rw [ite_eq_right hnlt] at hsem_d; exact hsem_d
                · rw [hf3] at hsem_d; exact hsem_d
              have hleg_d : Legal H b1 fd := by
                unfold Legal
                have hleH := hval1 fd; have hHev := ctx.cf.H_even
                have hge_d' : colH tHF d ≤ (b1 fd).length := hge_d
                have hpar := hcl_d.1
                omega
              let rHF := setColHF tHF d (colH tHF d) 2
              have hB_eq : stateB (packState175 tB rHF) = tB := stateB_packState175 htB_hi
              have hHF_eq : stateHF (packState175 tB rHF) = rHF := stateHF_packState175 htB_hi hrHF_hi
              refine finish_reply fd tB rHF sHF hleg_d htB_hi hrHF_hi hseal hci_got.1 hci_got.2 ?_
              refine ⟨valid_play hval1 hleg_d, by rw [toMove_play, htm1]; rfl, ?_, ?_, ?_⟩
              · intro e; rw [hHF_eq]
                by_cases hed : e = fd
                · subst hed
                  rw [colH_setColHF_eq (colH_lt tHF fd.val) (by decide), play_eq, List.length_append, List.length_singleton]
                  omega
                · have hne : e.val ≠ d := fun h => hed (Fin.ext h)
                  rw [colH_setColHF_ne hne (colH_lt tHF d) (by decide), play_ne b1 fd e .black hed]
                  exact (hb1_col_ok hnov e).1
              · intro e r' hr'; rw [hB_eq]; rw [hHF_eq] at hr'
                by_cases hed : e = fd
                · subst hed
                  rw [colH_setColHF_eq (colH_lt tHF fd.val) (by decide)] at hr'
                  rw [play_eq, stone_append, ite_eq_left (Nat.lt_of_lt_of_le hr' hge_d)]
                  exact hex_d r' hr'
                · have hne : e.val ≠ d := fun h => hed (Fin.ext h)
                  rw [colH_setColHF_ne hne (colH_lt tHF d) (by decide)] at hr'
                  rw [play_ne b1 fd e .black hed]
                  exact (hb1_col_ok hnov e).2.1 r' hr'
              · intro e; dsimp only; rw [hHF_eq]
                by_cases hed : e = fd
                · subst hed
                  rw [colH_setColHF_eq (colH_lt tHF fd.val) (by decide),
                      colF_setColHF_eq (colH_lt tHF fd.val) (by decide), play_eq]
                  simp only [List.length_append, List.length_singleton]
                  have hge_d' : colH tHF fd.val ≤ (b1 fd).length := hge_d
                  have hpar : ((b1 fd).length - colH tHF fd.val) % 2 = 0 := hcl_d.1
                  refine ⟨hodd_d, by omega, ((b1 fd).length - colH tHF fd.val) / 2, by omega, ?_⟩
                  exact claimeven_flip_black hcl_d.2 hge_d hcl_d.1
                · have hne : e.val ≠ d := fun h => hed (Fin.ext h)
                  rw [colH_setColHF_ne hne (colH_lt tHF d) (by decide),
                      colF_setColHF_ne hne (colH_lt tHF d) (by decide), play_ne b1 fd e .black hed]
                  exact (hb1_col_ok hnov e).2.2
      · -- Branch B: `r < 7`, open Black reply in column `fr`
        rw [hr7] at hstep; simp only [↓reduceIte] at hstep
        have hr_lt7 : r < 7 := by have := nat_ble_true hr7; change r + 1 ≤ 7 at this; omega
        let fr : Fin 7 := ⟨r, hr_lt7⟩
        cases hop : isOpenT r
        · rw [hop] at hstep; simp at hstep
        · rw [hop] at hstep; simp only [↓reduceIte] at hstep
          let hr := colH tHF r
          let rB := Nat.lor tB (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 r) hr))
          let rHF := setColHF tHF r (Nat.add hr 1) 0
          cases hseal : applySealMask rHF sealM with
          | none => rw [hseal] at hstep; cases hstep
          | some sHF =>
              rw [hseal] at hstep; dsimp only at hstep
              have hci_got : Nat.ble (Nat.add childIdx 1) i = true ∧
                  Nat.beq (PTree.get175 dag.chunkLog dag.stateDepth dag.stateTree childIdx)
                    (if mir then mirrorState175 (packState175 rB sHF) else packState175 rB sHF) = true := by
                cases hc : (Nat.ble (Nat.add childIdx 1) i &&
                  Nat.beq (PTree.get175 dag.chunkLog dag.stateDepth dag.stateTree childIdx)
                    (if mir then mirrorState175 (packState175 rB sHF) else packState175 rB sHF))
                · rw [hc] at hstep; cases hstep
                · exact Bool.and_eq_true _ _ |>.mp hc
              have hci_lt : childIdx < i := by have := nat_ble_true hci_got.1; change childIdx + 1 ≤ i at this; omega
              obtain ⟨hlen_r, hltH_r, hf0_r⟩ := hisOpenT_spec fr hop
              have hhr_lt16 : hr < 16 := colH_lt tHF r
              have hrB_hi : ∀ k, 133 ≤ k → rB.testBit k = false := by
                intro k hk; dsimp only [rB]
                rw [testBit_lor, htB_hi k hk, Bool.false_or, testBit_pow2]
                have : ¬ (k = Nat.add (Nat.mul 19 r) hr) := by change ¬ (k = 19 * r + hr); omega
                exact decide_eq_false this
              have hrHF_hi : ∀ k, 42 ≤ k → rHF.testBit k = false := by
                dsimp only [rHF]
                by_cases h16 : hr + 1 = 16
                · rw [show Nat.add hr 1 = 16 from h16, setColHF_16_eq (Or.inl rfl)]
                  exact setColHF_high_zero hr_lt7 (by decide) (by decide) htHF_hi
                · exact setColHF_high_zero hr_lt7 (by change hr + 1 < 16; omega) (by decide) htHF_hi
              -- Rule out hr + 1 = 16
              have hhr_lt15 : hr + 1 < 16 :=
                Classical.byContradiction fun hge16 => by
                have h16 : hr + 1 = 16 := by omega
                have hrHF_eq : rHF = setColHF tHF r 0 1 := by
                  dsimp only [rHF]; rw [show Nat.add hr 1 = 16 from h16, setColHF_16_eq (Or.inl rfl)]
                have hH0' : colH rHF r = 0 := by rw [hrHF_eq]; exact colH_setColHF_eq (by decide) (by decide)
                have hF1' : colF rHF r = 1 := by rw [hrHF_eq]; exact colF_setColHF_eq (by decide) (by decide)
                exact impossible_child_colH0_colF1 (c := fr) (childIdx := childIdx) ctx.cf hrB_hi hrHF_hi hseal hH0' hF1'
                  (fun s' hs' hne0 => by
                    rw [← Nat.beq_eq.mp hci_got.2] at hs'; rw [hs'] at hne0 ⊢
                    exact (hchild childIdx hci_lt).1 hne0)
              -- Rule out tOverflow
              have hnov : ¬ tOverflow := by
                intro hov
                obtain ⟨hH0, hF1⟩ := htHF_ov hov
                have hne_rc : c.val ≠ r := by
                  intro heq
                  have hf0_r' : colF tHF r = 0 := hf0_r
                  rw [← heq, hF1] at hf0_r'; cases hf0_r'
                have hH0' : colH rHF c.val = 0 := by
                  dsimp only [rHF]; rw [colH_setColHF_ne hne_rc hhr_lt15 (by decide), hH0]
                have hF1' : colF rHF c.val = 1 := by
                  dsimp only [rHF]; rw [colF_setColHF_ne hne_rc hhr_lt15 (by decide), hF1]
                exact impossible_child_colH0_colF1 (c := c) (childIdx := childIdx) ctx.cf hrB_hi hrHF_hi hseal hH0' hF1'
                  (fun s' hs' hne0 => by
                    rw [← Nat.beq_eq.mp hci_got.2] at hs'; rw [hs'] at hne0 ⊢
                    exact (hchild childIdx hci_lt).1 hne0)
              have hleg_r : Legal H b1 fr := by unfold Legal; rw [hlen_r]; exact hltH_r
              have hB_eq : stateB (packState175 rB rHF) = rB := stateB_packState175 hrB_hi
              have hHF_eq : stateHF (packState175 rB rHF) = rHF := stateHF_packState175 hrB_hi hrHF_hi
              refine finish_reply fr rB rHF sHF hleg_r hrB_hi hrHF_hi hseal hci_got.1 hci_got.2 ?_
              refine ⟨valid_play hval1 hleg_r, by rw [toMove_play, htm1]; rfl, ?_, ?_, ?_⟩
              · intro e; rw [hHF_eq]
                by_cases her : e = fr
                · subst her
                  dsimp only [rHF]; rw [colH_setColHF_eq hhr_lt15 (by decide), play_eq,
                    List.length_append, List.length_singleton, hlen_r]; exact Nat.le_refl _
                · have hne : e.val ≠ r := fun h => her (Fin.ext h)
                  dsimp only [rHF]; rw [colH_setColHF_ne hne hhr_lt15 (by decide), play_ne b1 fr e .black her]
                  exact (hb1_col_ok hnov e).1
              · intro e r' hr'; rw [hB_eq]; rw [hHF_eq] at hr'
                by_cases her : e = fr
                · subst her
                  dsimp only [rHF] at hr'; rw [colH_setColHF_eq hhr_lt15 (by decide)] at hr'
                  by_cases hlt' : r' < hr
                  · have hne_idx : idx19 fr.val r' ≠ Nat.add (Nat.mul 19 r) hr := by
                      unfold idx19; change 19 * r + r' ≠ 19 * r + hr; omega
                    rw [play_eq, stone_append, ite_eq_left (by rw [hlen_r]; exact hlt')]
                    dsimp only [rB]; rw [testBit_lor, testBit_pow2, decide_eq_false hne_idx, Bool.or_false]
                    exact (hb1_col_ok hnov fr).2.1 r' hlt'
                  · have heq : r' = hr := by change r' < hr + 1 at hr'; omega
                    subst heq
                    rw [play_eq, stone_append, hlen_r, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
                    dsimp only [rB]; rw [testBit_lor, testBit_pow2]
                    have heq_idx : idx19 fr.val hr = Nat.add (Nat.mul 19 r) hr := rfl
                    rw [decide_eq_true heq_idx, Bool.or_true]; constructor <;> simp
                · have hne : e.val ≠ r := fun h => her (Fin.ext h)
                  dsimp only [rHF] at hr'; rw [colH_setColHF_ne hne hhr_lt15 (by decide)] at hr'
                  have hr'19 : r' < 19 := Nat.lt_trans hr' (Nat.lt_trans (colH_lt tHF e.val) (by decide))
                  have hne_idx : idx19 e.val r' ≠ Nat.add (Nat.mul 19 r) hr := by
                    unfold idx19; change 19 * e.val + r' ≠ 19 * r + hr; omega
                  rw [play_ne b1 fr e .black her]
                  dsimp only [rB]; rw [testBit_lor, testBit_pow2, decide_eq_false hne_idx, Bool.or_false]
                  exact (hb1_col_ok hnov e).2.1 r' hr'
              · intro e; dsimp only; rw [hHF_eq]
                by_cases her : e = fr
                · subst her
                  dsimp only [rHF]; rw [colH_setColHF_eq hhr_lt15 (by decide),
                    colF_setColHF_eq hhr_lt15 (by decide), play_eq]
                  have hlen2 : (b1 fr ++ [Player.black]).length = Nat.add hr 1 := by
                    rw [List.length_append, List.length_singleton, hlen_r]
                  simp only
                  by_cases hltc : Nat.add hr 1 < cfg.cap
                  · rw [ite_eq_left hltc]; exact hlen2
                  · rw [ite_eq_right hltc]; exact ⟨by rw [hlen2]; simp, claimeven_of_eq hlen2⟩
                · have hne : e.val ≠ r := fun h => her (Fin.ext h)
                  dsimp only [rHF]; rw [colH_setColHF_ne hne hhr_lt15 (by decide),
                    colF_setColHF_ne hne hhr_lt15 (by decide), play_ne b1 fr e .black her]
                  exact (hb1_col_ok hnov e).2.2
    · rw [hr14] at hstep; cases hstep
  · -- Branch A: `r = 15`, immediate Black winning reply at `(d, colH tHF d)`
    rw [hr15] at hstep; simp only [↓reduceIte] at hstep
    let d := Nat.land ps1 7
    let hd := colH tHF d
    have hcond : (Nat.ble (Nat.add d 1) 7 && isOpenT d && Nat.ble (Nat.add hd 1) cfg.lowH &&
        realFourLit (Nat.lor tB (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 d) hd)))) = true := by
      cases hc : (Nat.ble (Nat.add d 1) 7 && isOpenT d && Nat.ble (Nat.add hd 1) cfg.lowH &&
        realFourLit (Nat.lor tB (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 d) hd))))
      · rw [hc] at hstep; cases hstep
      · rfl
    simp only [Bool.and_eq_true] at hcond
    have hd_lt7 : d < 7 := by have := nat_ble_true hcond.1.1.1; change d + 1 ≤ 7 at this; omega
    let fd : Fin 7 := ⟨d, hd_lt7⟩
    obtain ⟨hlen_d, hltH_d, _⟩ := hisOpenT_spec fd hcond.1.1.2
    have hhd_ltL : hd < cfg.lowH := by have := nat_ble_true hcond.1.2; change hd + 1 ≤ cfg.lowH at this; omega
    have hleg_d : Legal H b1 fd := by unfold Legal; rw [hlen_d]; exact hltH_d
    have hrf : realFour19 (Nat.lor tB (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 d) hd))) = true := by
      rw [← realFourLit_eq]; exact hcond.2
    have hlow18 : cfg.lowH ≤ 18 :=
      Nat.le_trans ctx.cf.lowH_le_boardH (Nat.le_trans ctx.cf.boardH_le17 (by decide))
    have hblk2 : HasFour H (play b1 fd .black) .black := by
      refine realFour19_true_hasFour (L := cfg.lowH) hlow18 ctx.cf.lowH_le_H ?_ ?_ hrf
      · intro k hk
        rw [testBit_lor, Bool.or_eq_true] at hk
        rcases hk with htk | hbit
        · obtain ⟨e, r', hrL, hk_eq, _⟩ := htB_black k htk
          have hr19 : r' < 19 := by omega
          rw [hk_eq]; unfold idx19
          have he7 := e.isLt
          exact ⟨by omega, by omega⟩
        · rw [testBit_pow2, decide_eq_true_eq] at hbit
          have hhd19 : hd < 19 := Nat.lt_trans (colH_lt tHF d) (by decide)
          rw [hbit]; change (19 * d + hd) / 19 < 7 ∧ (19 * d + hd) % 19 < cfg.lowH
          exact ⟨by omega, by omega⟩
      · intro e r' hrL hbit
        rw [testBit_lor, Bool.or_eq_true] at hbit
        rcases hbit with htk | hbit
        · obtain ⟨e', r'', hrL'', hk_eq, hst⟩ := htB_black (idx19 e.val r') htk
          have hr'19 : r' < 19 := by omega
          have hr''19 : r'' < 19 := by omega
          unfold idx19 at hk_eq
          have he_eq : e = e' := Fin.ext (by omega)
          have hr_eq : r' = r'' := by omega
          subst he_eq; subst hr_eq
          by_cases hed : e = fd
          · subst hed; rw [play_eq, stone_append, ite_eq_left (stone_bound _ _ _ hst)]; exact hst
          · rw [play_ne b1 fd e .black hed]; exact hst
        · rw [testBit_pow2, decide_eq_true_eq] at hbit
          have hr'19 : r' < 19 := by omega
          have hhd19 : hd < 19 := Nat.lt_trans (colH_lt tHF d) (by decide)
          unfold idx19 at hbit
          have he_eq : e = fd := Fin.ext (by change e.val = d; change 19 * e.val + r' = 19 * d + hd at hbit; omega)
          have hr_eq : r' = hd := by change 19 * e.val + r' = 19 * d + hd at hbit; omega
          subst he_eq; subst hr_eq
          rw [play_eq, stone_append, hlen_d, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
    exact won_step_black htm1 hnow1 hleg_d
      (won_of_hasFour_black hblk2 (fun hw => hnow1 (hasFour_of_play_other (by decide) hw)))

private theorem tag2_sound {dag : C5Dag} {H i s175 : Nat} {py : Fin 7 → Nat}
    {symBit : Bool} {a0 a1 a2 a3 a4 a5 a6 : Bool} {psB p1 p2 p3 p4 p5 p6 p7 : Nat}
    (cf : CfgFacts dag.cfg H)
    (hBocc : ∀ q, (stateB s175).testBit q = true → (occMask (stateHF s175)).testBit q = true)
    (hcv : ∀ c : Fin 7, colValid5 dag.cfg (colH (stateHF s175) c.val) (colF (stateHF s175) c.val) = true)
    (hpv : ∀ c : Fin 7, poisonValid dag.cfg (stateB s175) c.val (colH (stateHF s175) c.val) (colF (stateHF s175) c.val) (py c) = true)
    (hsafe : ∀ w : Fin 7,
      canBitPar19
        (Nat.lor (mkWP dag.cfg (Nat.xor (occMask (stateHF s175)) (stateB s175)) (stateHF s175) py)
                 (colExtraPDef dag.cfg w.val (colH (stateHF s175) w.val) (colF (stateHF s175) w.val) (py w)))
        (Nat.lor (mkWV dag.cfg (Nat.xor (occMask (stateHF s175)) (stateB s175)) (stateHF s175) py)
                 (colExtraVDef dag.cfg w.val (colH (stateHF s175) w.val) (colF (stateHF s175) w.val) (py w)))
        (mkC dag.cfg (stateB s175) (stateHF s175)) = false)
    (hsym : symBit = true → s175 = mirrorState175 s175)
    (hs0 : stepActionCol dag i (stateB s175) (stateHF s175) symBit 0 (colH (stateHF s175) 0) (colF (stateHF s175) 0) (py 0) psB = some (a0, p1))
    (hs1 : stepActionCol dag i (stateB s175) (stateHF s175) symBit 1 (colH (stateHF s175) 1) (colF (stateHF s175) 1) (py 1) p1 = some (a1, p2))
    (hs2 : stepActionCol dag i (stateB s175) (stateHF s175) symBit 2 (colH (stateHF s175) 2) (colF (stateHF s175) 2) (py 2) p2 = some (a2, p3))
    (hs3 : stepActionCol dag i (stateB s175) (stateHF s175) symBit 3 (colH (stateHF s175) 3) (colF (stateHF s175) 3) (py 3) p3 = some (a3, p4))
    (hs4 : stepActionCol dag i (stateB s175) (stateHF s175) symBit 4 (colH (stateHF s175) 4) (colF (stateHF s175) 4) (py 4) p4 = some (a4, p5))
    (hs5 : stepActionCol dag i (stateB s175) (stateHF s175) symBit 5 (colH (stateHF s175) 5) (colF (stateHF s175) 5) (py 5) p5 = some (a5, p6))
    (hs6 : stepActionCol dag i (stateB s175) (stateHF s175) symBit 6 (colH (stateHF s175) 6) (colF (stateHF s175) 6) (py 6) p6 = some (a6, p7))
    (hany : (a0 || a1 || a2 || a3 || a4 || a5 || a6) = true)
    (hchild : ∀ childIdx < i,
      let s' := PTree.get175 dag.chunkLog dag.stateDepth dag.stateTree childIdx
      (s' ≠ 0 → ∃ ps0 ps1, check5Step dag childIdx s' ps0 = some ps1) ∧
      (∀ b', Matches5 H dag.cfg s' b' → ¬ HasFour H b' .white → Won H b')) :
    ∀ (rem : Nat) (b : Board),
      7 * H - totalStones b ≤ rem →
      Matches5 H dag.cfg s175 b → ¬ HasFour H b .white → Won H b := by
  have hstep_col : ∀ c : Fin 7, ∃ a ps_in ps_out,
      stepActionCol dag i (stateB s175) (stateHF s175) symBit c.val
        (colH (stateHF s175) c.val) (colF (stateHF s175) c.val) (py c) ps_in = some (a, ps_out) := by
    intro c
    exact fin7_cases (P := fun c => ∃ a ps_in ps_out,
      stepActionCol dag i (stateB s175) (stateHF s175) symBit c.val
        (colH (stateHF s175) c.val) (colF (stateHF s175) c.val) (py c) ps_in = some (a, ps_out))
      ⟨a0, psB, p1, hs0⟩ ⟨a1, p1, p2, hs1⟩ ⟨a2, p2, p3, hs2⟩ ⟨a3, p3, p4, hs3⟩
      ⟨a4, p4, p5, hs4⟩ ⟨a5, p5, p6, hs5⟩ ⟨a6, p6, p7, hs6⟩ c
  intro rem
  induction rem with
  | zero =>
      intro b hrem hm hnow
      by_cases hblk : HasFour H b .black
      · exact won_of_hasFour_black hblk hnow
      · exfalso
        have ctx : StepCtx H dag.cfg s175 py b := ⟨cf, hm, hBocc, hcv, hpv⟩
        have hnf : ¬ BoardFull H b := by
          simp only [Bool.or_eq_true] at hany
          rcases hany with (((((h | h) | h) | h) | h) | h) | h
          · rw [h] at hs0; exact stepActionCol_hadAct (c := 0) ctx hs0
          · rw [h] at hs1; exact stepActionCol_hadAct (c := 1) ctx hs1
          · rw [h] at hs2; exact stepActionCol_hadAct (c := 2) ctx hs2
          · rw [h] at hs3; exact stepActionCol_hadAct (c := 3) ctx hs3
          · rw [h] at hs4; exact stepActionCol_hadAct (c := 4) ctx hs4
          · rw [h] at hs5; exact stepActionCol_hadAct (c := 5) ctx hs5
          · rw [h] at hs6; exact stepActionCol_hadAct (c := 6) ctx hs6
        apply hnf; intro c
        have hle := totalStones_le hm.valid
        have hlt : totalStones b < 7 * H → False := by omega
        exact Classical.byContradiction fun hne =>
          hlt (totalStones_lt_of_col hm.valid (Nat.lt_of_le_of_ne (hm.valid c) hne))
  | succ rem ih =>
      intro b hrem hm hnow
      by_cases hblk : HasFour H b .black
      · exact won_of_hasFour_black hblk hnow
      · have ctx : StepCtx H dag.cfg s175 py b := ⟨cf, hm, hBocc, hcv, hpv⟩
        have hnf : ¬ BoardFull H b := by
          simp only [Bool.or_eq_true] at hany
          rcases hany with (((((h | h) | h) | h) | h) | h) | h
          · rw [h] at hs0; exact stepActionCol_hadAct (c := 0) ctx hs0
          · rw [h] at hs1; exact stepActionCol_hadAct (c := 1) ctx hs1
          · rw [h] at hs2; exact stepActionCol_hadAct (c := 2) ctx hs2
          · rw [h] at hs3; exact stepActionCol_hadAct (c := 3) ctx hs3
          · rw [h] at hs4; exact stepActionCol_hadAct (c := 4) ctx hs4
          · rw [h] at hs5; exact stepActionCol_hadAct (c := 5) ctx hs5
          · rw [h] at hs6; exact stepActionCol_hadAct (c := 6) ctx hs6
        apply won_step_white hm.turn_white hnow hnf
        intro w hlw
        have hnow1 : ¬ HasFour H (play b w .white) .white :=
          safeCol_no_white_win ctx hblk w hlw (hsafe w)
        have htm1 : toMove (play b w .white) = .black := by
          rw [toMove_play, hm.turn_white]; rfl
        have hval1 : Valid H (play b w .white) := valid_play hm.valid hlw
        -- Helper for calling stepActionCol_play_win with optional symmetry flip
        have do_action :
            (isSealed5 dag.cfg.cap (colH (stateHF s175) w.val) (colF (stateHF s175) w.val) = false ∨
             (isLive5 (colF (stateHF s175) w.val) = true ∧
              colH (stateHF s175) w.val % 2 = 1 ∧
              py w = 0 ∧
              ¬ (dag.cfg.fixedH = true ∧ dag.cfg.cap ≤ colH (stateHF s175) w.val) ∧
              (b w).length + 1 = H)) →
            Won H (play b w .white) := by
          intro hact
          cases hskip : (symBit && Nat.ble 4 w.val)
          · obtain ⟨a, ps_in, ps_out, hst⟩ := hstep_col w
            exact stepActionCol_play_win ctx hst hact (by rw [hskip]; rfl) hnow1 hchild
          · simp only [Bool.and_eq_true] at hskip
            have hs_eq : s175 = mirrorState175 s175 := hsym hskip.1
            have hw4 : 4 ≤ w.val := nat_ble_true hskip.2
            let w' : Fin 7 := w.rev
            have hw'_lt4 : w'.val < 4 := by
              have := w.isLt; simp only [w', Fin.rev]; omega
            have hnosym' : !(symBit && Nat.ble 4 w'.val) = true := by
              have hble : Nat.ble 4 w'.val = false := by
                cases hb : Nat.ble 4 w'.val
                · rfl
                · have := nat_ble_true hb; omega
              rw [hble, Bool.and_false]; rfl
            let bm := mirrorBoard b
            have hmm : Matches5 H dag.cfg s175 bm :=
              matches5_mirror (by rw [← hs_eq]; exact hm)
            have ctxm : StepCtx H dag.cfg s175 py bm := ⟨cf, hmm, hBocc, hcv, hpv⟩
            have hblkm : ¬ HasFour H bm .black := fun h => hblk ((hasFour_mirrorBoard_iff b .black).mp h)
            have hbm_play : play bm w' .white = mirrorBoard (play b w .white) := by
              dsimp only [bm, w']; rw [play_mirrorBoard, Fin.rev_rev]
            have hnow1m : ¬ HasFour H (play bm w' .white) .white := by
              rw [hbm_play]; exact fun h => hnow1 ((hasFour_mirrorBoard_iff _ .white).mp h)
            have hhf_mir : stateHF s175 = mirrorHF (stateHF s175) := by
              have h1 := congrArg stateHF hs_eq
              unfold mirrorState175 at h1
              rw [stateHF_packState175 (mirrorB19_high_zero _) (mirrorHF_high_zero _)] at h1
              exact h1
            have hw'_eqH : colH (stateHF s175) w'.val = colH (stateHF s175) w.val := by
              calc colH (stateHF s175) w'.val
                  = colH (mirrorHF (stateHF s175)) w'.val := by rw [← hhf_mir]
                _ = colH (stateHF s175) w'.rev.val := colH_mirrorHF (stateHF s175) w'
                _ = colH (stateHF s175) w.val := by rw [show w'.rev = w from Fin.rev_rev w]
            have hw'_eqF : colF (stateHF s175) w'.val = colF (stateHF s175) w.val := by
              calc colF (stateHF s175) w'.val
                  = colF (mirrorHF (stateHF s175)) w'.val := by rw [← hhf_mir]
                _ = colF (stateHF s175) w'.rev.val := colF_mirrorHF (stateHF s175) w'
                _ = colF (stateHF s175) w.val := by rw [show w'.rev = w from Fin.rev_rev w]
            have hact' :
                isSealed5 dag.cfg.cap (colH (stateHF s175) w'.val) (colF (stateHF s175) w'.val) = false ∨
                (isLive5 (colF (stateHF s175) w'.val) = true ∧
                 colH (stateHF s175) w'.val % 2 = 1 ∧
                 py w' = 0 ∧
                 ¬ (dag.cfg.fixedH = true ∧ dag.cfg.cap ≤ colH (stateHF s175) w'.val) ∧
                 (bm w').length + 1 = H) := by
              rw [hw'_eqH, hw'_eqF]
              rcases hact with hns | ⟨hlv, hodd, _, hnfx, htop⟩
              · exact Or.inl hns
              · right
                have hlen_bm : (bm w').length = (b w).length := by
                  simp [bm, w', Fin.rev_rev]
                have hpy'_zero : py w' = 0 :=
                  Classical.byContradiction fun hne0 => by
                  have hcl_bm : ClaimevenCol (colH (stateHF s175) w'.val) (bm w') := by
                    have hcs := hmm.col_sem w'; dsimp only at hcs
                    rw [hw'_eqH, hw'_eqF] at hcs
                    rcases (isLive5_iff (colF_lt _ w.val)).mp hlv with hf0 | hf3
                    · rw [hf0] at hcs; simp only at hcs
                      by_cases hlt : colH (stateHF s175) w.val < dag.cfg.cap
                      · rw [ite_eq_left hlt] at hcs; rw [hw'_eqH]; exact claimeven_of_eq hcs
                      · rw [ite_eq_right hlt] at hcs; rw [hw'_eqH]; exact hcs.2
                    · rw [hf3] at hcs; rw [hw'_eqH]; exact hcs.2
                  have hev_bm : ((bm w').length - colH (stateHF s175) w'.val) % 2 = 0 := by
                    have hHev := cf.H_even; have := hmm.height_ge w'; omega
                  have hlt_py := poisonValid_length_lt cf hBocc hcv
                    (fun d r' hr' hB => (hmm.exact_below d r' hr').1.mpr hB)
                    hblkm hcl_bm hev_bm (hpv w') hne0
                  obtain ⟨_, _, hltL, _, _⟩ := poisonValid_spec (hpv w') hne0
                  have := cf.lowH_le_H; omega
                exact ⟨hlv, hodd, hpy'_zero, hnfx, by rw [hlen_bm]; exact htop⟩
            obtain ⟨a, ps_in, ps_out, hst⟩ := hstep_col w'
            have hwm := stepActionCol_play_win ctxm hst hact' hnosym' hnow1m hchild
            rw [hbm_play] at hwm
            have hwb := won_mirrorBoard hwm
            rwa [mirrorBoard_involutive] at hwb
        -- Dispatch on `colF (stateHF s175) w.val`
        have hcs := hm.col_sem w; dsimp only at hcs
        have hge := hm.height_ge w
        have hf4 := colF_lt (stateHF s175) w.val
        -- Helper for deferred Claimeven reply in live sealed column `w`
        have do_live_sealed :
            isLive5 (colF (stateHF s175) w.val) = true →
            isSealed5 dag.cfg.cap (colH (stateHF s175) w.val) (colF (stateHF s175) w.val) = true →
            ((b w).length - colH (stateHF s175) w.val) % 2 = 0 →
            ClaimevenCol (colH (stateHF s175) w.val) (b w) →
            Won H (play b w .white) := by
          intro hlv hse hev hcl
          by_cases htop : (b w).length + 1 = H
          · have hodd : colH (stateHF s175) w.val % 2 = 1 := by
              have hHev := cf.H_even; omega
            have hpy0 : py w = 0 :=
              Classical.byContradiction fun hne0 => by
              have hlt_py := poisonValid_length_lt cf hBocc hcv
                (fun d r' hr' hB => (hm.exact_below d r' hr').1.mpr hB)
                hblk hcl hev (hpv w) hne0
              obtain ⟨_, _, hltL, _, _⟩ := poisonValid_spec (hpv w) hne0
              have := cf.lowH_le_H; omega
            have hnfx : ¬ (dag.cfg.fixedH = true ∧ dag.cfg.cap ≤ colH (stateHF s175) w.val) := by
              intro ⟨hfx, hle⟩; have hfe := cf.fixed_eq hfx; omega
            exact do_action (Or.inr ⟨hlv, hodd, hpy0, hnfx, htop⟩)
          · have hleg_w2 : Legal H (play b w .white) w := by
              unfold Legal at hlw ⊢
              rw [play_eq, List.length_append, List.length_singleton]; omega
            let b2 := play (play b w .white) w .black
            have hnow2 : ¬ HasFour H b2 .white := fun hw => hnow1 (hasFour_of_play_other (by decide) hw)
            by_cases hpois : py w ≠ 0 ∧ (b w).length + 1 = py w
            · obtain ⟨hne0, hpy_eq⟩ := hpois
              obtain ⟨_, _, hltL, _, hrf⟩ := poisonValid_spec (hpv w) hne0
              have hblk2 : HasFour H b2 .black := by
                refine realFour_B_plus_bit_hasFour cf hBocc hcv ?_ hltL ?_ hrf
                · intro d r' hr' hB
                  have hst := (hm.exact_below d r' hr').1.mpr hB
                  by_cases hdw : d = w
                  · subst hdw
                    change stone (play (play b d .white) d .black d) r' = some .black
                    rw [play_eq, play_eq, stone_append, ite_eq_left
                      (by rw [List.length_append, List.length_singleton]; exact Nat.lt_of_lt_of_le hr' (by omega)),
                      stone_append, ite_eq_left (Nat.lt_of_lt_of_le hr' hge)]
                    exact hst
                  · change stone (play (play b w .white) w .black d) r' = some .black
                    rw [play_ne _ w d .black hdw, play_ne b w d .white hdw]; exact hst
                · change stone (play (play b w .white) w .black w) (py w) = some .black
                  rw [play_eq, play_eq, stone_append, List.length_append, List.length_singleton,
                      hpy_eq, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
              exact won_step_black htm1 hnow1 hleg_w2 (won_of_hasFour_black hblk2 hnow2)
            · have hcl1 : ClaimevenCol (colH (stateHF s175) w.val) (play b w .white w) := by
                rw [play_eq]; exact claimeven_play_white hcl hge hev
              have hcl2 : ClaimevenCol (colH (stateHF s175) w.val) (b2 w) := by
                change ClaimevenCol (colH (stateHF s175) w.val) (play (play b w .white) w .black w)
                rw [play_eq]
                exact claimeven_play_black hcl1
                  (by rw [play_eq, List.length_append, List.length_singleton]; omega)
                  (by rw [play_eq, List.length_append, List.length_singleton]; omega)
              have hlen2 : (b2 w).length = (b w).length + 2 := by
                change (play (play b w .white) w .black w).length = (b w).length + 2
                rw [play_eq, play_eq, List.length_append, List.length_append, List.length_singleton, List.length_singleton]
              have hm2 : Matches5 H dag.cfg s175 b2 := by
                refine ⟨valid_play hval1 hleg_w2, by rw [toMove_play, htm1]; rfl, ?_, ?_, ?_⟩
                · intro c
                  by_cases hcw : c = w
                  · subst hcw; omega
                  · change colH (stateHF s175) c.val ≤ (play (play b w .white) w .black c).length
                    rw [play_ne _ w c .black hcw, play_ne b w c .white hcw]; exact hm.height_ge c
                · intro c r' hr'
                  by_cases hcw : c = w
                  · subst hcw
                    have hst : stone (b2 c) r' = stone (b c) r' := by
                      change stone (play (play b c .white) c .black c) r' = stone (b c) r'
                      rw [play_eq, play_eq, stone_append, ite_eq_left
                        (by rw [List.length_append, List.length_singleton]; exact Nat.lt_of_lt_of_le hr' (by omega)),
                        stone_append, ite_eq_left (Nat.lt_of_lt_of_le hr' hge)]
                    rw [hst]; exact hm.exact_below c r' hr'
                  · change (stone (play (play b w .white) w .black c) r' = some .black ↔ _) ∧
                           (stone (play (play b w .white) w .black c) r' = some .white ↔ _)
                    rw [play_ne _ w c .black hcw, play_ne b w c .white hcw]; exact hm.exact_below c r' hr'
                · intro c; dsimp only
                  by_cases hcw : c = w
                  · subst hcw
                    rcases (isLive5_iff (colF_lt _ c.val)).mp hlv with hf0 | hf3
                    · rw [hf0] at hcs ⊢; simp only at hcs ⊢
                      by_cases hlt : colH (stateHF s175) c.val < dag.cfg.cap
                      · exfalso
                        have hns := (isSealed5_iff dag.cfg.cap _ _).mpr ⟨hf0, hlt⟩
                        rw [hns] at hse; cases hse
                      · rw [ite_eq_right hlt]; exact ⟨by omega, hcl2⟩
                    · rw [hf3]; exact ⟨by omega, hcl2⟩
                  · change match colF (stateHF s175) c.val with | _ => _
                    have hne_b2 : b2 c = b c := by
                      change play (play b w .white) w .black c = b c
                      rw [play_ne _ w c .black hcw, play_ne b w c .white hcw]
                    rw [hne_b2]; exact hm.col_sem c
              have hrem2 : 7 * H - totalStones b2 ≤ rem := by
                have hts : totalStones b2 = totalStones b + 2 := by
                  change totalStones (play (play b w .white) w .black) = totalStones b + 2
                  rw [totalStones_play, totalStones_play]
                have hle := totalStones_le hm.valid
                have hlt := totalStones_lt_of_col hm.valid hlw
                omega
              exact won_step_black htm1 hnow1 hleg_w2 (ih b2 hrem2 hm2 hnow2)
        -- Now case split on `colF (stateHF s175) w.val`
        match hf_eq : colF (stateHF s175) w.val, hf4 with
        | 0, _ =>
            rw [hf_eq] at hcs; simp only at hcs
            by_cases hlt : colH (stateHF s175) w.val < dag.cfg.cap
            · exact do_action (Or.inl ((isSealed5_iff dag.cfg.cap _ _).mpr ⟨hf_eq, hlt⟩))
            · rw [ite_eq_right hlt] at hcs
              have hse : isSealed5 dag.cfg.cap (colH (stateHF s175) w.val) (colF (stateHF s175) w.val) = true := by
                cases hs : isSealed5 dag.cfg.cap (colH (stateHF s175) w.val) (colF (stateHF s175) w.val)
                · exact absurd ((isSealed5_iff dag.cfg.cap _ _).mp hs).2 hlt
                · rfl
              exact do_live_sealed (by rw [hf_eq]; rfl) hse hcs.1 hcs.2
        | 1, _ =>
            rw [hf_eq] at hcs; simp only at hcs; unfold Legal at hlw; omega
        | 2, _ =>
            rw [hf_eq] at hcs; simp only at hcs
            obtain ⟨hodd, hpar, k, hk, hfl⟩ := hcs
            have hleg_w2 : Legal H (play b w .white) w := by
              unfold Legal at hlw ⊢
              rw [play_eq, List.length_append, List.length_singleton]
              have hHev := cf.H_even; omega
            let b2 := play (play b w .white) w .black
            have hnow2 : ¬ HasFour H b2 .white := fun hw => hnow1 (hasFour_of_play_other (by decide) hw)
            have hfl1 : FlippedCol (colH (stateHF s175) w.val) k (play b w .white w) := by
              rw [play_eq]; exact flipped_play_white hfl hk hpar
            have hfl2 : FlippedCol (colH (stateHF s175) w.val) k (b2 w) := by
              change FlippedCol (colH (stateHF s175) w.val) k (play (play b w .white) w .black w)
              rw [play_eq]
              exact flipped_play_black hfl1
                (by rw [play_eq, List.length_append, List.length_singleton]; omega)
                (by rw [play_eq, List.length_append, List.length_singleton]; omega)
            have hlen2 : (b2 w).length = (b w).length + 2 := by
              change (play (play b w .white) w .black w).length = (b w).length + 2
              rw [play_eq, play_eq, List.length_append, List.length_append, List.length_singleton, List.length_singleton]
            have hm2 : Matches5 H dag.cfg s175 b2 := by
              refine ⟨valid_play hval1 hleg_w2, by rw [toMove_play, htm1]; rfl, ?_, ?_, ?_⟩
              · intro c
                by_cases hcw : c = w
                · subst hcw; omega
                · change colH (stateHF s175) c.val ≤ (play (play b w .white) w .black c).length
                  rw [play_ne _ w c .black hcw, play_ne b w c .white hcw]; exact hm.height_ge c
              · intro c r' hr'
                by_cases hcw : c = w
                · subst hcw
                  have hst : stone (b2 c) r' = stone (b c) r' := by
                    change stone (play (play b c .white) c .black c) r' = stone (b c) r'
                    rw [play_eq, play_eq, stone_append, ite_eq_left
                      (by rw [List.length_append, List.length_singleton]; exact Nat.lt_of_lt_of_le hr' (by omega)),
                      stone_append, ite_eq_left (Nat.lt_of_lt_of_le hr' hge)]
                  rw [hst]; exact hm.exact_below c r' hr'
                · change (stone (play (play b w .white) w .black c) r' = some .black ↔ _) ∧
                         (stone (play (play b w .white) w .black c) r' = some .white ↔ _)
                  rw [play_ne _ w c .black hcw, play_ne b w c .white hcw]; exact hm.exact_below c r' hr'
              · intro c; dsimp only
                by_cases hcw : c = w
                · subst hcw; rw [hf_eq]; exact ⟨hodd, by omega, k, by omega, hfl2⟩
                · have hne_b2 : b2 c = b c := by
                    change play (play b w .white) w .black c = b c
                    rw [play_ne _ w c .black hcw, play_ne b w c .white hcw]
                  rw [hne_b2]; exact hm.col_sem c
            have hrem2 : 7 * H - totalStones b2 ≤ rem := by
              have hts : totalStones b2 = totalStones b + 2 := by
                change totalStones (play (play b w .white) w .black) = totalStones b + 2
                rw [totalStones_play, totalStones_play]
              have hlt := totalStones_lt_of_col hm.valid hlw
              omega
            exact won_step_black htm1 hnow1 hleg_w2 (ih b2 hrem2 hm2 hnow2)
        | 3, _ =>
            rw [hf_eq] at hcs; simp only at hcs
            exact do_live_sealed (by rw [hf_eq]; rfl) (by rw [hf_eq]; rfl) hcs.1 hcs.2

private theorem swv_if_eq (se : Bool) (a b : Nat) :
    (if se then Nat.land (if se then a else 0) b else 0) =
    (if se then Nat.land a b else 0) := by
  cases se <;> rfl

/-- Soundness of a single `check5Step` verification step (dispatches `tag = 1`, `tag = 0`, `tag = 2`). -/
private theorem check5Step_sound {dag : C5Dag} {H i s175 ps ps' : Nat} {b : Board}
    (cf : CfgFacts dag.cfg H)
    (hstep : check5Step dag i s175 ps = some ps')
    (hm : Matches5 H dag.cfg s175 b)
    (hnow : ¬ HasFour H b .white)
    (hchild : ∀ childIdx < i,
      let s' := PTree.get175 dag.chunkLog dag.stateDepth dag.stateTree childIdx
      (s' ≠ 0 → ∃ ps0 ps1, check5Step dag childIdx s' ps0 = some ps1) ∧
      (∀ b', Matches5 H dag.cfg s' b' → ¬ HasFour H b' .white → Won H b')) :
    Won H b := by
  unfold check5Step at hstep
  dsimp only at hstep
  change (if !(Nat.beq (Nat.land (stateB s175) (occMask (stateHF s175))) (stateB s175) &&
               colValid5 dag.cfg (colH (stateHF s175) 0) (colF (stateHF s175) 0) &&
               colValid5 dag.cfg (colH (stateHF s175) 1) (colF (stateHF s175) 1) &&
               colValid5 dag.cfg (colH (stateHF s175) 2) (colF (stateHF s175) 2) &&
               colValid5 dag.cfg (colH (stateHF s175) 3) (colF (stateHF s175) 3) &&
               colValid5 dag.cfg (colH (stateHF s175) 4) (colF (stateHF s175) 4) &&
               colValid5 dag.cfg (colH (stateHF s175) 5) (colF (stateHF s175) 5) &&
               colValid5 dag.cfg (colH (stateHF s175) 6) (colF (stateHF s175) 6)) then none
          else _) = some ps' at hstep
  cases hpre : (Nat.beq (Nat.land (stateB s175) (occMask (stateHF s175))) (stateB s175) &&
               colValid5 dag.cfg (colH (stateHF s175) 0) (colF (stateHF s175) 0) &&
               colValid5 dag.cfg (colH (stateHF s175) 1) (colF (stateHF s175) 1) &&
               colValid5 dag.cfg (colH (stateHF s175) 2) (colF (stateHF s175) 2) &&
               colValid5 dag.cfg (colH (stateHF s175) 3) (colF (stateHF s175) 3) &&
               colValid5 dag.cfg (colH (stateHF s175) 4) (colF (stateHF s175) 4) &&
               colValid5 dag.cfg (colH (stateHF s175) 5) (colF (stateHF s175) 5) &&
               colValid5 dag.cfg (colH (stateHF s175) 6) (colF (stateHF s175) 6))
  · rw [hpre] at hstep; simp at hstep
  · rw [hpre] at hstep; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
    simp only [Bool.and_eq_true, Nat.beq_eq] at hpre
    have hBocc : ∀ q, (stateB s175).testBit q = true → (occMask (stateHF s175)).testBit q = true :=
      nat_land_self_iff.mp hpre.1.1.1.1.1.1.1
    have hcv : ∀ c : Fin 7, colValid5 dag.cfg (colH (stateHF s175) c.val) (colF (stateHF s175) c.val) = true :=
      fun c => fin7_cases (P := fun c => colValid5 dag.cfg (colH (stateHF s175) c.val) (colF (stateHF s175) c.val) = true)
        hpre.1.1.1.1.1.1.2 hpre.1.1.1.1.1.2 hpre.1.1.1.1.2
        hpre.1.1.1.2 hpre.1.1.2 hpre.1.2 hpre.2 c
    change (if realFourLit (stateB s175) then none else _) = some ps' at hstep
    cases hrfB : realFourLit (stateB s175)
    · rw [hrfB] at hstep; simp only [Bool.false_eq_true, ↓reduceIte] at hstep
      let tag := Nat.land ps 3
      let symBit := Nat.beq (Nat.land (Nat.shiftRight ps 2) 1) 1
      let hasPy := Nat.beq (Nat.land (Nat.shiftRight ps 3) 1) 1
      let psA := Nat.shiftRight ps 4
      let py : Fin 7 → Nat := fun c =>
        if hasPy then Nat.land (Nat.shiftRight psA (Nat.mul 4 c.val)) 15 else 0
      let psB := if hasPy then Nat.shiftRight psA 28 else psA
      have hpv : ∀ c : Fin 7,
          poisonValid dag.cfg (stateB s175) c.val (colH (stateHF s175) c.val) (colF (stateHF s175) c.val) (py c) = true := by
        cases hhp : hasPy
        · intro c; dsimp only [py]; rw [hhp]; rfl
        · change (if hasPy && !(poisonValid dag.cfg (stateB s175) 0 (colH (stateHF s175) 0) (colF (stateHF s175) 0) (py 0) &&
              poisonValid dag.cfg (stateB s175) 1 (colH (stateHF s175) 1) (colF (stateHF s175) 1) (py 1) &&
              poisonValid dag.cfg (stateB s175) 2 (colH (stateHF s175) 2) (colF (stateHF s175) 2) (py 2) &&
              poisonValid dag.cfg (stateB s175) 3 (colH (stateHF s175) 3) (colF (stateHF s175) 3) (py 3) &&
              poisonValid dag.cfg (stateB s175) 4 (colH (stateHF s175) 4) (colF (stateHF s175) 4) (py 4) &&
              poisonValid dag.cfg (stateB s175) 5 (colH (stateHF s175) 5) (colF (stateHF s175) 5) (py 5) &&
              poisonValid dag.cfg (stateB s175) 6 (colH (stateHF s175) 6) (colF (stateHF s175) 6) (py 6)) then none else _) = some ps' at hstep
          rw [hhp] at hstep; simp only [Bool.true_and] at hstep
          have hpall :
              (poisonValid dag.cfg (stateB s175) 0 (colH (stateHF s175) 0) (colF (stateHF s175) 0) (py 0) &&
               poisonValid dag.cfg (stateB s175) 1 (colH (stateHF s175) 1) (colF (stateHF s175) 1) (py 1) &&
               poisonValid dag.cfg (stateB s175) 2 (colH (stateHF s175) 2) (colF (stateHF s175) 2) (py 2) &&
               poisonValid dag.cfg (stateB s175) 3 (colH (stateHF s175) 3) (colF (stateHF s175) 3) (py 3) &&
               poisonValid dag.cfg (stateB s175) 4 (colH (stateHF s175) 4) (colF (stateHF s175) 4) (py 4) &&
               poisonValid dag.cfg (stateB s175) 5 (colH (stateHF s175) 5) (colF (stateHF s175) 5) (py 5) &&
               poisonValid dag.cfg (stateB s175) 6 (colH (stateHF s175) 6) (colF (stateHF s175) 6) (py 6)) = true := by
            cases hb : (poisonValid dag.cfg (stateB s175) 0 (colH (stateHF s175) 0) (colF (stateHF s175) 0) (py 0) &&
               poisonValid dag.cfg (stateB s175) 1 (colH (stateHF s175) 1) (colF (stateHF s175) 1) (py 1) &&
               poisonValid dag.cfg (stateB s175) 2 (colH (stateHF s175) 2) (colF (stateHF s175) 2) (py 2) &&
               poisonValid dag.cfg (stateB s175) 3 (colH (stateHF s175) 3) (colF (stateHF s175) 3) (py 3) &&
               poisonValid dag.cfg (stateB s175) 4 (colH (stateHF s175) 4) (colF (stateHF s175) 4) (py 4) &&
               poisonValid dag.cfg (stateB s175) 5 (colH (stateHF s175) 5) (colF (stateHF s175) 5) (py 5) &&
               poisonValid dag.cfg (stateB s175) 6 (colH (stateHF s175) 6) (colF (stateHF s175) 6) (py 6))
            · rw [hb] at hstep; simp at hstep
            · rfl
          simp only [Bool.and_eq_true] at hpall
          exact fun c => fin7_cases (P := fun c => poisonValid dag.cfg (stateB s175) c.val (colH (stateHF s175) c.val) (colF (stateHF s175) c.val) (py c) = true)
            hpall.1.1.1.1.1.1 hpall.1.1.1.1.1.2 hpall.1.1.1.1.2
            hpall.1.1.1.2 hpall.1.1.2 hpall.1.2 hpall.2 c
      have hpy_ok : (hasPy && !(poisonValid dag.cfg (stateB s175) 0 (colH (stateHF s175) 0) (colF (stateHF s175) 0) (py 0) &&
          poisonValid dag.cfg (stateB s175) 1 (colH (stateHF s175) 1) (colF (stateHF s175) 1) (py 1) &&
          poisonValid dag.cfg (stateB s175) 2 (colH (stateHF s175) 2) (colF (stateHF s175) 2) (py 2) &&
          poisonValid dag.cfg (stateB s175) 3 (colH (stateHF s175) 3) (colF (stateHF s175) 3) (py 3) &&
          poisonValid dag.cfg (stateB s175) 4 (colH (stateHF s175) 4) (colF (stateHF s175) 4) (py 4) &&
          poisonValid dag.cfg (stateB s175) 5 (colH (stateHF s175) 5) (colF (stateHF s175) 5) (py 5) &&
          poisonValid dag.cfg (stateB s175) 6 (colH (stateHF s175) 6) (colF (stateHF s175) 6) (py 6))) = false := by
        have h0 : poisonValid dag.cfg (stateB s175) 0 (colH (stateHF s175) 0) (colF (stateHF s175) 0) (py 0) = true := hpv 0
        have h1 : poisonValid dag.cfg (stateB s175) 1 (colH (stateHF s175) 1) (colF (stateHF s175) 1) (py 1) = true := hpv 1
        have h2 : poisonValid dag.cfg (stateB s175) 2 (colH (stateHF s175) 2) (colF (stateHF s175) 2) (py 2) = true := hpv 2
        have h3 : poisonValid dag.cfg (stateB s175) 3 (colH (stateHF s175) 3) (colF (stateHF s175) 3) (py 3) = true := hpv 3
        have h4 : poisonValid dag.cfg (stateB s175) 4 (colH (stateHF s175) 4) (colF (stateHF s175) 4) (py 4) = true := hpv 4
        have h5 : poisonValid dag.cfg (stateB s175) 5 (colH (stateHF s175) 5) (colF (stateHF s175) 5) (py 5) = true := hpv 5
        have h6 : poisonValid dag.cfg (stateB s175) 6 (colH (stateHF s175) 6) (colF (stateHF s175) 6) (py 6) = true := hpv 6
        rw [h0, h1, h2, h3, h4, h5, h6]; simp
      have hstep' : (if Nat.beq tag 1 then
          if checkPlan5 dag.cfg (stateB s175) (Nat.xor (occMask (stateHF s175)) (stateB s175))
              (stateHF s175) (mkC dag.cfg (stateB s175) (stateHF s175))
              (colH (stateHF s175) 0) (colH (stateHF s175) 1) (colH (stateHF s175) 2)
              (colH (stateHF s175) 3) (colH (stateHF s175) 4) (colH (stateHF s175) 5) (colH (stateHF s175) 6)
              (colF (stateHF s175) 0) (colF (stateHF s175) 1) (colF (stateHF s175) 2)
              (colF (stateHF s175) 3) (colF (stateHF s175) 4) (colF (stateHF s175) 5) (colF (stateHF s175) 6)
              (py 0) (py 1) (py 2) (py 3) (py 4) (py 5) (py 6)
              (ownCol19Y dag.cfg 0 (colH (stateHF s175) 0) (colF (stateHF s175) 0) (py 0))
              (ownCol19Y dag.cfg 1 (colH (stateHF s175) 1) (colF (stateHF s175) 1) (py 1))
              (ownCol19Y dag.cfg 2 (colH (stateHF s175) 2) (colF (stateHF s175) 2) (py 2))
              (ownCol19Y dag.cfg 3 (colH (stateHF s175) 3) (colF (stateHF s175) 3) (py 3))
              (ownCol19Y dag.cfg 4 (colH (stateHF s175) 4) (colF (stateHF s175) 4) (py 4))
              (ownCol19Y dag.cfg 5 (colH (stateHF s175) 5) (colF (stateHF s175) 5) (py 5))
              (ownCol19Y dag.cfg 6 (colH (stateHF s175) 6) (colF (stateHF s175) 6) (py 6))
              (Nat.land psB 255) then some (Nat.shiftRight psB 8) else none
        else
          let WP := mkWP dag.cfg (Nat.xor (occMask (stateHF s175)) (stateB s175)) (stateHF s175) py
          let WV := mkWV dag.cfg (Nat.xor (occMask (stateHF s175)) (stateB s175)) (stateHF s175) py
          let C := mkC dag.cfg (stateB s175) (stateHF s175)
          let xp (c : Fin 7) := colExtraPDef dag.cfg c.val (colH (stateHF s175) c.val) (colF (stateHF s175) c.val) (py c)
          let xv (c : Fin 7) := colExtraVDef dag.cfg c.val (colH (stateHF s175) c.val) (colF (stateHF s175) c.val) (py c)
          let exP := Nat.lor (Nat.lor (Nat.lor (xp 0) (xp 1)) (Nat.lor (xp 2) (xp 3)))
                             (Nat.lor (Nat.lor (xp 4) (xp 5)) (xp 6))
          let exV := Nat.lor (Nat.lor (Nat.lor (xv 0) (xv 1)) (Nat.lor (xv 2) (xv 3)))
                             (Nat.lor (Nat.lor (xv 4) (xv 5)) (xv 6))
          let safeAll :=
            if !(canLit (Nat.lor WP exP) (Nat.lor WV exV) C) then true
            else if canLit WP WV C then false
            else
              let safe1 (c : Fin 7) : Bool :=
                if Nat.beq (xp c) 0 then true else !(canLit (Nat.lor WP (xp c)) (Nat.lor WV (xv c)) C)
              safe1 0 && safe1 1 && safe1 2 && safe1 3 && safe1 4 && safe1 5 && safe1 6
          if !safeAll then none
          else if Nat.beq tag 0 then
            let c1 := Nat.land psB 7
            let c2 := Nat.land (Nat.shiftRight psB 3) 7
            if Nat.ble (Nat.add c1 1) 7 && Nat.ble (Nat.add c2 1) 7 && !(Nat.beq c1 c2) &&
               !(isSealed5 dag.cfg.cap (colH (stateHF s175) c1) (colF (stateHF s175) c1)) &&
               !(isSealed5 dag.cfg.cap (colH (stateHF s175) c2) (colF (stateHF s175) c2)) &&
               realFourLit (Nat.lor (stateB s175) (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c1) (colH (stateHF s175) c1)))) &&
               realFourLit (Nat.lor (stateB s175) (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c2) (colH (stateHF s175) c2)))) then
              some (Nat.shiftRight psB 6)
            else none
          else if Nat.beq tag 2 then
            if symBit && !(Nat.beq s175 (mirrorState175 s175)) then none
            else
              match stepActionCol dag i (stateB s175) (stateHF s175) symBit 0 (colH (stateHF s175) 0) (colF (stateHF s175) 0) (py 0) psB with
              | none => none
              | some (a0, p1) =>
              match stepActionCol dag i (stateB s175) (stateHF s175) symBit 1 (colH (stateHF s175) 1) (colF (stateHF s175) 1) (py 1) p1 with
              | none => none
              | some (a1, p2) =>
              match stepActionCol dag i (stateB s175) (stateHF s175) symBit 2 (colH (stateHF s175) 2) (colF (stateHF s175) 2) (py 2) p2 with
              | none => none
              | some (a2, p3) =>
              match stepActionCol dag i (stateB s175) (stateHF s175) symBit 3 (colH (stateHF s175) 3) (colF (stateHF s175) 3) (py 3) p3 with
              | none => none
              | some (a3, p4) =>
              match stepActionCol dag i (stateB s175) (stateHF s175) symBit 4 (colH (stateHF s175) 4) (colF (stateHF s175) 4) (py 4) p4 with
              | none => none
              | some (a4, p5) =>
              match stepActionCol dag i (stateB s175) (stateHF s175) symBit 5 (colH (stateHF s175) 5) (colF (stateHF s175) 5) (py 5) p5 with
              | none => none
              | some (a5, p6) =>
              match stepActionCol dag i (stateB s175) (stateHF s175) symBit 6 (colH (stateHF s175) 6) (colF (stateHF s175) 6) (py 6) p6 with
              | none => none
              | some (a6, p7) =>
              if a0 || a1 || a2 || a3 || a4 || a5 || a6 then some p7 else none
          else none) = some ps' := by
        let swvRaw (c : Fin 7) : Nat :=
          if isSealed5 dag.cfg.cap (colH (stateHF s175) c.val) (colF (stateHF s175) c.val) then
            Nat.land
              (if isSealed5 dag.cfg.cap (colH (stateHF s175) c.val) (colF (stateHF s175) c.val) then
                 ownCol19Y dag.cfg c.val (colH (stateHF s175) c.val) (colF (stateHF s175) c.val) (py c)
               else 0)
              (nextCellCol19 dag.cfg.boardH c.val (colH (stateHF s175) c.val))
          else 0
        let WVraw := Nat.lor (Nat.xor (occMask (stateHF s175)) (stateB s175))
          (Nat.lor (Nat.lor (Nat.lor (swvRaw 0) (swvRaw 1)) (Nat.lor (swvRaw 2) (swvRaw 3)))
                   (Nat.lor (Nat.lor (swvRaw 4) (swvRaw 5)) (swvRaw 6)))
        have hWV_eq : WVraw = mkWV dag.cfg (Nat.xor (occMask (stateHF s175)) (stateB s175)) (stateHF s175) py := by
          dsimp only [WVraw, swvRaw]; unfold mkWV
          simp only [swv_if_eq]
        change (if hasPy && !(poisonValid dag.cfg (stateB s175) 0 (colH (stateHF s175) 0) (colF (stateHF s175) 0) (py 0) &&
            poisonValid dag.cfg (stateB s175) 1 (colH (stateHF s175) 1) (colF (stateHF s175) 1) (py 1) &&
            poisonValid dag.cfg (stateB s175) 2 (colH (stateHF s175) 2) (colF (stateHF s175) 2) (py 2) &&
            poisonValid dag.cfg (stateB s175) 3 (colH (stateHF s175) 3) (colF (stateHF s175) 3) (py 3) &&
            poisonValid dag.cfg (stateB s175) 4 (colH (stateHF s175) 4) (colF (stateHF s175) 4) (py 4) &&
            poisonValid dag.cfg (stateB s175) 5 (colH (stateHF s175) 5) (colF (stateHF s175) 5) (py 5) &&
            poisonValid dag.cfg (stateB s175) 6 (colH (stateHF s175) 6) (colF (stateHF s175) 6) (py 6)) then none
          else if Nat.beq tag 1 then
            if checkPlan5 dag.cfg (stateB s175) (Nat.xor (occMask (stateHF s175)) (stateB s175))
                (stateHF s175) (mkC dag.cfg (stateB s175) (stateHF s175))
                (colH (stateHF s175) 0) (colH (stateHF s175) 1) (colH (stateHF s175) 2)
                (colH (stateHF s175) 3) (colH (stateHF s175) 4) (colH (stateHF s175) 5) (colH (stateHF s175) 6)
                (colF (stateHF s175) 0) (colF (stateHF s175) 1) (colF (stateHF s175) 2)
                (colF (stateHF s175) 3) (colF (stateHF s175) 4) (colF (stateHF s175) 5) (colF (stateHF s175) 6)
                (py 0) (py 1) (py 2) (py 3) (py 4) (py 5) (py 6)
                (ownCol19Y dag.cfg 0 (colH (stateHF s175) 0) (colF (stateHF s175) 0) (py 0))
                (ownCol19Y dag.cfg 1 (colH (stateHF s175) 1) (colF (stateHF s175) 1) (py 1))
                (ownCol19Y dag.cfg 2 (colH (stateHF s175) 2) (colF (stateHF s175) 2) (py 2))
                (ownCol19Y dag.cfg 3 (colH (stateHF s175) 3) (colF (stateHF s175) 3) (py 3))
                (ownCol19Y dag.cfg 4 (colH (stateHF s175) 4) (colF (stateHF s175) 4) (py 4))
                (ownCol19Y dag.cfg 5 (colH (stateHF s175) 5) (colF (stateHF s175) 5) (py 5))
                (ownCol19Y dag.cfg 6 (colH (stateHF s175) 6) (colF (stateHF s175) 6) (py 6))
                (Nat.land psB 255) then some (Nat.shiftRight psB 8) else none
          else
            let WP := mkWP dag.cfg (Nat.xor (occMask (stateHF s175)) (stateB s175)) (stateHF s175) py
            let WV := WVraw
            let C := mkC dag.cfg (stateB s175) (stateHF s175)
            let xp (c : Fin 7) := colExtraPDef dag.cfg c.val (colH (stateHF s175) c.val) (colF (stateHF s175) c.val) (py c)
            let xv (c : Fin 7) := colExtraVDef dag.cfg c.val (colH (stateHF s175) c.val) (colF (stateHF s175) c.val) (py c)
            let exP := Nat.lor (Nat.lor (Nat.lor (xp 0) (xp 1)) (Nat.lor (xp 2) (xp 3)))
                               (Nat.lor (Nat.lor (xp 4) (xp 5)) (xp 6))
            let exV := Nat.lor (Nat.lor (Nat.lor (xv 0) (xv 1)) (Nat.lor (xv 2) (xv 3)))
                               (Nat.lor (Nat.lor (xv 4) (xv 5)) (xv 6))
            let safeAll :=
              if !(canLit (Nat.lor WP exP) (Nat.lor WV exV) C) then true
              else if canLit WP WV C then false
              else
                let safe1 (c : Fin 7) : Bool :=
                  if Nat.beq (xp c) 0 then true else !(canLit (Nat.lor WP (xp c)) (Nat.lor WV (xv c)) C)
                safe1 0 && safe1 1 && safe1 2 && safe1 3 && safe1 4 && safe1 5 && safe1 6
            if !safeAll then none
            else if Nat.beq tag 0 then
              let c1 := Nat.land psB 7
              let c2 := Nat.land (Nat.shiftRight psB 3) 7
              if Nat.ble (Nat.add c1 1) 7 && Nat.ble (Nat.add c2 1) 7 && !(Nat.beq c1 c2) &&
                 !(isSealed5 dag.cfg.cap (colH (stateHF s175) c1) (colF (stateHF s175) c1)) &&
                 !(isSealed5 dag.cfg.cap (colH (stateHF s175) c2) (colF (stateHF s175) c2)) &&
                 realFourLit (Nat.lor (stateB s175) (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c1) (colH (stateHF s175) c1)))) &&
                 realFourLit (Nat.lor (stateB s175) (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c2) (colH (stateHF s175) c2)))) then
                some (Nat.shiftRight psB 6)
              else none
            else if Nat.beq tag 2 then
              if symBit && !(Nat.beq s175 (mirrorState175 s175)) then none
              else
                match stepActionCol dag i (stateB s175) (stateHF s175) symBit 0 (colH (stateHF s175) 0) (colF (stateHF s175) 0) (py 0) psB with
                | none => none
                | some (a0, p1) =>
                match stepActionCol dag i (stateB s175) (stateHF s175) symBit 1 (colH (stateHF s175) 1) (colF (stateHF s175) 1) (py 1) p1 with
                | none => none
                | some (a1, p2) =>
                match stepActionCol dag i (stateB s175) (stateHF s175) symBit 2 (colH (stateHF s175) 2) (colF (stateHF s175) 2) (py 2) p2 with
                | none => none
                | some (a2, p3) =>
                match stepActionCol dag i (stateB s175) (stateHF s175) symBit 3 (colH (stateHF s175) 3) (colF (stateHF s175) 3) (py 3) p3 with
                | none => none
                | some (a3, p4) =>
                match stepActionCol dag i (stateB s175) (stateHF s175) symBit 4 (colH (stateHF s175) 4) (colF (stateHF s175) 4) (py 4) p4 with
                | none => none
                | some (a4, p5) =>
                match stepActionCol dag i (stateB s175) (stateHF s175) symBit 5 (colH (stateHF s175) 5) (colF (stateHF s175) 5) (py 5) p5 with
                | none => none
                | some (a5, p6) =>
                match stepActionCol dag i (stateB s175) (stateHF s175) symBit 6 (colH (stateHF s175) 6) (colF (stateHF s175) 6) (py 6) p6 with
                | none => none
                | some (a6, p7) =>
                if a0 || a1 || a2 || a3 || a4 || a5 || a6 then some p7 else none
            else none) = some ps' at hstep
        rw [hpy_ok, hWV_eq] at hstep; simp only [Bool.false_eq_true, ↓reduceIte] at hstep
        exact hstep
      have ctx : StepCtx H dag.cfg s175 py b := ⟨cf, hm, hBocc, hcv, hpv⟩
      cases htag1 : Nat.beq tag 1
      · rw [htag1] at hstep'; simp only [Bool.false_eq_true, ↓reduceIte] at hstep'
        let WP := mkWP dag.cfg (Nat.xor (occMask (stateHF s175)) (stateB s175)) (stateHF s175) py
        let WV := mkWV dag.cfg (Nat.xor (occMask (stateHF s175)) (stateB s175)) (stateHF s175) py
        let C := mkC dag.cfg (stateB s175) (stateHF s175)
        let xp : Fin 7 → Nat := fun c => colExtraPDef dag.cfg c.val (colH (stateHF s175) c.val) (colF (stateHF s175) c.val) (py c)
        let xv : Fin 7 → Nat := fun c => colExtraVDef dag.cfg c.val (colH (stateHF s175) c.val) (colF (stateHF s175) c.val) (py c)
        let exP := Nat.lor (Nat.lor (Nat.lor (xp 0) (xp 1)) (Nat.lor (xp 2) (xp 3)))
                           (Nat.lor (Nat.lor (xp 4) (xp 5)) (xp 6))
        let exV := Nat.lor (Nat.lor (Nat.lor (xv 0) (xv 1)) (Nat.lor (xv 2) (xv 3)))
                           (Nat.lor (Nat.lor (xv 4) (xv 5)) (xv 6))
        let safeAll :=
          if !(canLit (Nat.lor WP exP) (Nat.lor WV exV) C) then true
          else if canLit WP WV C then false
          else
            let safe1 (c : Fin 7) : Bool :=
              if Nat.beq (xp c) 0 then true else !(canLit (Nat.lor WP (xp c)) (Nat.lor WV (xv c)) C)
            safe1 0 && safe1 1 && safe1 2 && safe1 3 && safe1 4 && safe1 5 && safe1 6
        change (if !safeAll then none else _) = some ps' at hstep'
        cases hsf : safeAll
        · rw [hsf] at hstep'; simp at hstep'
        · rw [hsf] at hstep'; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep'
          have hsafe := safeAll_extract cf hsf
          cases htag0 : Nat.beq tag 0
          · rw [htag0] at hstep'; simp only [Bool.false_eq_true, ↓reduceIte] at hstep'
            cases htag2 : Nat.beq tag 2
            · rw [htag2] at hstep'; simp at hstep'
            · rw [htag2] at hstep'; simp only [↓reduceIte] at hstep'
              have hsym : symBit = true → s175 = mirrorState175 s175 := by
                intro hsb
                cases heqm : Nat.beq s175 (mirrorState175 s175)
                · rw [hsb, heqm] at hstep'; simp at hstep'
                · exact Nat.beq_eq.mp heqm
              have hsym_f : (symBit && !(Nat.beq s175 (mirrorState175 s175))) = false := by
                cases hsb : symBit
                · rfl
                · have heq : Nat.beq s175 (mirrorState175 s175) = true := Nat.beq_eq.mpr (hsym hsb)
                  rw [heq]; rfl
              rw [hsym_f] at hstep'; simp only [Bool.false_eq_true, ↓reduceIte] at hstep'
              cases hs0 : stepActionCol dag i (stateB s175) (stateHF s175) symBit 0 (colH (stateHF s175) 0) (colF (stateHF s175) 0) (py 0) psB with
              | none => rw [hs0] at hstep'; cases hstep'
              | some r0 =>
                rcases r0 with ⟨a0, p1⟩; rw [hs0] at hstep'; dsimp only at hstep'
                cases hs1 : stepActionCol dag i (stateB s175) (stateHF s175) symBit 1 (colH (stateHF s175) 1) (colF (stateHF s175) 1) (py 1) p1 with
                | none => rw [hs1] at hstep'; cases hstep'
                | some r1 =>
                  rcases r1 with ⟨a1, p2⟩; rw [hs1] at hstep'; dsimp only at hstep'
                  cases hs2 : stepActionCol dag i (stateB s175) (stateHF s175) symBit 2 (colH (stateHF s175) 2) (colF (stateHF s175) 2) (py 2) p2 with
                  | none => rw [hs2] at hstep'; cases hstep'
                  | some r2 =>
                    rcases r2 with ⟨a2, p3⟩; rw [hs2] at hstep'; dsimp only at hstep'
                    cases hs3 : stepActionCol dag i (stateB s175) (stateHF s175) symBit 3 (colH (stateHF s175) 3) (colF (stateHF s175) 3) (py 3) p3 with
                    | none => rw [hs3] at hstep'; cases hstep'
                    | some r3 =>
                      rcases r3 with ⟨a3, p4⟩; rw [hs3] at hstep'; dsimp only at hstep'
                      cases hs4 : stepActionCol dag i (stateB s175) (stateHF s175) symBit 4 (colH (stateHF s175) 4) (colF (stateHF s175) 4) (py 4) p4 with
                      | none => rw [hs4] at hstep'; cases hstep'
                      | some r4 =>
                        rcases r4 with ⟨a4, p5⟩; rw [hs4] at hstep'; dsimp only at hstep'
                        cases hs5 : stepActionCol dag i (stateB s175) (stateHF s175) symBit 5 (colH (stateHF s175) 5) (colF (stateHF s175) 5) (py 5) p5 with
                        | none => rw [hs5] at hstep'; cases hstep'
                        | some r5 =>
                          rcases r5 with ⟨a5, p6⟩; rw [hs5] at hstep'; dsimp only at hstep'
                          cases hs6 : stepActionCol dag i (stateB s175) (stateHF s175) symBit 6 (colH (stateHF s175) 6) (colF (stateHF s175) 6) (py 6) p6 with
                          | none => rw [hs6] at hstep'; cases hstep'
                          | some r6 =>
                            rcases r6 with ⟨a6, p7⟩; rw [hs6] at hstep'; dsimp only at hstep'
                            have hany : (a0 || a1 || a2 || a3 || a4 || a5 || a6) = true := by
                              cases ha : (a0 || a1 || a2 || a3 || a4 || a5 || a6)
                              · rw [ha] at hstep'; simp at hstep'
                              · rfl
                            exact tag2_sound cf hBocc hcv hpv hsafe hsym hs0 hs1 hs2 hs3 hs4 hs5 hs6 hany hchild
                              (7 * H - totalStones b) b (Nat.le_refl _) hm hnow
          · rw [htag0] at hstep'; simp only [↓reduceIte] at hstep'
            by_cases hblk : HasFour H b .black
            · exact won_of_hasFour_black hblk hnow
            · let c1 := Nat.land psB 7
              let c2 := Nat.land (Nat.shiftRight psB 3) 7
              have hdt : (Nat.ble (Nat.add c1 1) 7 && Nat.ble (Nat.add c2 1) 7 && !(Nat.beq c1 c2) &&
                 !(isSealed5 dag.cfg.cap (colH (stateHF s175) c1) (colF (stateHF s175) c1)) &&
                 !(isSealed5 dag.cfg.cap (colH (stateHF s175) c2) (colF (stateHF s175) c2)) &&
                 realFourLit (Nat.lor (stateB s175) (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c1) (colH (stateHF s175) c1)))) &&
                 realFourLit (Nat.lor (stateB s175) (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c2) (colH (stateHF s175) c2))))) = true := by
                cases hd : (Nat.ble (Nat.add c1 1) 7 && Nat.ble (Nat.add c2 1) 7 && !(Nat.beq c1 c2) &&
                   !(isSealed5 dag.cfg.cap (colH (stateHF s175) c1) (colF (stateHF s175) c1)) &&
                   !(isSealed5 dag.cfg.cap (colH (stateHF s175) c2) (colF (stateHF s175) c2)) &&
                   realFourLit (Nat.lor (stateB s175) (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c1) (colH (stateHF s175) c1)))) &&
                   realFourLit (Nat.lor (stateB s175) (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c2) (colH (stateHF s175) c2)))))
                · rw [hd] at hstep'; cases hstep'
                · rfl
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdt
              exact doubleThreat_sound ctx hnow
                (fun w hlw => safeCol_no_white_win ctx hblk w hlw (hsafe w))
                (by have := nat_ble_true hdt.1.1.1.1.1.1; change c1 + 1 ≤ 7 at this; omega)
                (by have := nat_ble_true hdt.1.1.1.1.1.2; change c2 + 1 ≤ 7 at this; omega)
                (fun heq => by rw [heq] at hdt; simp at hdt)
                hdt.1.1.1.2 hdt.1.1.2 hdt.1.2 hdt.2
      · rw [htag1] at hstep'; simp only [↓reduceIte] at hstep'
        have hplan : checkPlan5 dag.cfg (stateB s175) (Nat.xor (occMask (stateHF s175)) (stateB s175))
              (stateHF s175) (mkC dag.cfg (stateB s175) (stateHF s175))
              (colH (stateHF s175) 0) (colH (stateHF s175) 1) (colH (stateHF s175) 2)
              (colH (stateHF s175) 3) (colH (stateHF s175) 4) (colH (stateHF s175) 5) (colH (stateHF s175) 6)
              (colF (stateHF s175) 0) (colF (stateHF s175) 1) (colF (stateHF s175) 2)
              (colF (stateHF s175) 3) (colF (stateHF s175) 4) (colF (stateHF s175) 5) (colF (stateHF s175) 6)
              (py 0) (py 1) (py 2) (py 3) (py 4) (py 5) (py 6)
              (ownCol19Y dag.cfg 0 (colH (stateHF s175) 0) (colF (stateHF s175) 0) (py 0))
              (ownCol19Y dag.cfg 1 (colH (stateHF s175) 1) (colF (stateHF s175) 1) (py 1))
              (ownCol19Y dag.cfg 2 (colH (stateHF s175) 2) (colF (stateHF s175) 2) (py 2))
              (ownCol19Y dag.cfg 3 (colH (stateHF s175) 3) (colF (stateHF s175) 3) (py 3))
              (ownCol19Y dag.cfg 4 (colH (stateHF s175) 4) (colF (stateHF s175) 4) (py 4))
              (ownCol19Y dag.cfg 5 (colH (stateHF s175) 5) (colF (stateHF s175) 5) (py 5))
              (ownCol19Y dag.cfg 6 (colH (stateHF s175) 6) (colF (stateHF s175) 6) (py 6))
              (Nat.land psB 255) = true := by
          cases hp : checkPlan5 dag.cfg (stateB s175) (Nat.xor (occMask (stateHF s175)) (stateB s175))
              (stateHF s175) (mkC dag.cfg (stateB s175) (stateHF s175))
              (colH (stateHF s175) 0) (colH (stateHF s175) 1) (colH (stateHF s175) 2)
              (colH (stateHF s175) 3) (colH (stateHF s175) 4) (colH (stateHF s175) 5) (colH (stateHF s175) 6)
              (colF (stateHF s175) 0) (colF (stateHF s175) 1) (colF (stateHF s175) 2)
              (colF (stateHF s175) 3) (colF (stateHF s175) 4) (colF (stateHF s175) 5) (colF (stateHF s175) 6)
              (py 0) (py 1) (py 2) (py 3) (py 4) (py 5) (py 6)
              (ownCol19Y dag.cfg 0 (colH (stateHF s175) 0) (colF (stateHF s175) 0) (py 0))
              (ownCol19Y dag.cfg 1 (colH (stateHF s175) 1) (colF (stateHF s175) 1) (py 1))
              (ownCol19Y dag.cfg 2 (colH (stateHF s175) 2) (colF (stateHF s175) 2) (py 2))
              (ownCol19Y dag.cfg 3 (colH (stateHF s175) 3) (colF (stateHF s175) 3) (py 3))
              (ownCol19Y dag.cfg 4 (colH (stateHF s175) 4) (colF (stateHF s175) 4) (py 4))
              (ownCol19Y dag.cfg 5 (colH (stateHF s175) 5) (colF (stateHF s175) 5) (py 5))
              (ownCol19Y dag.cfg 6 (colH (stateHF s175) 6) (colF (stateHF s175) 6) (py 6))
              (Nat.land psB 255)
          · rw [hp] at hstep'; cases hstep'
          · rfl
        exact checkPlan5_sound ctx hnow hplan
    · rw [hrfB] at hstep; cases hstep

/-! ## Section 8: Top-Level Soundness Theorems -/

private theorem check5All_sound_lt {dag : C5Dag} {proofTree : PTree} {H : Nat}
    (hok : check5All dag proofTree = true)
    (hH : HeightOk dag.cfg H)
    (j : Nat) (hj_num : j < dag.numNodes) (hj_cap : j < 2 ^ (dag.stateDepth + dag.chunkLog)) :
    let s := PTree.get175 dag.chunkLog dag.stateDepth dag.stateTree j
    (s ≠ 0 → ∃ ps ps', check5Step dag j s ps = some ps') ∧
    (∀ b : Board, Matches5 H dag.cfg s b → ¬ HasFour H b .white → Won H b) := by
  unfold check5All at hok
  simp only [Bool.and_eq_true] at hok
  have cf : CfgFacts dag.cfg H := cfgFacts_of hok.1.1 hH
  have hsub : checkSubtree dag dag.stateDepth 0 dag.stateTree proofTree = true := hok.2
  induction j using Nat.strongRecOn with
  | ind j ih =>
      have hnode := checkSubtree_sound hsub hj_num hj_cap
      dsimp only at hnode ⊢
      refine ⟨fun hne => hnode.resolve_left hne, fun b hm hnow => ?_⟩
      rcases hnode with hz | ⟨ps, ps', hstep⟩
      · rw [hz] at hm
        exact absurd hm (matches5_zero_false cf.cap_ge6)
      · exact check5Step_sound cf hstep hm hnow (fun childIdx hlt =>
          ih childIdx hlt (Nat.lt_trans hlt hj_num) (Nat.lt_trans hlt hj_cap))

/-- **Main Soundness Theorem**: if `check5All dag proofTree = true` and `H` satisfies `HeightOk dag.cfg H`,
    then every node `i < dag.numNodes` in `dag` guarantees a forced Black win from any concrete
    `7 × H` board matching its state (provided White has not already won). -/
theorem check5All_sound {dag : C5Dag} {proofTree : PTree} {H : Nat}
    (hok : check5All dag proofTree = true)
    (hH : HeightOk dag.cfg H)
    (i : Nat) (hi : i < dag.numNodes) :
    ∀ b : Board,
      Matches5 H dag.cfg (PTree.get175 dag.chunkLog dag.stateDepth dag.stateTree i) b →
      ¬ HasFour H b .white → Won H b := by
  let M := 2 ^ (dag.stateDepth + dag.chunkLog)
  have hM_pos : 0 < M := Nat.two_pow_pos _
  let j := i % M
  have hj_cap : j < M := Nat.mod_lt i hM_pos
  have hj_le : j ≤ i := Nat.mod_le i M
  have hj_num : j < dag.numNodes := Nat.lt_of_le_of_lt hj_le hi
  intro b hm hnow
  rw [get175_mod] at hm
  exact (check5All_sound_lt hok hH j hj_num hj_cap).2 b hm hnow

/-- Root soundness at `i = dag.numNodes - 1`. -/
theorem check5All_root_sound {dag : C5Dag} {proofTree : PTree} {H : Nat}
    (hok : check5All dag proofTree = true)
    (hH : HeightOk dag.cfg H) :
    ∀ b : Board,
      Matches5 H dag.cfg
        (PTree.get175 dag.chunkLog dag.stateDepth dag.stateTree (dag.numNodes - 1)) b →
      ¬ HasFour H b .white → Won H b := by
  have hpos : 1 ≤ dag.numNodes := by
    unfold check5All at hok
    simp only [Bool.and_eq_true] at hok
    exact nat_ble_true hok.1.2
  exact check5All_sound hok hH (dag.numNodes - 1) (by omega)

end C4W7.Check5Sound

