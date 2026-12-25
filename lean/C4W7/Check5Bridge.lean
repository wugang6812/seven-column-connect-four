import C4W7.Check5Sound

/-!
# C4W7.Check5Bridge — Automated Bridge from `check5` Certificates to Physical `Won H`

Turns any verified `check5` certificate (`cert_ok : check5All dag proofTree = true` and
`root_state : PTree.get175 ... (dag.numNodes - 1) = root175`) into a concrete physical-board
`Won H` theorem for:
- Odd centre-tower White replies `play (towerPos n) w .white` (both fixed-height and
  universal even-height `∀ m, dag.cfg.cap + 2 ≤ 2 * m → Won (2 * m) ...`);
- Full even centre-tower Black-to-move positions `towerPos H`.

All root-state matching is discharged by a single height-independent computable checker
`checkMatches5Root : C5Cfg → Nat → Board → Bool`, while `¬ HasFour H ... .white` is proved
once for all heights `H`, tower heights `n`, and side replies `w ≠ 3`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero Mathlib.
-/

namespace C4W7.Check5Bridge

open C4W7 C4W7.ShiftRule C4W7.PackTree C4W7.Check5Core C4W7.Check5Sound

/-! ## Section 1: Height-Independent Computable `Matches5` Root Checker -/

/-- Check that every stone in column list `xs` starting at row `off` matches bitmask `B`. -/
def checkColStones (B cVal : Nat) : List Player → Nat → Bool
  | [], _ => true
  | p :: rest, r =>
      (match p with
       | .black => B.testBit (idx19 cVal r)
       | .white => !(B.testBit (idx19 cVal r))) &&
      checkColStones B cVal rest (r + 1)

/-- Check that column `c` of physical board `b` matches `s175` with `colF ∈ {0, 3}` and height `≤ cfg.cap`. -/
def checkColRoot (cfg : C5Cfg) (s175 : Nat) (b : Board) (c : Fin 7) : Bool :=
  let h := colH (stateHF s175) c.val
  let f := colF (stateHF s175) c.val
  let col := b c
  (Nat.beq f 0 || Nat.beq f 3) &&
  Nat.beq col.length h &&
  Nat.ble h cfg.cap &&
  checkColStones (stateB s175) c.val col 0

/-- Height-independent Boolean checker verifying that concrete board `b` matches `check5` root state `s175`. -/
def checkMatches5Root (cfg : C5Cfg) (s175 : Nat) (b : Board) : Bool :=
  (match toMove b with | .white => true | .black => false) &&
  checkColRoot cfg s175 b 0 && checkColRoot cfg s175 b 1 &&
  checkColRoot cfg s175 b 2 && checkColRoot cfg s175 b 3 &&
  checkColRoot cfg s175 b 4 && checkColRoot cfg s175 b 5 &&
  checkColRoot cfg s175 b 6

private theorem checkColStones_spec (B cVal : Nat) :
    ∀ (xs : List Player) (off r : Nat),
      checkColStones B cVal xs off = true →
      r < xs.length →
      (stone xs r = some .black ↔ B.testBit (idx19 cVal (off + r)) = true) ∧
      (stone xs r = some .white ↔ B.testBit (idx19 cVal (off + r)) = false)
  | [], _, _, _, hr => by cases hr
  | p :: rest, off, 0, hchk, _ => by
      unfold checkColStones at hchk
      rw [Bool.and_eq_true] at hchk
      simp only [stone, Nat.add_zero]
      cases p
      · simp only at hchk
        rw [hchk.1]
        constructor <;> simp
      · simp only [Bool.not_eq_true'] at hchk
        rw [hchk.1]
        constructor <;> simp
  | _ :: rest, off, r + 1, hchk, hr => by
      unfold checkColStones at hchk
      rw [Bool.and_eq_true] at hchk
      have ih := checkColStones_spec B cVal rest (off + 1) r hchk.2 (Nat.lt_of_succ_lt_succ hr)
      have heq : off + 1 + r = off + (r + 1) := by omega
      rwa [heq] at ih

private theorem checkColRoot_extract {cfg : C5Cfg} {s175 : Nat} {b : Board} {c : Fin 7}
    (h : checkColRoot cfg s175 b c = true) :
    (colF (stateHF s175) c.val = 0 ∨ colF (stateHF s175) c.val = 3) ∧
    (b c).length = colH (stateHF s175) c.val ∧
    colH (stateHF s175) c.val ≤ cfg.cap ∧
    checkColStones (stateB s175) c.val (b c) 0 = true := by
  unfold checkColRoot at h
  dsimp only at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at h
  have hle : colH (stateHF s175) c.val ≤ cfg.cap := by
    have := h.1.2
    exact Nat.le_of_ble_eq_true this
  exact ⟨h.1.1.1, h.1.1.2, hle, h.2⟩

/-- Any concrete board `b` passing `checkMatches5Root cfg s175 b = true` satisfies `Matches5 H cfg s175 b`
    for **every** height `H` satisfying `HeightOk cfg H`. -/
theorem matches5_of_checkMatches5Root {H : Nat} {cfg : C5Cfg} {s175 : Nat} {b : Board}
    (hH : HeightOk cfg H)
    (hchk : checkMatches5Root cfg s175 b = true) :
    Matches5 H cfg s175 b := by
  unfold checkMatches5Root at hchk
  simp only [Bool.and_eq_true] at hchk
  have htm : toMove b = .white := by
    have h := hchk.1.1.1.1.1.1.1
    cases htm' : toMove b
    · rw [htm'] at h; cases h
    · rfl
  have hcol : ∀ c : Fin 7, checkColRoot cfg s175 b c = true :=
    fin7_cases (P := fun c => checkColRoot cfg s175 b c = true)
      hchk.1.1.1.1.1.1.2 hchk.1.1.1.1.1.2 hchk.1.1.1.1.2
      hchk.1.1.1.2 hchk.1.1.2 hchk.1.2 hchk.2
  have hcap_le_H : cfg.cap ≤ H := by
    have h2 := hH.2
    cases hfx : cfg.fixedH
    · rw [hfx] at h2; simp only [Bool.false_eq_true, ↓reduceIte] at h2; omega
    · rw [hfx] at h2; simp only [↓reduceIte] at h2; omega
  refine ⟨?_, htm, ?_, ?_, ?_⟩
  · intro c
    obtain ⟨_, hlen, hle, _⟩ := checkColRoot_extract (hcol c)
    omega
  · intro c
    obtain ⟨_, hlen, _, _⟩ := checkColRoot_extract (hcol c)
    omega
  · intro c r hr
    obtain ⟨_, hlen, _, hst⟩ := checkColRoot_extract (hcol c)
    have hsp := checkColStones_spec (stateB s175) c.val (b c) 0 r hst (by omega)
    simpa only [Nat.zero_add] using hsp
  · intro c
    dsimp only
    obtain ⟨hf03, hlen, _, _⟩ := checkColRoot_extract (hcol c)
    rcases hf03 with hf0 | hf3
    · rw [hf0]; simp only
      by_cases hlt : colH (stateHF s175) c.val < cfg.cap
      · rw [ite_eq_left hlt]; exact hlen
      · rw [ite_eq_right hlt]
        exact ⟨by rw [hlen]; simp, fun r hr hge => by omega⟩
    · rw [hf3]; simp only
      exact ⟨by rw [hlen]; simp, fun r hr hge => by omega⟩

/-! ## Section 2: Universal `¬ HasFour` for Centre-Tower Side Replies -/

private theorem towerCol_stone : ∀ (m k : Nat), k < m → stone (towerCol m) k = some (turnPlayer k)
  | 0, _, hk => by cases hk
  | m + 1, k, hk => by
      simp only [towerCol, stone_append, towerCol_length]
      by_cases hlt : k < m
      · rw [ite_eq_left hlt]; exact towerCol_stone m k hlt
      · have heq : k = m := by omega
        rw [ite_eq_right hlt, ite_eq_left heq, heq]

/-- For **every** height `H`, tower height `n`, and side column `w ≠ 3`,
    White has no 4-in-a-row in `play (towerPos n) w .white`. -/
theorem towerPos_play_white_no_white_four (H n : Nat) (w : Fin 7) (hw : w ≠ 3) :
    ¬ HasFour H (play (towerPos n) w .white) .white := by
  intro hf
  have hwhite_loc : ∀ (c : Fin 7) (r : Nat),
      stone (play (towerPos n) w .white c) r = some .white →
      (c = 3 ∧ r % 2 = 1) ∨ (c = w ∧ r = 0) := by
    intro c r hs
    by_cases hcw : c = w
    · subst hcw
      rw [play_eq] at hs
      simp only [towerPos, ite_eq_right hw, List.nil_append] at hs
      cases r with
      | zero => exact Or.inr ⟨rfl, rfl⟩
      | succ r' => cases hs
    · rw [play_ne _ _ _ _ hcw] at hs
      by_cases hc3 : c = 3
      · subst hc3
        simp only [towerPos, ↓reduceIte] at hs
        have hlt : r < n := by simpa [towerCol_length] using stone_bound _ _ _ hs
        rw [towerCol_stone n r hlt] at hs
        unfold turnPlayer at hs
        by_cases he : r % 2 = 0
        · rw [ite_eq_left he] at hs; cases hs
        · exact Or.inl ⟨rfl, by omega⟩
      · simp only [towerPos, ite_eq_right hc3, stone] at hs; cases hs
  have no_dx1 : ∀ (dy : Int), ¬ (∃ x y : Int, HasFourDir H (play (towerPos n) w .white) .white x y 1 dy) := by
    rintro dy ⟨x, y, hd⟩
    obtain ⟨c0, hx0, _, _, hs0⟩ := cellAtInt_some (by simpa using hd 0)
    obtain ⟨c1, hx1, _, _, hs1⟩ := cellAtInt_some (by simpa using hd 1)
    obtain ⟨c2, hx2, _, _, hs2⟩ := cellAtInt_some (by simpa using hd 2)
    have h0 := hwhite_loc c0 _ hs0
    have h1 := hwhite_loc c1 _ hs1
    have h2 := hwhite_loc c2 _ hs2
    have hv0 : c0.val = 3 ∨ c0.val = w.val := by
      rcases h0 with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact Or.inl rfl; exact Or.inr rfl
    have hv1 : c1.val = 3 ∨ c1.val = w.val := by
      rcases h1 with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact Or.inl rfl; exact Or.inr rfl
    have hv2 : c2.val = 3 ∨ c2.val = w.val := by
      rcases h2 with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact Or.inl rfl; exact Or.inr rfl
    omega
  rcases hf with ⟨x, y, hd⟩ | h | h | h
  · obtain ⟨c0, hx0, hy0, _, hs0⟩ := cellAtInt_some (by simpa using hd 0)
    obtain ⟨c1, hx1, hy1, _, hs1⟩ := cellAtInt_some (by simpa using hd 1)
    have hc_eq : c0 = c1 := Fin.ext (by omega)
    subst hc_eq
    have hr_eq : (y + 1).toNat = y.toNat + 1 := by omega
    rw [hr_eq] at hs1
    rcases hwhite_loc c0 y.toNat hs0 with ⟨hc3, hp0⟩ | ⟨hcw, hr0⟩
    · rw [hc3] at hs1
      rcases hwhite_loc 3 (y.toNat + 1) hs1 with ⟨_, hp1⟩ | ⟨heq, _⟩
      · omega
      · exact hw heq.symm
    · rw [hcw] at hs1
      rcases hwhite_loc w (y.toNat + 1) hs1 with ⟨heq, _⟩ | ⟨_, hr1⟩
      · exact hw heq
      · omega
  · exact no_dx1 0 h
  · exact no_dx1 1 h
  · exact no_dx1 (-1) h

/-! ## Section 3: One-Shot Certificate Bridge Theorems -/

/-- **Bridge 1 (Odd Centre Tower + White Reply, general `HeightOk`)**:
    Given a verified `check5` certificate whose root matches `play (play (towerPos n) w .white) bFirst .black`,
    conclude `Won H (play (towerPos n) w .white)` for any height `H` satisfying `HeightOk dag.cfg H`. -/
theorem won_oddTower_reply_of_cert
    {dag : C5Dag} {proofTree : PTree} {root175 : Nat}
    {H n : Nat} {w : Fin 7} (bFirst : Fin 7)
    (hok : check5All dag proofTree = true)
    (hroot : PTree.get175 dag.chunkLog dag.stateDepth dag.stateTree (dag.numNodes - 1) = root175)
    (hH : HeightOk dag.cfg H)
    (hn_odd : n % 2 = 1)
    (hw : w ≠ 3)
    (hmatch : checkMatches5Root dag.cfg root175
        (play (play (towerPos n) w .white) bFirst .black) = true) :
    Won H (play (towerPos n) w .white) := by
  have hm1 : Matches5 H dag.cfg root175 (play (play (towerPos n) w .white) bFirst .black) :=
    matches5_of_checkMatches5Root hH hmatch
  have hleg : Legal H (play (towerPos n) w .white) bFirst := by
    have hv := hm1.valid bFirst
    rw [play_eq, List.length_append, List.length_singleton] at hv
    unfold Legal; omega
  have htm : toMove (play (towerPos n) w .white) = .black := by
    rw [toMove_play, toMove_towerPos]; simp [turnPlayer, hn_odd]
  have hnow0 : ¬ HasFour H (play (towerPos n) w .white) .white :=
    towerPos_play_white_no_white_four H n w hw
  have hnow1 : ¬ HasFour H (play (play (towerPos n) w .white) bFirst .black) .white :=
    fun h => hnow0 (hasFour_of_play_other (by decide) h)
  exact won_step_black htm hnow0 hleg
    (check5All_root_sound hok hH _ (by rw [hroot]; exact hm1) hnow1)

/-- **Bridge 2 (Odd Centre Tower + White Reply, Universal Even Heights `∀ m, cap + 2 ≤ 2 * m`)**:
    Instantiates a `fixedH = false` certificate across **all** even heights `2 * m ≥ dag.cfg.cap + 2`. -/
theorem won_oddTower_reply_univ_of_cert
    {dag : C5Dag} {proofTree : PTree} {root175 : Nat}
    {n : Nat} {w : Fin 7} (bFirst : Fin 7)
    (hok : check5All dag proofTree = true)
    (hroot : PTree.get175 dag.chunkLog dag.stateDepth dag.stateTree (dag.numNodes - 1) = root175)
    (hfx : dag.cfg.fixedH = false)
    (hn_odd : n % 2 = 1)
    (hw : w ≠ 3)
    (hmatch : checkMatches5Root dag.cfg root175
        (play (play (towerPos n) w .white) bFirst .black) = true) :
    ∀ m : Nat, dag.cfg.cap + 2 ≤ 2 * m → Won (2 * m) (play (towerPos n) w .white) := by
  intro m hm
  have hH : HeightOk dag.cfg (2 * m) := ⟨by omega, by rw [hfx]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hm⟩
  exact won_oddTower_reply_of_cert bFirst hok hroot hH hn_odd hw hmatch

/-- **Bridge 3 (Full Even Centre Tower `towerPos H`, Black to Move)**:
    Given a verified `check5` certificate whose root matches `play (towerPos H) bFirst .black`,
    conclude `Won H (towerPos H)`. -/
theorem won_fullTower_of_cert
    {dag : C5Dag} {proofTree : PTree} {root175 : Nat}
    {H : Nat} (bFirst : Fin 7)
    (hok : check5All dag proofTree = true)
    (hroot : PTree.get175 dag.chunkLog dag.stateDepth dag.stateTree (dag.numNodes - 1) = root175)
    (hH : HeightOk dag.cfg H)
    (hmatch : checkMatches5Root dag.cfg root175
        (play (towerPos H) bFirst .black) = true) :
    Won H (towerPos H) := by
  have hm1 : Matches5 H dag.cfg root175 (play (towerPos H) bFirst .black) :=
    matches5_of_checkMatches5Root hH hmatch
  have hleg : Legal H (towerPos H) bFirst := by
    have hv := hm1.valid bFirst
    rw [play_eq, List.length_append, List.length_singleton] at hv
    unfold Legal; omega
  have htm : toMove (towerPos H) = .black := by
    rw [toMove_towerPos]; simp [turnPlayer, hH.1]
  have hnow0 : ¬ HasFour H (towerPos H) .white :=
    towerPos_no_white_four H H
  have hnow1 : ¬ HasFour H (play (towerPos H) bFirst .black) .white :=
    fun h => hnow0 (hasFour_of_play_other (by decide) h)
  exact won_step_black htm hnow0 hleg
    (check5All_root_sound hok hH _ (by rw [hroot]; exact hm1) hnow1)

end C4W7.Check5Bridge
