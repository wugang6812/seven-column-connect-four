import C4W7.Check5Bridge
import C4W7.Certs.Open_H06_30.Cert
import C4W7.Certs.Open_H06_31.Cert
import C4W7.Certs.Open_H06_32.Cert
import C4W7.Certs.Open_H06_3330.Cert
import C4W7.Certs.Open_H06_3331.Cert
import C4W7.Certs.Open_H06_3332.Cert
import C4W7.Certs.H06_C5_W0.Cert
import C4W7.Certs.H06_C5_W1.Cert
import C4W7.Certs.H06_C5_W2.Cert
import C4W7.Certs.H06_Full.Cert
import C4W7.Certs.Open_Univ08_30.Cert
import C4W7.Certs.Open_Univ08_31.Cert
import C4W7.Certs.Open_Univ08_32.Cert
import C4W7.Certs.Open_Univ08_3330.Cert
import C4W7.Certs.Open_Univ08_3331.Cert
import C4W7.Certs.Open_Univ08_3332.Cert
import C4W7.Certs.H08_C5_W0.Cert
import C4W7.Certs.H08_C5_W1.Cert
import C4W7.Certs.H08_C5_W2.Cert
import C4W7.Certs.H08_C7_W0.Cert
import C4W7.Certs.H08_C7_W1.Cert
import C4W7.Certs.H08_C7_W2.Cert
import C4W7.Certs.H08_Full.Cert

/-!
# C4W7.BaseHeights — Unconditional Forced Black Win for 7×6, 7×8, and Universal Opening Towers (`H ≥ 8`)

Combines the 23 kernel-verified `check5` certificates (12 opening + 4 `H=6` + 7 `H=8`) with
`C4W7.Check5Bridge` and `C4W7.seven_even_win_of_all_odd_towers` to prove unconditionally:
- `connect4_7x6_black_win : WinFor 6 .black (7 * 6) emptyBoard`
- `connect4_7x8_black_win : WinFor 8 .black (7 * 8) emptyBoard`
- `open_univ08_tower1 : ∀ m ≥ 4, ∀ w < 3, Won (2 * m) (play (towerPos 1) w .white)`
- `open_univ08_tower3 : ∀ m ≥ 4, ∀ w < 3, Won (2 * m) (play (towerPos 3) w .white)`

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero Mathlib.
-/

namespace C4W7.BaseHeights

open C4W7 C4W7.Check5Core C4W7.Check5Sound C4W7.Check5Bridge

/-! ## Section 1: Universal Opening Towers (`towerPos 1` and `towerPos 3`, all even `H = 2 * m ≥ 8`) -/

/-- Universal forced Black win after `3 0` (`towerPos 1`, White plays col 0) for all even `H = 2 * m ≥ 8`. -/
theorem won_open_univ08_30 (m : Nat) (hm : 4 ≤ m) :
    Won (2 * m) (play (towerPos 1) 0 .white) :=
  won_oddTower_reply_univ_of_cert 5
    Certs.Open_Univ08_30.cert_ok Certs.Open_Univ08_30.root_state rfl rfl (by decide) (by decide) m (by change 8 ≤ 2 * m; omega)

/-- Universal forced Black win after `3 1` (`towerPos 1`, White plays col 1) for all even `H = 2 * m ≥ 8`. -/
theorem won_open_univ08_31 (m : Nat) (hm : 4 ≤ m) :
    Won (2 * m) (play (towerPos 1) 1 .white) :=
  won_oddTower_reply_univ_of_cert 1
    Certs.Open_Univ08_31.cert_ok Certs.Open_Univ08_31.root_state rfl rfl (by decide) (by decide) m (by change 8 ≤ 2 * m; omega)

/-- Universal forced Black win after `3 2` (`towerPos 1`, White plays col 2) for all even `H = 2 * m ≥ 8`. -/
theorem won_open_univ08_32 (m : Nat) (hm : 4 ≤ m) :
    Won (2 * m) (play (towerPos 1) 2 .white) :=
  won_oddTower_reply_univ_of_cert 5
    Certs.Open_Univ08_32.cert_ok Certs.Open_Univ08_32.root_state rfl rfl (by decide) (by decide) m (by change 8 ≤ 2 * m; omega)

/-- Universal forced Black win after `333 0` (`towerPos 3`, White plays col 0) for all even `H = 2 * m ≥ 8`. -/
theorem won_open_univ08_3330 (m : Nat) (hm : 4 ≤ m) :
    Won (2 * m) (play (towerPos 3) 0 .white) :=
  won_oddTower_reply_univ_of_cert 3
    Certs.Open_Univ08_3330.cert_ok Certs.Open_Univ08_3330.root_state rfl rfl (by decide) (by decide) m (by change 8 ≤ 2 * m; omega)

/-- Universal forced Black win after `333 1` (`towerPos 3`, White plays col 1) for all even `H = 2 * m ≥ 8`. -/
theorem won_open_univ08_3331 (m : Nat) (hm : 4 ≤ m) :
    Won (2 * m) (play (towerPos 3) 1 .white) :=
  won_oddTower_reply_univ_of_cert 3
    Certs.Open_Univ08_3331.cert_ok Certs.Open_Univ08_3331.root_state rfl rfl (by decide) (by decide) m (by change 8 ≤ 2 * m; omega)

/-- Universal forced Black win after `333 2` (`towerPos 3`, White plays col 2) for all even `H = 2 * m ≥ 8`. -/
theorem won_open_univ08_3332 (m : Nat) (hm : 4 ≤ m) :
    Won (2 * m) (play (towerPos 3) 2 .white) :=
  won_oddTower_reply_univ_of_cert 3
    Certs.Open_Univ08_3332.cert_ok Certs.Open_Univ08_3332.root_state rfl rfl (by decide) (by decide) m (by change 8 ≤ 2 * m; omega)

/-- All side replies `w < 3` at `towerPos 1` are forced Black wins for all even `H = 2 * m ≥ 8`. -/
theorem open_univ08_tower1 (m : Nat) (hm : 4 ≤ m) (w : Fin 7) (hw : w.val < 3) :
    Won (2 * m) (play (towerPos 1) w .white) := by
  revert hw
  refine fin7_cases (P := fun w => w.val < 3 → Won (2 * m) (play (towerPos 1) w .white))
    (fun _ => won_open_univ08_30 m hm)
    (fun _ => won_open_univ08_31 m hm)
    (fun _ => won_open_univ08_32 m hm)
    (fun h => by exfalso; exact absurd h (by decide))
    (fun h => by exfalso; exact absurd h (by decide))
    (fun h => by exfalso; exact absurd h (by decide))
    (fun h => by exfalso; exact absurd h (by decide)) w

/-- All side replies `w < 3` at `towerPos 3` are forced Black wins for all even `H = 2 * m ≥ 8`. -/
theorem open_univ08_tower3 (m : Nat) (hm : 4 ≤ m) (w : Fin 7) (hw : w.val < 3) :
    Won (2 * m) (play (towerPos 3) w .white) := by
  revert hw
  refine fin7_cases (P := fun w => w.val < 3 → Won (2 * m) (play (towerPos 3) w .white))
    (fun _ => won_open_univ08_3330 m hm)
    (fun _ => won_open_univ08_3331 m hm)
    (fun _ => won_open_univ08_3332 m hm)
    (fun h => by exfalso; exact absurd h (by decide))
    (fun h => by exfalso; exact absurd h (by decide))
    (fun h => by exfalso; exact absurd h (by decide))
    (fun h => by exfalso; exact absurd h (by decide)) w

/-! ## Section 2: Unconditional Forced Black Win on Standard 7×6 Connect Four -/

private theorem won_H06_30 : Won 6 (play (towerPos 1) 0 .white) :=
  won_oddTower_reply_of_cert 2
    Certs.Open_H06_30.cert_ok Certs.Open_H06_30.root_state ⟨rfl, rfl⟩ rfl (by decide) (by decide)

private theorem won_H06_31 : Won 6 (play (towerPos 1) 1 .white) :=
  won_oddTower_reply_of_cert 5
    Certs.Open_H06_31.cert_ok Certs.Open_H06_31.root_state ⟨rfl, rfl⟩ rfl (by decide) (by decide)

private theorem won_H06_32 : Won 6 (play (towerPos 1) 2 .white) :=
  won_oddTower_reply_of_cert 5
    Certs.Open_H06_32.cert_ok Certs.Open_H06_32.root_state ⟨rfl, rfl⟩ rfl (by decide) (by decide)

private theorem won_H06_3330 : Won 6 (play (towerPos 3) 0 .white) :=
  won_oddTower_reply_of_cert 3
    Certs.Open_H06_3330.cert_ok Certs.Open_H06_3330.root_state ⟨rfl, rfl⟩ rfl (by decide) (by decide)

private theorem won_H06_3331 : Won 6 (play (towerPos 3) 1 .white) :=
  won_oddTower_reply_of_cert 3
    Certs.Open_H06_3331.cert_ok Certs.Open_H06_3331.root_state ⟨rfl, rfl⟩ rfl (by decide) (by decide)

private theorem won_H06_3332 : Won 6 (play (towerPos 3) 2 .white) :=
  won_oddTower_reply_of_cert 3
    Certs.Open_H06_3332.cert_ok Certs.Open_H06_3332.root_state ⟨rfl, rfl⟩ rfl (by decide) (by decide)

private theorem won_H06_C5_W0 : Won 6 (play (towerPos 5) 0 .white) :=
  won_oddTower_reply_of_cert 4
    Certs.H06_C5_W0.cert_ok Certs.H06_C5_W0.root_state ⟨rfl, rfl⟩ rfl (by decide) (by decide)

private theorem won_H06_C5_W1 : Won 6 (play (towerPos 5) 1 .white) :=
  won_oddTower_reply_of_cert 1
    Certs.H06_C5_W1.cert_ok Certs.H06_C5_W1.root_state ⟨rfl, rfl⟩ rfl (by decide) (by decide)

private theorem won_H06_C5_W2 : Won 6 (play (towerPos 5) 2 .white) :=
  won_oddTower_reply_of_cert 5
    Certs.H06_C5_W2.cert_ok Certs.H06_C5_W2.root_state ⟨rfl, rfl⟩ rfl (by decide) (by decide)

private theorem won_H06_Full : Won 6 (towerPos 6) :=
  won_fullTower_of_cert 4
    Certs.H06_Full.cert_ok Certs.H06_Full.root_state ⟨rfl, rfl⟩ (by decide)

/-- **Standard 7×6 Connect Four**: Black (first player) has a forced win from the empty board. -/
theorem connect4_7x6_black_win : WinFor 6 .black (7 * 6) emptyBoard := by
  refine seven_even_win_of_all_odd_towers 3 (by decide) ?_ won_H06_Full
  intro n h1 hlt hodd w hw
  have hn_cases : n = 1 ∨ n = 3 ∨ n = 5 := by omega
  rcases hn_cases with rfl | rfl | rfl
  · revert hw
    refine fin7_cases (P := fun w => w.val ≤ 2 → Won 6 (play (towerPos 1) w .white))
      (fun _ => won_H06_30) (fun _ => won_H06_31) (fun _ => won_H06_32)
      (fun h => by exfalso; exact absurd h (by decide))
      (fun h => by exfalso; exact absurd h (by decide))
      (fun h => by exfalso; exact absurd h (by decide))
      (fun h => by exfalso; exact absurd h (by decide)) w
  · revert hw
    refine fin7_cases (P := fun w => w.val ≤ 2 → Won 6 (play (towerPos 3) w .white))
      (fun _ => won_H06_3330) (fun _ => won_H06_3331) (fun _ => won_H06_3332)
      (fun h => by exfalso; exact absurd h (by decide))
      (fun h => by exfalso; exact absurd h (by decide))
      (fun h => by exfalso; exact absurd h (by decide))
      (fun h => by exfalso; exact absurd h (by decide)) w
  · revert hw
    refine fin7_cases (P := fun w => w.val ≤ 2 → Won 6 (play (towerPos 5) w .white))
      (fun _ => won_H06_C5_W0) (fun _ => won_H06_C5_W1) (fun _ => won_H06_C5_W2)
      (fun h => by exfalso; exact absurd h (by decide))
      (fun h => by exfalso; exact absurd h (by decide))
      (fun h => by exfalso; exact absurd h (by decide))
      (fun h => by exfalso; exact absurd h (by decide)) w

/-! ## Section 3: Unconditional Forced Black Win on 7×8 Connect Four -/

private theorem won_H08_C5_W0 : Won 8 (play (towerPos 5) 0 .white) :=
  won_oddTower_reply_of_cert 3
    Certs.H08_C5_W0.cert_ok Certs.H08_C5_W0.root_state ⟨rfl, rfl⟩ rfl (by decide) (by decide)

private theorem won_H08_C5_W1 : Won 8 (play (towerPos 5) 1 .white) :=
  won_oddTower_reply_of_cert 1
    Certs.H08_C5_W1.cert_ok Certs.H08_C5_W1.root_state ⟨rfl, rfl⟩ rfl (by decide) (by decide)

private theorem won_H08_C5_W2 : Won 8 (play (towerPos 5) 2 .white) :=
  won_oddTower_reply_of_cert 3
    Certs.H08_C5_W2.cert_ok Certs.H08_C5_W2.root_state ⟨rfl, rfl⟩ rfl (by decide) (by decide)

private theorem won_H08_C7_W0 : Won 8 (play (towerPos 7) 0 .white) :=
  won_oddTower_reply_of_cert 4
    Certs.H08_C7_W0.cert_ok Certs.H08_C7_W0.root_state ⟨rfl, rfl⟩ rfl (by decide) (by decide)

private theorem won_H08_C7_W1 : Won 8 (play (towerPos 7) 1 .white) :=
  won_oddTower_reply_of_cert 1
    Certs.H08_C7_W1.cert_ok Certs.H08_C7_W1.root_state ⟨rfl, rfl⟩ rfl (by decide) (by decide)

private theorem won_H08_C7_W2 : Won 8 (play (towerPos 7) 2 .white) :=
  won_oddTower_reply_of_cert 5
    Certs.H08_C7_W2.cert_ok Certs.H08_C7_W2.root_state ⟨rfl, rfl⟩ rfl (by decide) (by decide)

private theorem won_H08_Full : Won 8 (towerPos 8) :=
  won_fullTower_of_cert 4
    Certs.H08_Full.cert_ok Certs.H08_Full.root_state ⟨rfl, rfl⟩ (by decide)

/-- **7×8 Connect Four**: Black (first player) has a forced win from the empty board. -/
theorem connect4_7x8_black_win : WinFor 8 .black (7 * 8) emptyBoard := by
  refine seven_even_win_of_all_odd_towers 4 (by decide) ?_ won_H08_Full
  intro n h1 hlt hodd w hw
  have hn_cases : n = 1 ∨ n = 3 ∨ n = 5 ∨ n = 7 := by omega
  rcases hn_cases with rfl | rfl | rfl | rfl
  · exact open_univ08_tower1 4 (by decide) w (by omega)
  · exact open_univ08_tower3 4 (by decide) w (by omega)
  · revert hw
    refine fin7_cases (P := fun w => w.val ≤ 2 → Won 8 (play (towerPos 5) w .white))
      (fun _ => won_H08_C5_W0) (fun _ => won_H08_C5_W1) (fun _ => won_H08_C5_W2)
      (fun h => by exfalso; exact absurd h (by decide))
      (fun h => by exfalso; exact absurd h (by decide))
      (fun h => by exfalso; exact absurd h (by decide))
      (fun h => by exfalso; exact absurd h (by decide)) w
  · revert hw
    refine fin7_cases (P := fun w => w.val ≤ 2 → Won 8 (play (towerPos 7) w .white))
      (fun _ => won_H08_C7_W0) (fun _ => won_H08_C7_W1) (fun _ => won_H08_C7_W2)
      (fun h => by exfalso; exact absurd h (by decide))
      (fun h => by exfalso; exact absurd h (by decide))
      (fun h => by exfalso; exact absurd h (by decide))
      (fun h => by exfalso; exact absurd h (by decide)) w

end C4W7.BaseHeights
