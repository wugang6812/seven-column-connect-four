import C4W7.BaseHeights
import C4W7.Stage123Certs
import C4W7.Certs.Univ10_C5_W0.Cert
import C4W7.Certs.Univ10_C5_W1.Cert
import C4W7.Certs.Univ10_C5_W2.Cert
import C4W7.Certs.H10_C7_W0.Cert
import C4W7.Certs.H10_C7_W1.Cert
import C4W7.Certs.H10_C7_W2.Cert
import C4W7.Certs.H10_C9_W0.Cert
import C4W7.Certs.H10_C9_W1.Cert
import C4W7.Certs.H10_C9_W2.Cert
import C4W7.Certs.H10_Full.Cert
import C4W7.Certs.Univ12_C7_W0.Cert
import C4W7.Certs.Univ12_C7_W1.Cert
import C4W7.Certs.Univ12_C7_W2.Cert
import C4W7.Certs.Univ12_C9_W0.Cert
import C4W7.Certs.Univ12_C9_W1.Cert
import C4W7.Certs.Univ12_C9_W2.Cert
import C4W7.Certs.H12_C11_W0.Cert
import C4W7.Certs.H12_C11_W1.Cert
import C4W7.Certs.H12_C11_W2.Cert
import C4W7.Certs.H12_Full.Cert

/-!
# C4W7.Main：七列、所有偶数高度 `H = 2 * m ≥ 6`，先手（黑）必胜

按中柱已有的颗数 `n`（奇数）拼：

| 高度 | n = 1, 3 | 5 | 7 | 9 | 11 | n ≥ 11 | 满中柱 |
|---|---|---|---|---|---|---|---|
| 6, 8 | `BaseHeights` | | | | | | |
| 10 | `open_univ08_*` | Univ10 | H10 | H10 | | | H10 |
| 12 | `open_univ08_*` | Univ10 | Univ12 | Univ12 | H12 | | H12 |
| ≥ 14 | `open_univ08_*` | Univ10 | Univ12 | Univ12 | | `won_side_ge11` | `won_full_ge14` |
-/

namespace C4W7.Main

open C4W7 C4W7.Check5Core C4W7.Check5Sound C4W7.Check5Bridge C4W7.Certs

/-- 三列各自成立，就对 `w ≤ 2` 都成立。 -/
theorem side3 {P : Fin 7 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ w : Fin 7, w.val ≤ 2 → P w := by
  intro w hw
  rcases w with ⟨v, hv⟩
  have hw : v ≤ 2 := hw
  have h : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases h with rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2

/-! ## 中柱 5 颗，`H ≥ 10` -/

theorem univ10_c5 (m : Nat) (hm : 5 ≤ m) : ∀ w : Fin 7, w.val ≤ 2 → Won (2 * m) (play (towerPos 5) w .white) :=
  have h : 8 + 2 ≤ 2 * m := by omega
  side3
    (won_oddTower_reply_univ_of_cert 6 Univ10_C5_W0.cert_ok Univ10_C5_W0.root_state rfl rfl (by decide) (by decide) m h)
    (won_oddTower_reply_univ_of_cert 1 Univ10_C5_W1.cert_ok Univ10_C5_W1.root_state rfl rfl (by decide) (by decide) m h)
    (won_oddTower_reply_univ_of_cert 5 Univ10_C5_W2.cert_ok Univ10_C5_W2.root_state rfl rfl (by decide) (by decide) m h)

/-! ## 中柱 7、9 颗，`H ≥ 12` -/

theorem univ12_c7 (m : Nat) (hm : 6 ≤ m) : ∀ w : Fin 7, w.val ≤ 2 → Won (2 * m) (play (towerPos 7) w .white) :=
  have h : 10 + 2 ≤ 2 * m := by omega
  side3
    (won_oddTower_reply_univ_of_cert 4 Univ12_C7_W0.cert_ok Univ12_C7_W0.root_state rfl rfl (by decide) (by decide) m h)
    (won_oddTower_reply_univ_of_cert 1 Univ12_C7_W1.cert_ok Univ12_C7_W1.root_state rfl rfl (by decide) (by decide) m h)
    (won_oddTower_reply_univ_of_cert 2 Univ12_C7_W2.cert_ok Univ12_C7_W2.root_state rfl rfl (by decide) (by decide) m h)

theorem univ12_c9 (m : Nat) (hm : 6 ≤ m) : ∀ w : Fin 7, w.val ≤ 2 → Won (2 * m) (play (towerPos 9) w .white) :=
  have h : 10 + 2 ≤ 2 * m := by omega
  side3
    (won_oddTower_reply_univ_of_cert 4 Univ12_C9_W0.cert_ok Univ12_C9_W0.root_state rfl rfl (by decide) (by decide) m h)
    (won_oddTower_reply_univ_of_cert 1 Univ12_C9_W1.cert_ok Univ12_C9_W1.root_state rfl rfl (by decide) (by decide) m h)
    (won_oddTower_reply_univ_of_cert 2 Univ12_C9_W2.cert_ok Univ12_C9_W2.root_state rfl rfl (by decide) (by decide) m h)

/-! ## `H = 10` 和 `H = 12` 各自的几份 -/

theorem h10_c7 : ∀ w : Fin 7, w.val ≤ 2 → Won 10 (play (towerPos 7) w .white) :=
  side3
    (won_oddTower_reply_of_cert 3 H10_C7_W0.cert_ok H10_C7_W0.root_state ⟨rfl, rfl⟩ rfl (by decide) (by decide))
    (won_oddTower_reply_of_cert 1 H10_C7_W1.cert_ok H10_C7_W1.root_state ⟨rfl, rfl⟩ rfl (by decide) (by decide))
    (won_oddTower_reply_of_cert 2 H10_C7_W2.cert_ok H10_C7_W2.root_state ⟨rfl, rfl⟩ rfl (by decide) (by decide))

theorem h10_c9 : ∀ w : Fin 7, w.val ≤ 2 → Won 10 (play (towerPos 9) w .white) :=
  side3
    (won_oddTower_reply_of_cert 4 H10_C9_W0.cert_ok H10_C9_W0.root_state ⟨rfl, rfl⟩ rfl (by decide) (by decide))
    (won_oddTower_reply_of_cert 1 H10_C9_W1.cert_ok H10_C9_W1.root_state ⟨rfl, rfl⟩ rfl (by decide) (by decide))
    (won_oddTower_reply_of_cert 5 H10_C9_W2.cert_ok H10_C9_W2.root_state ⟨rfl, rfl⟩ rfl (by decide) (by decide))

theorem h12_c11 : ∀ w : Fin 7, w.val ≤ 2 → Won 12 (play (towerPos 11) w .white) :=
  side3
    (won_oddTower_reply_of_cert 4 H12_C11_W0.cert_ok H12_C11_W0.root_state ⟨rfl, rfl⟩ rfl (by decide) (by decide))
    (won_oddTower_reply_of_cert 1 H12_C11_W1.cert_ok H12_C11_W1.root_state ⟨rfl, rfl⟩ rfl (by decide) (by decide))
    (won_oddTower_reply_of_cert 5 H12_C11_W2.cert_ok H12_C11_W2.root_state ⟨rfl, rfl⟩ rfl (by decide) (by decide))

theorem h10_full : Won 10 (towerPos 10) := won_fullTower_of_cert 2 H10_Full.cert_ok H10_Full.root_state ⟨rfl, rfl⟩ (by decide)
theorem h12_full : Won 12 (towerPos 12) := won_fullTower_of_cert 2 H12_Full.cert_ok H12_Full.root_state ⟨rfl, rfl⟩ (by decide)

/-! ## 总定理 -/

/-- `H ≥ 10` 的偶数高度。 -/
theorem even_ge10 (m : Nat) (hm : 5 ≤ m) : WinFor (2 * m) .black (7 * (2 * m)) emptyBoard := by
  refine seven_even_win_of_all_odd_towers m (by omega) ?_ ?_
  · intro n h1 hlt hodd w hw
    by_cases a1 : n = 1
    · subst a1; exact BaseHeights.open_univ08_tower1 m (by omega) w (by omega)
    by_cases a3 : n = 3
    · subst a3; exact BaseHeights.open_univ08_tower3 m (by omega) w (by omega)
    by_cases a5 : n = 5
    · subst a5; exact univ10_c5 m hm w hw
    by_cases e10 : m = 5
    · subst e10
      have h : n = 7 ∨ n = 9 := by omega
      rcases h with rfl | rfl
      · exact h10_c7 w hw
      · exact h10_c9 w hw
    by_cases a7 : n = 7
    · subst a7; exact univ12_c7 m (by omega) w hw
    by_cases a9 : n = 9
    · subst a9; exact univ12_c9 m (by omega) w hw
    by_cases e12 : m = 6
    · subst e12
      have h : n = 11 := by omega
      subst h; exact h12_c11 w hw
    exact Stage123Certs.won_side_ge11 (by omega) (by omega) hodd (by omega) hlt w hw
  · by_cases e10 : m = 5
    · subst e10; exact h10_full
    by_cases e12 : m = 6
    · subst e12; exact h12_full
    exact Stage123Certs.won_full_ge14 (by omega) (by omega)

/-- **七列四子棋，所有偶数高度 `H = 2 * m ≥ 6`：黑（先手）从空棋盘起必胜。** -/
theorem connect4_seven_even_win (m : Nat) (hm : 3 ≤ m) : WinFor (2 * m) .black (7 * (2 * m)) emptyBoard := by
  by_cases e3 : m = 3
  · subst e3; exact BaseHeights.connect4_7x6_black_win
  by_cases e4 : m = 4
  · subst e4; exact BaseHeights.connect4_7x8_black_win
  exact even_ge10 m (by omega)

end C4W7.Main

#print axioms C4W7.Main.connect4_seven_even_win
