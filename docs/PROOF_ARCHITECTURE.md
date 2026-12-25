# Proof architecture

This document follows the proof of

$$\forall m \ge 3,\quad \mathrm{WinFor}\ (2m)\ \mathrm{black}\ (7 \cdot 2m)\ \mathrm{emptyBoard}$$

from the empty board down to the 61 certificates, and names the Lean theorem behind each step. Columns are numbered 0 to 6, column 3 is the centre. Rows are counted from 0 at the bottom. $H = 2m$ is the height of the board, Black moves first.

## 1. From the empty board to the centre column

`towerPos n` is the position in which only the centre column has been used and holds $n$ stones, Black and White in turn from the bottom.

`seven_even_win_of_all_odd_towers` (`Game.lean`) derives the main theorem from two families of statements:

1. `Won H (play (towerPos n) w .white)` for every odd $n$ with $1 \le n < H$ and $w \in \{0, 1, 2\}$: White has just left the centre for column $w$;
2. `Won H (towerPos H)`: the centre is full and Black is to move.

The proof is an induction downwards on the number of centre stones. When the centre holds an even number of stones Black plays there. White then either plays in the centre, which leads to the next even tower, or plays in a side column. Columns 4, 5, 6 are mirror images of 2, 1, 0.

## 2. Why a finite graph is enough for all heights

A certificate is a finite graph of positions with White to move. For each legal kind of White action it stores Black's reply. It ends in leaves that can be checked directly.

### 2.1 Columns

| State of a column | Meaning |
|---|---|
| open | known stone by stone, both players may play |
| sealed | from now on Black answers each White stone directly above it |
| closed | White has used up a sealed column with an odd number of free cells, and Black has a free move elsewhere |
| flipped | Black has spent a free move in such a column, so the number of free cells is even again |

In a sealed column White owns at most every other cell above the known part. A Black winning cell on the way stops White from climbing further.

### 2.2 Shift Rule (`ShiftRule.lean`)

A White cell is *covered* if the cell directly below it is Black's at the moment when White takes it. White can never complete a horizontal or slanted line of four covered cells: the four cells below them form a line of the same direction, they are all Black's, and they were filled earlier, so the game was already over. Only lines with at least one uncovered cell have to be excluded. All uncovered cells lie in the known part of the board, hence finitely many lines remain for every height at once.

### 2.3 Leaves

A leaf is one of two things:

- a *double threat*: White is to move, has no immediate win, and Black can complete four in two different columns;
- a *plan*: Black answers in the same column everywhere and waits. The checker verifies that White cannot complete a line, and that each time White uses up a column with an odd number of free cells Black still has a free move that gives nothing away.

### 2.4 Repeatable block (`checkers/check7.cpp`, `check8.cpp`, `check12.cpp`)

Rows $6$ to $9$ of the model stand for $4 + 2k$ rows of the real board, for every $k \ge 0$. Black only answers above inside the block, so the pattern of a column repeats every two rows and every slanted line that meets the block looks the same on every board. Three situations need their own treatment:

- *late entry*: Black puts a free move into a column that waits at the block. The proof covers the three cases first row, inside, and above the block;
- *free move inside the block* (`check8`, format `C4E7`): the same three cases for a free move on top of a Black stone;
- *a plan whose winning cell lies in the first row above the block*: White's last stone below it may stand on a White stone. Slanted lines that lie inside the block and end in that stone are examined separately. In a longer block the lowest cell of such a line belongs to a higher row than in the model, and in a flipped column White may own it. The checkers and the Lean definitions account for this cell (`UP`, `RowR`, `canUp`; in Lean `rowRAll78`, `rowRFlipped78`, `tempoE78`).

### 2.5 Centre pair (`checkers/check12.cpp`, `check13.cpp`)

If White plays in the centre and Black answers there, the centre has two more stones and nothing else has changed. `lowered` moves two rows from above the block into the block, which gives a position of the same model with $H - n$ smaller by 2. The certificate may use this answer if the new position is proved

- in a table for $n + 2 \le H - 3$: the same certificate in stage 2 (induction on the free cells), a stage 2 certificate in stage 3;
- in a stage 1 table for $n + 2 = H - 1$, where exactly one centre cell is free.

## 3. Coverage

| $H$ | $n = 1, 3$ | $n = 5$ | $n = 7$ | $n = 9$ | $n = 11$ | $13 \le n \le H-3$ | $n = H-1$ | full |
|---|---|---|---|---|---|---|---|---|
| 6 | `Open_H06` | `H06_C5` | | | | | (= 5) | `H06_Full` |
| 8 | `Open_Univ08` | `H08_C5` | `H08_C7` | | | | (= 7) | `H08_Full` |
| 10 | `Open_Univ08` | `Univ10_C5` | `H10_C7` | `H10_C9` | | | (= 9) | `H10_Full` |
| 12 | `Open_Univ08` | `Univ10_C5` | `Univ12_C7` | `Univ12_C9` | `H12_C11` | | (= 11) | `H12_Full` |
| 14 | `Open_Univ08` | `Univ10_C5` | `Univ12_C7` | `Univ12_C9` | `Stage3_Mid11` | none | `Stage1_OneLeft` | `Stage1_MidFull` |
| even $\ge 16$ | `Open_Univ08` | `Univ10_C5` | `Univ12_C7` | `Univ12_C9` | `Stage3_Mid11` | `Stage2_Mid13` | `Stage1_OneLeft` | `Stage1_MidFull` |

Every entry with $n < H$ consists of three certificates, one for each $w \in \{0, 1, 2\}$.

### 3.1 Certificates with exact columns: 43 files, 12,674,992 positions

Checker `check5`, formats `C4E2` (all even heights from a bound on) and `C4E3` (one height). Every column is known stone by stone up to a cap (6, 8, 10, or 12 rows).

**Opening, $n = 1, 3$ (12 files, 217,735 positions)**

| Module | File | Claim | Black replies | Positions |
|---|---|---|---:|---:|
| `Open_H06_30` | `H06_30.c4e` | $n=1$, $w=0$, $H=6$ | 2 | 9,978 |
| `Open_H06_31` | `H06_31.c4e` | $n=1$, $w=1$, $H=6$ | 5 | 13,037 |
| `Open_H06_32` | `H06_32.c4e` | $n=1$, $w=2$, $H=6$ | 5 | 49,092 |
| `Open_H06_3330` | `H06_3330.c4e` | $n=3$, $w=0$, $H=6$ | 3 | 1,227 |
| `Open_H06_3331` | `H06_3331.c4e` | $n=3$, $w=1$, $H=6$ | 3 | 853 |
| `Open_H06_3332` | `H06_3332.c4e` | $n=3$, $w=2$, $H=6$ | 3 | 1,196 |
| `Open_Univ08_30` | `Univ08_30.c4e` | $n=1$, $w=0$, even $H\ge 8$ | 5 | 13,135 |
| `Open_Univ08_31` | `Univ08_31.c4e` | $n=1$, $w=1$, even $H\ge 8$ | 1 | 74,430 |
| `Open_Univ08_32` | `Univ08_32.c4e` | $n=1$, $w=2$, even $H\ge 8$ | 5 | 46,018 |
| `Open_Univ08_3330` | `Univ08_3330.c4e` | $n=3$, $w=0$, even $H\ge 8$ | 3 | 3,156 |
| `Open_Univ08_3331` | `Univ08_3331.c4e` | $n=3$, $w=1$, even $H\ge 8$ | 3 | 3,312 |
| `Open_Univ08_3332` | `Univ08_3332.c4e` | $n=3$, $w=2$, even $H\ge 8$ | 3 | 2,301 |

**Boards of height 6, 8, 10, 12 (22 files, 6,660,517 positions)**

| Module | File | Claim | Black replies | Positions | Bytes |
|---|---|---|---:|---:|---:|
| `H06_C5_W0` | `H06_中柱5_白0.c4e` | $n=5$, $w=0$, $H=6$ | 4 | 11,077 | 37,702 |
| `H06_C5_W1` | `H06_中柱5_白1.c4e` | $n=5$, $w=1$, $H=6$ | 1 | 23,585 | 80,870 |
| `H06_C5_W2` | `H06_中柱5_白2.c4e` | $n=5$, $w=2$, $H=6$ | 5 | 8,639 | 30,124 |
| `H06_Full` | `H06_中柱满_轮到黑.c4e` | full centre, $H=6$ | 4 | 2,821 | 9,184 |
| `H08_C5_W0` | `H08_中柱5_白0.c4e` | $n=5$, $w=0$, $H=8$ | 3 | 11,310 | 39,993 |
| `H08_C5_W1` | `H08_中柱5_白1.c4e` | $n=5$, $w=1$, $H=8$ | 1 | 152,298 | 533,509 |
| `H08_C5_W2` | `H08_中柱5_白2.c4e` | $n=5$, $w=2$, $H=8$ | 3 | 28,334 | 100,135 |
| `H08_C7_W0` | `H08_中柱7_白0.c4e` | $n=7$, $w=0$, $H=8$ | 4 | 50,820 | 183,801 |
| `H08_C7_W1` | `H08_中柱7_白1.c4e` | $n=7$, $w=1$, $H=8$ | 1 | 68,608 | 245,931 |
| `H08_C7_W2` | `H08_中柱7_白2.c4e` | $n=7$, $w=2$, $H=8$ | 5 | 39,261 | 137,972 |
| `H08_Full` | `H08_中柱满_轮到黑.c4e` | full centre, $H=8$ | 4 | 7,879 | 26,444 |
| `H10_C7_W0` | `H10_中柱7_白0.c4e` | $n=7$, $w=0$, $H=10$ | 3 | 342,673 | 1,286,948 |
| `H10_C7_W1` | `H10_中柱7_白1.c4e` | $n=7$, $w=1$, $H=10$ | 1 | 1,523,565 | 5,662,292 |
| `H10_C7_W2` | `H10_中柱7_白2.c4e` | $n=7$, $w=2$, $H=10$ | 2 | 371,244 | 1,381,267 |
| `H10_C9_W0` | `H10_中柱9_白0.c4e` | $n=9$, $w=0$, $H=10$ | 4 | 252,186 | 936,287 |
| `H10_C9_W1` | `H10_中柱9_白1.c4e` | $n=9$, $w=1$, $H=10$ | 1 | 766,481 | 2,827,026 |
| `H10_C9_W2` | `H10_中柱9_白2.c4e` | $n=9$, $w=2$, $H=10$ | 5 | 161,368 | 574,497 |
| `H10_Full` | `H10_中柱满_轮到黑.c4e` | full centre, $H=10$ | 2 | 14,804 | 49,979 |
| `H12_C11_W0` | `H12_中柱11_白0.c4e` | $n=11$, $w=0$, $H=12$ | 4 | 359,136 | 1,322,699 |
| `H12_C11_W1` | `H12_中柱11_白1.c4e` | $n=11$, $w=1$, $H=12$ | 1 | 1,329,871 | 5,022,470 |
| `H12_C11_W2` | `H12_中柱11_白2.c4e` | $n=11$, $w=2$, $H=12$ | 5 | 1,103,097 | 3,798,160 |
| `H12_Full` | `H12_中柱满_轮到黑.c4e` | full centre, $H=12$ | 2 | 31,460 | 106,545 |

**Low towers on all taller boards (9 files, 5,796,740 positions)**

| Module | File | Claim | Black replies | Positions | Bytes |
|---|---|---|---:|---:|---:|
| `Univ10_C5_W0` | `偶高10起_中柱5_白0.c4e` | $n=5$, $w=0$, even $H\ge 10$ | 6 | 572,531 | 1,996,880 |
| `Univ10_C5_W1` | `偶高10起_中柱5_白1.c4e` | $n=5$, $w=1$, even $H\ge 10$ | 1 | 103,293 | 376,124 |
| `Univ10_C5_W2` | `偶高10起_中柱5_白2.c4e` | $n=5$, $w=2$, even $H\ge 10$ | 5 | 132,023 | 465,500 |
| `Univ12_C7_W0` | `偶高12起_中柱7_白0.c4e` | $n=7$, $w=0$, even $H\ge 12$ | 4 | 640,512 | 2,361,631 |
| `Univ12_C7_W1` | `偶高12起_中柱7_白1.c4e` | $n=7$, $w=1$, even $H\ge 12$ | 1 | 1,827,602 | 6,948,771 |
| `Univ12_C7_W2` | `偶高12起_中柱7_白2.c4e` | $n=7$, $w=2$, even $H\ge 12$ | 2 | 181,811 | 679,552 |
| `Univ12_C9_W0` | `偶高12起_中柱9_白0.c4e` | $n=9$, $w=0$, even $H\ge 12$ | 4 | 1,324,618 | 5,058,579 |
| `Univ12_C9_W1` | `偶高12起_中柱9_白1.c4e` | $n=9$, $w=1$, even $H\ge 12$ | 1 | 935,157 | 3,526,894 |
| `Univ12_C9_W2` | `偶高12起_中柱9_白2.c4e` | $n=9$, $w=2$, even $H\ge 12$ | 2 | 79,193 | 297,864 |

### 3.2 Stage 1, repeatable block: 9 files, 270,853 positions

Checkers `check7` (formats `C4E6`, `C4EC`) and `check8` (format `C4E7`, file `偶高14起_中柱剩一格_白0.c4e`). The model has 14 rows, rows 6 to 9 are the block. The `Aux` files are lists of further positions with one free centre cell that stages 2 and 3 refer to. Together the nine tables have 27,243 entries of this kind.

| Module | File | Claim | Positions | Entries with one free centre cell | Bytes |
|---|---|---|---:|---:|---:|
| `Stage1_OneLeft_W0` | `偶高14起_中柱剩一格_白0.c4e` | $n=H-1$, $w=0$, even $H\ge 14$ | 73,079 | 7,109 | 284,200 |
| `Stage1_OneLeft_W1` | `偶高14起_中柱剩一格_白1.c4e` | $n=H-1$, $w=1$, even $H\ge 14$ | 78,964 | 7,593 | 318,283 |
| `Stage1_OneLeft_W2` | `偶高14起_中柱剩一格_白2.c4e` | $n=H-1$, $w=2$, even $H\ge 14$ | 33,794 | 4,528 | 125,423 |
| `Stage1_MidFull` | `偶高14起_中柱满_轮到黑.c4e` | full centre, even $H\ge 14$ | 24,854 | 0 | 83,502 |
| `Stage1_Aux11_W0` | `偶高14起_中柱11_白0_附表剩一格.c4e` | list of 4 positions | 175 | 31 | 737 |
| `Stage1_Aux11_W1` | `偶高14起_中柱11_白1_附表剩一格.c4e` | list of 151 positions | 13,101 | 1,222 | 55,187 |
| `Stage1_Aux13_W0` | `偶高16起_中柱13以上_白0_附表剩一格.c4e` | list of 172 positions | 20,676 | 2,832 | 85,528 |
| `Stage1_Aux13_W1` | `偶高16起_中柱13以上_白1_附表剩一格.c4e` | list of 70 positions | 5,786 | 1,055 | 23,982 |
| `Stage1_Aux13_W2` | `偶高16起_中柱13以上_白2_附表剩一格.c4e` | list of 217 positions | 20,424 | 2,873 | 87,560 |

### 3.3 Stage 2, high towers: 6 files, 204,897 positions

Checker `check12`, formats `C4EB` and `C4ED`. Below 14 rows everything is known, with rows 6 to 9 as the block; above that Black only answers. The `Aux` files list positions with 13 centre stones that stage 3 refers to. Together the six tables have 14,040 entries with 13 centre stones.

| Module | File | Claim | Positions | Entries with centre at 13 | Bytes |
|---|---|---|---:|---:|---:|
| `Stage2_Mid13_W0` | `偶高16起_中柱13以上_白0.c4e` | odd $13\le n\le H-3$, $w=0$, even $H\ge 16$ | 55,292 | 3,852 | 227,916 |
| `Stage2_Mid13_W1` | `偶高16起_中柱13以上_白1.c4e` | odd $13\le n\le H-3$, $w=1$, even $H\ge 16$ | 94,108 | 5,404 | 392,802 |
| `Stage2_Mid13_W2` | `偶高16起_中柱13以上_白2.c4e` | odd $13\le n\le H-3$, $w=2$, even $H\ge 16$ | 30,997 | 2,881 | 121,611 |
| `Stage2_Aux13_W0` | `偶高14起_中柱11_白0_附表中柱13.c4e` | list of 40 positions | 3,740 | 323 | 15,896 |
| `Stage2_Aux13_W1` | `偶高14起_中柱11_白1_附表中柱13.c4e` | list of 97 positions | 17,561 | 1,079 | 70,419 |
| `Stage2_Aux13_W2` | `偶高14起_中柱11_白2_附表中柱13.c4e` | list of 56 positions | 3,199 | 501 | 14,233 |

### 3.4 Stage 3, eleven centre stones: 3 files, 177,342 positions

Checker `check13`, format `C4EF`. The rules are those of `check5` with a cap of 12 rows, plus the centre pair. The position after the pair is translated into the block notation and must stand both in a stage 2 table (used for $H \ge 16$) and in a stage 1 table (used for $H = 14$).

| Module | File | Claim | Positions | Bytes |
|---|---|---|---:|---:|
| `Stage3_Mid11_W0` | `偶高14起_中柱11_白0.c4e` | $n=11$, $w=0$, even $H\ge 14$ | 53,734 | 215,130 |
| `Stage3_Mid11_W1` | `偶高14起_中柱11_白1.c4e` | $n=11$, $w=1$, even $H\ge 14$ | 91,933 | 380,787 |
| `Stage3_Mid11_W2` | `偶高14起_中柱11_白2.c4e` | $n=11$, $w=2$, even $H\ge 14$ | 31,675 | 124,361 |

Total: 61 files, 13,328,084 positions. The list with SHA-256 digests is [`scripts/certs.tsv`](../scripts/certs.tsv).

The dependency order is stage 1, then stage 2, then stage 3. A Lean module of stage 2 or 3 refers to entries of earlier tables by index, so after a change in one table all modules that use it have to be exported and compiled again.

## 4. The Lean side

| Layer | Modules | Main statements |
|---|---|---|
| Game | `Game` | `WinFor`, `Won`, `seven_even_win_of_all_odd_towers` |
| Shift Rule | `ShiftRule` | `shiftRule_dir`, `shiftRule_flat`, `shiftRule_of_coverInv` |
| Storage | `PackTree` | binary trees whose leaves are single `Nat` literals that pack 16 records |
| Checkers | `Check5Core`, `Check78Core`, `Check1213Core` | `check5All`, `check78All`, `check12All`, `check13All` |
| Soundness, exact columns | `Check5Sound`, `Check5Bridge` | `check5All_root_sound`, `won_oddTower_reply_univ_of_cert`, `won_fullTower_of_cert` |
| Soundness, block | `Block/*` (47 modules), `Check78Sound`, `Check1213Sound` | `check78All_sound`, `check12All_sound`, `check13All_sound`, `tower_side_of_onlyRoot78`, `tower_side_of_onlyRoot12`, `tower_side_of_onlyRoot13`, `tower_full_of_root78` |
| Assembly | `BaseHeights`, `Stage123Top`, `Stage123Certs`, `Main` | `connect4_7x6_black_win`, `connect4_7x8_black_win`, `won_side_ge11`, `won_full_ge14`, `connect4_seven_even_win` |

**Certificate modules.** The exporters in `tools/` turn each `.c4e` file into a Lean module `C4W7.Certs.<Module>`. `Data.lean` holds the graph as packed number literals. The graph is split into subtrees; each file `W*.lean` proves by `decide +kernel` that the checker accepts some of them, so the work runs in parallel. `Cert.lean` joins the parts into `cert_ok`. The exporters are not trusted: whatever they write, the kernel accepts `cert_ok` only if the checker evaluates to `true` on the stored data, and the root is compared with the position that the theorem needs.

**Induction.** The soundness proofs of the block certificates use a single measure, the number of free cells on the real board. Stages 2 and 3 take the earlier tables as hypotheses (`Stage1Tables`, `Stage2Tables`), and `Stage123Certs` supplies them.

**Assembly.** `Stage123Certs` proves for even $H \ge 14$

- `won_side_ge11`: `Won H (play (towerPos n) w .white)` for all odd $11 \le n < H$ and $w \le 2$;
- `won_full_ge14`: `Won H (towerPos H)`.

`BaseHeights` covers $H = 6, 8$ and the opening towers. `Main` joins these with the certificates for $n = 5, 7, 9$, for $H = 10, 12$, and applies `seven_even_win_of_all_odd_towers`.

## 5. Checks outside Lean

- `checkers/check5.cpp`, `check7.cpp`, `check8.cpp`, `check12.cpp`, `check13.cpp` decide everything from an explicit list of lines of four and share no code with the programs that produced the certificates. `scripts/verify_certs.py` runs them in dependency order and then checks that every position needed for even $H$ from 6 to 200 is covered.
- `checkers/ref13_c4e7.cpp` plays the strategies on real boards, including the hand-over between the stages. For the certificates of $H \ge 14$: 240,000 games, heights 14 to 30, centre towers of 11 up to $H-1$ stones and the full column, no failure.

## 6. Reference build

| Part | Modules | `.olean` bytes |
|---|---:|---:|
| Hand-written modules and assembly | 61 | 176,487,744 |
| Opening certificates (12) | 131 | 15,305,624 |
| Certificates with exact columns (31) | 598 | 723,080,904 |
| Stage 1 (9) | 298 | 22,333,496 |
| Stage 2 (6) | 232 | 15,433,200 |
| Stage 3 (3) | 166 | 11,559,368 |
| All certificate modules | 1,425 | 787,712,592 |
| **Total** | **1,486** | **964,200,336** |

From `connect4_seven_even_win`, `connect4_7x6_black_win`, `connect4_7x8_black_win`, `won_side_ge11`, and `won_full_ge14` the kernel reaches 100,078 constants across 1,482 project modules (the 4 unreached modules are `Stage1_Aux11_W0.{Data, W00, W01, Cert}`, an auxiliary Stage-1 table imported by `Stage123Certs` but no longer referenced by the compressed Stage-2/3 certificates). None is `unsafe` or `partial`. The axioms are `propext`, `Classical.choice`, and `Quot.sound`. All 1,486 modules passed `leanchecker -v` replay.
