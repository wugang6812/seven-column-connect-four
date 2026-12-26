# Seven-Column Connect Four: a First-Player Win at Every Even Height

On a gravity Connect Four board with **seven columns and any even height $H = 2m \ge 6$**, the first player (Black) has a forced win from the empty board. The result is one Lean 4 theorem, checked by the kernel, with no external packages, no Mathlib, and only the three standard axioms `[propext, Classical.choice, Quot.sound]`:

```lean
theorem C4W7.Main.connect4_seven_even_win (m : Nat) (hm : 3 ≤ m) :
    WinFor (2 * m) .black (7 * (2 * m)) emptyBoard
```

`WinFor H p k b` says that player `p` can force four in a row from board `b` within `k` further stones on a board of height `H`. Boards, gravity, alternation, and the four-in-a-row test are defined from scratch in [`lean/C4W7/Game.lean`](lean/C4W7/Game.lean).

| Board | Outcome | Lean theorem |
| --- | --- | --- |
| $7 \times 6$ (standard board) | First player wins | `C4W7.BaseHeights.connect4_7x6_black_win` |
| $7 \times 8$ | First player wins | `C4W7.BaseHeights.connect4_7x8_black_win` |
| $7 \times 2m$, all $m \ge 3$ | First player wins | `C4W7.Main.connect4_seven_even_win` |

The $7 \times 6$ value goes back to James D. Allen and Victor Allis (1988). This repository proves it again and extends it to all even heights at once. Odd heights are a separate question and are not covered here.

**[Seven-Column Connect Four: the First Player Wins at Every Even Height (English PDF)](paper/en/seven_columns_even_en.pdf)** · 42 pages ([LaTeX source](paper/en/seven_columns_even_en.tex)) · **[中文版 PDF](paper/zh/seven_columns_even_zh.pdf)** · 36 pages ([LaTeX source](paper/zh/seven_columns_even_zh.tex)), December 2026

*Shift-Down, Repeatable Blocks and Centre Pairs: a Lean 4 Proof.* Single-file LaTeX sources (`pdflatex` three times for English; `xelatex` three times for Chinese).

[中文说明](README.zh-CN.md) · [Proof architecture](docs/PROOF_ARCHITECTURE.md) · [Certificate list with digests](scripts/certs.tsv)

## The proof in outline

**1. Stay in the centre.** Black opens in the centre column and keeps playing there as long as White does. White therefore leaves the centre at some moment when the centre column holds an odd number $n$ of stones, or the column fills up. By left-right symmetry White leaves it for column 0, 1, or 2. `seven_even_win_of_all_odd_towers` reduces the empty board to exactly these positions: every odd $n < H$ with $w \in \{0, 1, 2\}$, and the full centre column.

**2. A finite strategy for infinitely many heights.** Each of these positions is won by an explicit strategy, stored as a finite graph of positions (a *certificate*). Four ideas make one finite graph work for all even heights:

- *Answer above.* In a column that Black has closed off, Black replies directly on top of every White stone, so White can only ever own every other cell there.
- *Shift Rule.* If all four cells of a slanted or horizontal White line lie on Black stones, the four cells below form a Black line that was completed earlier. Such a White line can never be completed, however tall the board is.
- *Repeatable block.* Four rows of the model stand for $4, 6, 8, \dots$ rows of the real board. Inside them Black only answers above.
- *Centre pair.* When White returns to the centre and Black answers there, the position with two more centre stones is already in the certificate or in one that was proved before. This is an induction on the free cells of the centre column.

**3. The kernel checks the graphs.** The certificate checkers are ordinary Lean functions. For each of them a soundness theorem says that a certificate it accepts gives a forced win on the real board, at every height the certificate claims. The kernel then evaluates the checkers on the 61 certificates (`decide +kernel`, no `native_decide`).

| Centre stones $n$ | Heights | Certificates | Positions stored | Soundness |
| --- | --- | ---: | ---: | --- |
| 1, 3 | $H = 6$ and all even $H \ge 8$ | 12 | 217,735 | `Check5Sound` |
| 5, 7, 9, 11 and full column, low boards | $H = 6, 8, 10, 12$ | 22 | 6,660,517 | `Check5Sound` |
| 5, 7, 9 | all even $H \ge 10$ or $H \ge 12$ | 9 | 5,796,740 | `Check5Sound` |
| $H - 1$ and full column | all even $H \ge 14$ | 9 | 270,853 | `Check78Sound` |
| $13 \le n \le H - 3$ | all even $H \ge 16$ | 6 | 204,897 | `Check1213Sound` |
| 11 | all even $H \ge 14$ | 3 | 177,342 | `Check1213Sound` |
| **Total** | | **61** | **13,328,084** | |

## Verify

**The certificates, without Lean.** You need Python 3 and a C++20 compiler. This takes about a minute and checks all 61 certificates with C++ programs that share no code with the Lean part. It ends by matching every position needed for even heights 6 to 200 with a certificate.

```sh
python3 scripts/verify_certs.py
```

**The theorem, with the Lean kernel.** You also need Lean `leanprover/lean4:v4.34.0-rc2` on the `PATH`. The script compares the certificate digests, exports the certificates to Lean, compiles every module in dependency order, and prints the axioms of the theorem. An interrupted run can be started again and continues where it stopped.

```sh
python3 scripts/reproduce.py --target C4W7.BaseHeights      # the boards 7 x 6 and 7 x 8
python3 scripts/reproduce.py --target C4W7.Stage123Certs    # n >= 11 and the full column, all even H >= 14
python3 scripts/reproduce.py --jobs 8                       # everything: C4W7.Main
python3 scripts/reproduce.py --jobs 8 --replay              # the same, and replay each module with leanchecker
```

`checkers/ref13_c4e7.cpp` plays the strategies on real $7 \times H$ boards. For the certificates of $H \ge 14$, 240,000 games at heights from 14 to 30 against several styles of White play all ended in a Black win.

**Reference build.** Lean 4.34.0-rc2 on x86-64 Linux: 1,486 modules (61 written by hand, 1,425 generated from the certificates), 964 MB of `.olean` files (`332 MiB` compressed replay cache). `C4W7.Main` compiles in 55 seconds and replays with `leanchecker` in 30 seconds once its imports are built. The kernel dependency graph of the main theorem and its companions reaches 100,078 constants across 1,482 project modules (the 4 unreached modules belong to `Stage1_Aux11_W0`, an auxiliary Stage-1 table imported by `Stage123Certs` but no longer referenced after compression), none of them `unsafe` or `partial`, and rests on the three standard axioms `[propext, Classical.choice, Quot.sound]` only. Every single one of the 1,486 modules was replayed with `leanchecker -v` (43 minutes on 16 cores for all 18 Stage 1/2/3 certificates; ~6.5 hours total replay wall-clock across all 1,486 modules). The boards $7 \times 6$ and $7 \times 8$, all positions with $n \ge 11$ or a full centre column for even $H \ge 14$, and 49 of the 61 certificates in total were also compiled from scratch on a second machine.

## Layout

| Path | Content |
| --- | --- |
| `lean/C4W7/Game.lean`, `ShiftRule.lean`, `PackTree.lean` | Rules of the game, reduction to centre towers, Shift Rule, compact storage |
| `lean/C4W7/Check5Core.lean`, `Check78Core.lean`, `Check1213Core.lean` | The certificate checkers |
| `lean/C4W7/Check5Sound.lean`, `Check5Bridge.lean` | Soundness for certificates with exact columns |
| `lean/C4W7/Block/` (47 files), `Check78Sound.lean`, `Check1213Sound.lean` | Soundness for certificates with a repeatable block |
| `lean/C4W7/BaseHeights.lean`, `Stage123Top.lean`, `Stage123Certs.lean`, `Main.lean` | Assembly of the final theorem |
| `certs/`, `opening_certs/` | The 49 + 12 certificates (`.c4e`, 49 MB) |
| `checkers/` | Independent C++20 checkers and the player on real boards |
| `scripts/` | `verify_certs.py`, `reproduce.py`, and the certificate list `certs.tsv` |
| `tools/` | Exporters from certificates to Lean, opening solver |
| `docs/` | Proof architecture |
| `paper/` | English and Chinese manuscripts (PDF and single-file LaTeX sources; CC BY 4.0) |

The hand-written part is 59 Lean modules, about 26,900 lines, plus `Stage123Certs` and `Main`. It contains no `sorry`, no `admit`, no added axiom, no `native_decide`, and no raised heartbeat limit.

## License and attribution

Authored by **GPT, Claude, and Gemini**. All code, Lean proof sources, verifiers, and certificates are released under the [MIT License](LICENSE); the manuscripts and their LaTeX sources in `paper/` are licensed under [CC BY 4.0](paper/LICENSE.txt). [Citation](CITATION.cff) · [Code license](LICENSE) · [Manuscript license](paper/LICENSE.txt) · [Third-party notices](THIRD_PARTY.md)

## Related repositories

- [Six-Column Connect Four (every height)](https://github.com/wugang6812/six-column-connect-four)
- [Five-Column Connect Four (all finite heights draw)](https://github.com/wugang6812/five-column-connect-four)
- [Narrow Connect Four (widths 1 to 4)](https://github.com/wugang6812/narrow-connect-four)
