# 七列四子棋：所有偶数高度先手必胜

在 **7 列、任意偶数高度 $H = 2m \ge 6$** 的重力四子棋棋盘上，先手（黑）从空棋盘起必胜。这个结论是一条 Lean 4 定理，由内核检查，不用任何外部包，不用 Mathlib，公理只有标准三条 `[propext, Classical.choice, Quot.sound]`：

```lean
theorem C4W7.Main.connect4_seven_even_win (m : Nat) (hm : 3 ≤ m) :
    WinFor (2 * m) .black (7 * (2 * m)) emptyBoard
```

`WinFor H p k b` 的意思是：高 `H` 的棋盘上，从局面 `b` 起，`p` 总能在再下 `k` 颗棋子之内连成四个。棋盘、重力、轮流落子、四连的判定都在 [`lean/C4W7/Game.lean`](lean/C4W7/Game.lean) 里从头定义。

| 棋盘 | 结果 | Lean 定理 |
| --- | --- | --- |
| $7 \times 6$（标准棋盘） | 先手必胜 | `C4W7.BaseHeights.connect4_7x6_black_win` |
| $7 \times 8$ | 先手必胜 | `C4W7.BaseHeights.connect4_7x8_black_win` |
| $7 \times 2m$，所有 $m \ge 3$ | 先手必胜 | `C4W7.Main.connect4_seven_even_win` |

$7 \times 6$ 的结果由 James D. Allen 和 Victor Allis 在 1988 年得到。这里重新证明它，并一次推广到所有偶数高度。奇数高度是另一个问题，不在本仓库里。

**[七列四子棋：所有偶数高度先手必胜（中文版 PDF）](paper/zh/seven_columns_even_zh.pdf)** · 36 页（[LaTeX 源码](paper/zh/seven_columns_even_zh.tex)） · **[English PDF](paper/en/seven_columns_even_en.pdf)** · 42 页（[LaTeX 源码](paper/en/seven_columns_even_en.tex)），2026 年 12 月

*支撑下移、可重复的块与中柱成对的 Lean 4 证明。*中英文均为单文件 LaTeX 源码（中文 `xelatex` 三遍，英文 `pdflatex` 三遍）。

[English](README.md) · [证明结构](docs/PROOF_ARCHITECTURE.md) · [证书清单和指纹](scripts/certs.tsv)

## 证明思路

**第一步：守住中柱。** 黑第一手下中柱，白跟着下中柱，黑就继续下中柱。于是只有两种情况：某个时刻中柱有奇数 $n$ 颗棋子，白离开中柱；或者中柱下满。左右对称，白离开时只需看第 0、1、2 列。定理 `seven_even_win_of_all_odd_towers` 把空棋盘归结成这些局面：每个奇数 $n < H$ 配上 $w \in \{0, 1, 2\}$，再加上中柱下满。

**第二步：有限的策略管住无穷多个高度。** 上面每个局面都有一份写明的必胜策略，存成一张有限的局面图，叫做证书。一张有限的图能管所有偶数高度，靠四件事：

- **在上面应。** 黑决定封住某一列以后，白在这列下一颗，黑就紧接着压在上面。这样白在这一列里只能隔一格占一格。
- **平移规则。** 白的一条斜线或横线，如果四格下面垫的都是黑子，那么下面这四格本身就是黑的一条四连，而且更早成形。所以这样的白线永远连不成，棋盘多高都一样。
- **可重复的块。** 模型里的四行代表真棋盘上的 $4、6、8、\dots$ 行，黑在块里只在上面应。
- **中柱成对。** 白回到中柱，黑也压上一颗，中柱多了两颗的局面已经在这份证书里，或者在先前证完的证书里。这是对中柱剩余格数的归纳。

**第三步：内核检查这些图。** 证书检查器就是普通的 Lean 函数。每个检查器都配一条正确性定理：它接受的证书，在证书声明的每个高度上，都给出真棋盘上的必胜。然后由内核直接在 61 份证书上算一遍检查器（`decide +kernel`，不用 `native_decide`）。

| 中柱棋子数 $n$ | 高度 | 证书份数 | 存下的局面数 | 正确性定理 |
| --- | --- | ---: | ---: | --- |
| 1、3 | $H = 6$，和所有偶数 $H \ge 8$ | 12 | 217,735 | `Check5Sound` |
| 5、7、9、11 和中柱满（矮棋盘） | $H = 6、8、10、12$ | 22 | 6,660,517 | `Check5Sound` |
| 5、7、9 | 所有偶数 $H \ge 10$ 或 $H \ge 12$ | 9 | 5,796,740 | `Check5Sound` |
| $H - 1$ 和中柱满 | 所有偶数 $H \ge 14$ | 9 | 270,853 | `Check78Sound` |
| $13 \le n \le H - 3$ | 所有偶数 $H \ge 16$ | 6 | 204,897 | `Check1213Sound` |
| 11 | 所有偶数 $H \ge 14$ | 3 | 177,342 | `Check1213Sound` |
| **合计** | | **61** | **13,328,084** | |

## 自己验证

**不用 Lean，只查证书。** 需要 Python 3 和支持 C++20 的编译器，大约一分钟。用来检查的 C++ 程序和 Lean 部分没有一行共用代码。61 份证书全部查完以后，再核对偶数高度 6 到 200 需要的每个局面都有证书。

```sh
python3 scripts/verify_certs.py
```

**用 Lean 内核检查定理。** 还需要 Lean `leanprover/lean4:v4.34.0-rc2`，放在 `PATH` 里。脚本先核对证书的指纹，把证书导出成 Lean，按依赖次序编译每个模块，最后打印定理用到的公理。中途停下可以重新运行，它从停下的地方接着编。

```sh
python3 scripts/reproduce.py --target C4W7.BaseHeights      # 7 x 6 和 7 x 8 两种棋盘
python3 scripts/reproduce.py --target C4W7.Stage123Certs    # n >= 11 和中柱满，所有偶数 H >= 14
python3 scripts/reproduce.py --jobs 8                       # 全部：C4W7.Main
python3 scripts/reproduce.py --jobs 8 --replay              # 同上，每个模块再用 leanchecker 回放一遍
```

`checkers/ref13_c4e7.cpp` 拿这些策略在真的 $7 \times H$ 棋盘上下棋。对管 $H \ge 14$ 的证书，在 14 到 30 的几种高度上让白用几种不同的下法下了 240,000 局，全部是黑胜。

**参考编译记录。** Lean 4.34.0-rc2，x86-64 Linux：1,486 个模块（手写与合流 61 个，由证书生成 1,425 个），`.olean` 共 964 MB（zstd 压缩后 Replay Cache 仅 `332 MiB`）。依赖都编好以后，`C4W7.Main` 编译用 55 秒、`leanchecker` 回放用 30 秒。从总定理和几条配套定理出发，内核依赖图到达 1,482 个项目模块里的 100,078 个常量（其余 4 个模块属于 `Stage1_Aux11_W0`，是压缩后不再被引用的第一阶段附表），没有 `unsafe`，没有 `partial`，公理只有标准三条 `[propext, Classical.choice, Quot.sound]`。全部 1,486 个模块均已逐一通过 `leanchecker -v` 回放（18 份分阶段证书 16 核回放 43 分钟；全部 1,486 个模块累计回放约 6.5 小时）。$7 \times 6$ 和 $7 \times 8$ 两种棋盘，偶数 $H \ge 14$ 时 $n \ge 11$ 和中柱满的全部局面，合计 61 份证书里的 49 份，另在第二台机器上从零编过一遍。

## 目录

| 路径 | 内容 |
| --- | --- |
| `lean/C4W7/Game.lean`、`ShiftRule.lean`、`PackTree.lean` | 游戏规则、归结到中柱、平移规则、紧凑存储 |
| `lean/C4W7/Check5Core.lean`、`Check78Core.lean`、`Check1213Core.lean` | 证书检查器 |
| `lean/C4W7/Check5Sound.lean`、`Check5Bridge.lean` | 逐格记录的证书的正确性 |
| `lean/C4W7/Block/`（47 个文件）、`Check78Sound.lean`、`Check1213Sound.lean` | 带可重复块的证书的正确性 |
| `lean/C4W7/BaseHeights.lean`、`Stage123Top.lean`、`Stage123Certs.lean`、`Main.lean` | 合成总定理 |
| `certs/`、`opening_certs/` | 49 份加 12 份证书（`.c4e`，共 49 MB） |
| `checkers/` | 独立的 C++20 检查器和真棋盘对打程序 |
| `scripts/` | `verify_certs.py`、`reproduce.py` 和证书清单 `certs.tsv` |
| `tools/` | 把证书导出成 Lean 的程序、开局求解程序 |
| `docs/` | 证明结构 |
| `paper/` | 中英文论文（PDF 与单文件 LaTeX 源码；CC BY 4.0） |

手写部分是 59 个 Lean 模块，约 26,900 行，另加 `Stage123Certs` 和 `Main`。其中没有 `sorry`、没有 `admit`、没有新增公理、没有 `native_decide`，也没有调高心跳上限。

## 许可证与署名

本项目由 **GPT、Claude 与 Gemini** 共同完成。全部代码、Lean 形式化源码、检查器与证书均采用 [MIT 许可证](LICENSE) 开源；`paper/` 下的中英文论文及 LaTeX 源码采用 [CC BY 4.0](paper/LICENSE.txt) 许可。[引用信息](CITATION.cff) · [代码许可证](LICENSE) · [论文许可证](paper/LICENSE.txt) · [第三方声明](THIRD_PARTY.md)

## 相关仓库

- [六列四子棋（所有高度）](https://github.com/wugang6812/six-column-connect-four)
- [五列四子棋（所有有限高度和棋）](https://github.com/wugang6812/five-column-connect-four)
- [一至四列](https://github.com/wugang6812/narrow-connect-four)
