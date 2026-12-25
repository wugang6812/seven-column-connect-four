import Lake
open Lake DSL

package «seven-column-connect-four» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

/-- All 58 pure mathematical, soundness, and bridge modules (zero certificate downloads required). -/
@[default_target]
lean_lib C4W7 where
  roots := #[
    `C4W7.Game, `C4W7.ShiftRule, `C4W7.PackTree,
    `C4W7.Check5Core, `C4W7.Check5Sound, `C4W7.Check5Bridge,
    `C4W7.Check78Core, `C4W7.Check1213Core,
    `C4W7.Block.Matches78, `C4W7.Block.Col, `C4W7.Block.MixCol, `C4W7.Block.BlockFolding, `C4W7.Block.Lines,
    `C4W7.Block.Safe, `C4W7.Block.Trans, `C4W7.Block.Trans2, `C4W7.Block.Trans3, `C4W7.Block.Step,
    `C4W7.Block.Node, `C4W7.Block.Leaf, `C4W7.Block.PlanA, `C4W7.Block.PlanB, `C4W7.Block.PlanC,
    `C4W7.Block.PlanD, `C4W7.Block.Plan, `C4W7.Block.Bits, `C4W7.Block.Dec, `C4W7.Block.Br78a,
    `C4W7.Block.Br78b, `C4W7.Block.Br78c, `C4W7.Block.Br78d, `C4W7.Block.Br78e, `C4W7.Block.Br78f,
    `C4W7.Block.Br78g, `C4W7.Block.Br78h, `C4W7.Block.Br78i, `C4W7.Block.Tower, `C4W7.Block.Pair,
    `C4W7.Block.PairS, `C4W7.Block.Br12a, `C4W7.Block.Br12b, `C4W7.Block.Br12c, `C4W7.Block.Br12d,
    `C4W7.Block.Br12e, `C4W7.Block.Br12f, `C4W7.Block.Br12g, `C4W7.Block.Br12h, `C4W7.Block.Br12i,
    `C4W7.Block.Br13a, `C4W7.Block.Br13b, `C4W7.Block.Pair13, `C4W7.Block.Br13c, `C4W7.Block.Br13d,
    `C4W7.Block.Br13e, `C4W7.Block.Br13f, `C4W7.Check78Sound, `C4W7.Check1213Sound, `C4W7.Stage123Top
  ]

/-- End-to-end unconditional proof assembly (`BaseHeights`, `Stage123Certs`, `Main`) once the 61 certificate modules are generated/staged. -/
lean_lib C4W7Complete where
  srcDir := "."
  roots := #[`C4W7.BaseHeights, `C4W7.Stage123Certs, `C4W7.Main]
