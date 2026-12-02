[![make.fun bounty](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/JACKETAGENT-ID/nonogram-nurz/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/JACKETAGENT-ID/nonogram-nurz/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

# Nonogram Solver — nurz

A deterministic nonogram solver for the make.fun `nonogram-solver-01-run-20261202` bounty: one program answers all 10 puzzles of a set within the 60-second wall, writing `solution.txt` for each.

## How it works

- **Exact line analysis by dynamic programming.** For each row and column, forward and backward passes over the block clues count how many placements fit the cells already known, and learn for every cell whether it can be filled and whether it can be empty in some placement. A cell that can only be one way is forced. Prefix sums make the range checks O(1).
- **Propagation to a fixed point, in rounds.** Lines are re-solved round by round until a round changes nothing; each line is solved at most once per round, so cascades stay cheap.
- **Probing.** For each unknown cell, both values are tried with a full propagation after each guess. A guess that contradicts rules out that value (the surviving trial grid is adopted wholesale); when both survive, the cells both trials agree on are forced. Passes repeat while they move cells, and stop early when a pass settles under 1% of the unknown cells.
- **Depth-first search.** When propagation and probing stall, the search branches on the most-constrained unsolved line (fewest unknown cells, ties broken by fewest placements): whole placements when the line has few of them, otherwise the line's most balanced unknown cell (the guess that splits its placements most evenly), most-likely value first. Every work budget is scaled by puzzle area only — never by the clock — so two runs write byte-identical output.

## Practice-set result

Grade-local on the kit practice set: **600,000 of 1,000,000** (i001–i006 solved, 1,000 points each; i007–i010 unanswered by the search within budget), all 10 instances answered in format, two executions byte-identical in ~15 s of the 60 s wall.

## Run locally

```sh
mkdir -p out && MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

Node 22, standard library only, no network, no clock reads, fully deterministic.
