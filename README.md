# sep-rg

Separation logic for concurrent programs, in Lean 4 with Mathlib: the separation logic of
[`sep-alg`](https://github.com/onomatic/sep-alg) on the programs and specifications of
[`rg-algebra`](https://github.com/onomatic/rg-algebra).

| Library | What it holds |
| --- | --- |
| `SepRG` | Separation logic on programs over lenses: specifications as families of ordinary triples over frames, stable frames and wands, parallel composition by footprints, over families of threads too, memory layout and allocation, sharing; couplings for data refinement as separation-logic assertions, simulated locally and combined by ownership; separation-logic reasoning for `rg_vcgen`; `grw_in` from `rg-algebra`, rewriting assertions at a pattern; the entailment tactics of `sep-alg` (`ac_cancel`, `res_mp`, named factors, `sep_auto`) on commands, through `∥` and `⋒` |
| `SepObs` | Separating conjunction in the trace model of `rg-algebra` |
| `SepRGTest` | Examples and regression tests: heaps and arrays, a sieve and a parallel search, programs talking to the outside world, a 6502 loop beside a device |
| `SepRGArchive` | Liberation from `∥` in an older trace model, and the constrainer reading: earlier approaches, kept compiling for reference |

## Building

Lean `v4.36.0-rc2` and Mathlib `v4.36.0-rc2`, through `sep-alg` and `rg-algebra`:

```sh
lake exe cache get
lake build
```

Everything builds with no `sorry`s; `SepRGTest/Axioms.lean` checks, as it builds, that every
declaration uses no axioms beyond Lean's own.

## Documents

Design notes, written as the work went; each says at the top how much of it is built.

- `docs/FutureWork.md`: design notes, open questions, and what has been done, across all three
  repositories.
- `docs/FrameRewrites.md`: frames, guarantees and program rewrites (design only).

## Related repositories

- [`sep-rg-showcase`](https://github.com/onomatic/sep-rg-showcase): worked examples, from
  separation logic on a single state to a 6502 loop beside a device.
