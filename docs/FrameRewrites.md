# Design note: frames, guarantees and program rewrites

Status: design only, nothing here is formalised yet. Pen-and-paper reasoning; the claims marked
*conjecture* still need proofs.

## Motivation

The current `Triple` (in `SepAlg/Logic.lean`) defines correctness as running a function inside
the footprint of the precondition's resource. The frame rule then holds by construction. That
is a fine internal model, but it is not a specification semantics. In general:

- a precondition is just a *test*;
- a program runs however it likes;
- so the frame rule fails, since the program may write into the frame.

The goal is to recover framing by making frames explicit, and then to use frames to justify
algebraic *rewrites* of programs: reordering, shifting steps past each other, running them in
parallel.

## Setting

- Programs are elements of a specification algebra `Spec`. Start with `Rel α`, a full quantale
  under relational composition `;`. Later, move to rely-guarantee algebras with `;`, `∥` and
  weak conjunction `⋒`.
- An assertion `P` over resources gives a state predicate `⟦P⟧` through the embedding
  (`SepAlg/Embedding.lean`), and so a test `τ⟦P⟧`: the identity relation restricted to `⟦P⟧`.
- A plain triple is `τ⟦P⟧ ; c ≤ c ; τ⟦Q⟧`. It has no frame property.

## Frame-closed triples

Define a triple to hold for every frame:

    {P} c {Q}  :⟺  ∀ R, τ⟦P ∗ R⟧ ; c ≤ c ; τ⟦Q ∗ R⟧

The frame rule holds by definition. The condition is closed under suprema in `Rel α`, so there
is a largest such program,

    ⟪P, Q⟫ := ⨆ {c | {P} c {Q}},

which is a specification construct.

**Frame-closure gives a guarantee.** Quantifying over every frame compatible with `P`'s
footprint, including frames that pin every value outside it, forces `c` to leave everything
outside the footprint unchanged. So `c ≤ guar(...)` in the rely-guarantee sense: a constraint
on which parts of the state *change*.

## The catch: writes are confined, reads are not

On a record with fields `x` and `y`:

- `c = (x := y)` satisfies `{x ↦ _} c {x ↦ _}` for every frame. It never writes `y`, and since
  states are total, reading a cell you do not own cannot fault.
- `d = (y := 1)` satisfies `{y ↦ _} d {y ↦ 1}` for every frame.

But `c ; d` ends with `x = y₀`, while `d ; c` ends with `x = 1`. Even the specifications do not
commute: after `y := 1` the old value is gone, so `⟪y ↦ _, y ↦ 1⟫ ; ⟪x ↦ _, x ↦ _⟫` cannot
produce `x = y₀`.

In heap separation logic, reads of unowned memory are excluded because they fault when the
cell is absent, and safety is part of the frame property. With total states that mechanism
is not available, so frame-closure gives *write* confinement only.

## Two kinds of confinement, two kinds of rewrite

- **Write confinement**, from static frames, supports rely-guarantee laws. *Conjecture*:
  parallel introduction

      ⟪P ∗ R, Q ∗ S⟫ ⊒ ⟪P, Q⟫ ∥ ⟪R, S⟫

  holds, because each side's postcondition is stable under the other's writes. This is the
  rely-guarantee argument, and it does not need reads to be confined.
- **Read and write confinement**, from commutants, supports reordering and exchange:

      c ; d = d ; c        c ∥ d = c ; d

  These need `c` confined to a closed footprint `S`, so that it commutes with everything in
  `S'`. That is noninterference, and it is exactly what closed bases encode: the commutant
  forbids reading the frame as well as writing it.

## Frames as actions

To get commutation from separation logic, make frames *actions* rather than static
assertions:

    ∀ R, ∀ d confined to R's footprint:  τ⟦P ∗ R⟧ ; d ; c ≤ c ; d ; τ⟦Q ∗ R⟧

That is, any action on the frame can be shifted past `c`. The static frame rule is the special
case where `d` is the identity. Write `⟪P, Q⟫ᶜ` for the largest such program.

*Conjecture*: `⟪P, Q⟫ᶜ` coincides with confinement to `guar S` for the closed footprint `S` of
`P`, linking separation logic frames to commutants.

## The intended chain

1. A separation-logic frame (static) gives a guarantee: write confinement.
2. A guarantee plus stability gives parallel introduction.
3. Frames as actions give membership in the closed footprint, hence commutation, hence
   reordering and the exchange law.

Step 3 is where the commutant structure of `ClosedResource` does the work.

## Relation to rely-guarantee algebras

- `guar S` for a closed set `S` is a guarantee, and `S'` describes what the environment may do
  without disturbing you, so commutants supply rely-guarantee pairs.
- Separating conjunction of explicitly framed specifications should come out as a structured
  form of parallel decomposition.
- Convolution into `Spec` gives two products on `ρ → Spec`: pointwise `;` (same resource
  throughout) and convolution `∗` (split the resource). Their exchange law,

      (F ∗ G) ; (H ∗ K) ≤ (F ; H) ∗ (G ; K),

  needs specifications on disjoint resources to commute, which again is what commutants
  provide.
- With only one-sided distributivity, as for general monotone predicate transformers,
  convolution is only laxly associative: `(F ∗ G) ∗ H ≤ F ∗ (G ∗ H)`. Relations and
  disjunctive specifications give an honest quantale.

## First targets

1. `Spec = Rel α`: tests from assertions, and frame-closed triples.
2. Formalise the `x := y` / `y := 1` counterexample.
3. Define `⟪P, Q⟫` and `⟪P, Q⟫ᶜ`, and prove that `⟪P, Q⟫ᶜ` gives commutation with frame actions.
4. Show the current `Triple` embeds as the case where the frame is the precondition's own
   footprint.
