# Future work: coordinates, presheaves and information algebras

Covers all three repositories: paths under `SepAlg/` are in `sep-alg`, those under `RGAlgebra/`,
`Obs/` and `RGAlgebraTest/` in `rg-algebra`, and the rest in this one.

Speculative notes from design discussions. Nothing here is formalised yet unless stated.
Each section ends with a concrete first target.

## 1. Coordinate systems and cancellativity

`idemResource α` is positive but not cancellative (`SepAlg/Properties.lean`). The witness is
a duplicable read-only resource `r` with `r * r = r = r * emp`.

**Conjecture.** Cancellativity holds once bases are restricted to *cylinders* of a coordinate
system.

- A *coordinate system* on a state type `σ` is a single lawful lens
  `L : LawfulLens σ ((i : ι) → A i)`. Coordinate `i` is `L` followed by the projection at `i`.
  Lawfulness gives `σ ≅ ((i : ι) → A i) × C` for some complement `C`. Record fields
  (`ι` = field names) and heaps (`ι` = addresses, `A i = Option Val`) are instances.
  Pairwise independent lenses are not enough on their own: infinite index sets need a joint
  update, and the lenses must jointly carve out a product.
- The *cylinder* `C_I`, for `I ⊆ ι`, is the closure of the footprints of the coordinates in
  `I`: every function that reads and writes only those coordinates.
- Expected facts:
  - `C_I' = C_{Iᶜ}` (Haag-style duality; the record test checks the two-field case);
  - `C_I ∨ C_J = C_{I ∪ J}`;
  - `C_I ## C_J ↔ I ∩ J = ∅`.

  So cylinders form a Boolean lattice, isomorphic to subsets of `ι`.
- Cancellation then works in two steps.
  - **Bases:** `C_I = (C_K ∨ C_I) ∩ C_K'`, a relative complement.
  - **Points:** read off the `I` coordinates of `p_z ∘ p_x = p_z ∘ p_y`.

  A nontrivial cylinder is never commutative, so there are no duplicable resources besides `emp`.
- Cost: read-only resources and prism-based conditional resources fall outside this class.
- Open: is there a converse? The argument uses a Boolean lattice of bases with no nontrivial
  duplicable elements. Cylinders are the canonical source of that, but maybe not the only one.

**First target.** For two independent lawful lenses, show that resources whose bases are their
cylinders cancel.

## 2. Presheaves and cosheaves

- **States form a sheaf.** Over subsets of `ι` ordered by inclusion,
  `F(I) = (i : I) → A i`, with restriction `F(J) → F(I)` that forgets coordinates. This is a
  sheaf on the discrete space `ι`. A coordinate system is a lens from `σ` onto the global
  sections, and composing with restrictions gives a natural family of lenses onto every `F(I)`.
- **Footprints form a precosheaf.** `I ↦ C_I` is covariant. Disjoint regions give commuting
  footprints (locality), and `C_I' = C_{Iᶜ}` (duality). This mirrors nets of operator
  algebras in algebraic quantum field theory. Closed sets of endofunctions are the analogue
  of von Neumann algebras, and idempotent points the analogue of projections.
- **Sheaf versus cosheaf.** In general a cosheaf is a sheaf valued in the opposite category,
  and the two behave differently because `Set` is not self-dual. Here the values are closed
  sets, a self-dual lattice, and the commutant `S ↦ S'` *is* the order reversal. It turns the
  cosheaf condition `C_{I ∪ J} = C_I ∨ C_J` into the sheaf-style
  `C_{(I ∪ J)ᶜ} = C_{Iᶜ} ∧ C_{Jᶜ}`.
- **Non-discrete spaces.** A general poset or topology of overlapping regions should give
  non-Boolean footprint lattices. Overlaps would behave like shared state, so read-only and
  shared permissions might arise from the geometry rather than being added by hand. The sheaf
  condition reads as local reasoning: consistent local views glue into a global one.

**First target.** Define coordinate systems as above and state the sheaf-on-a-discrete-space
correspondence.

## 3. Septraction as restriction

Let `P_K` mean "own the coordinates in `K`, with any values". For `Q` about coordinates `J`,
with `K ⊆ J` and `I = J \ K`:

- `P_K -⊛ Q` is the image of `Q` under restriction `F(J) → F(I)`: existential projection.
- `P_K * R` is the pullback of `R` along the restriction (cylindrification).
- `P_K -∗ Q` is universal projection.

These line up as Lawvere's quantifiers along the projection, `∃ ⊣ pullback ⊣ ∀`:

    (P_K -⊛ -) ⊣ (P_K * -) ⊣ (P_K -∗ -)

The second adjunction is ordinary residuation and already holds in any quantale. The first is
special: it should hold because `P_K` is precise.

**First target.** Prove `(P_K -⊛ -) ⊣ (P_K * -)` for a coordinate system.

## 4. Information algebras

Labelled information algebras (Kohlas; valuation algebras of Shafer and Shenoy) have
information `φ` with a domain `d(φ)`, combination `⊗`, and focusing `φ↓x`. The standard model
is relational databases: natural join and projection.

| Information algebras | Separation logic over coordinates |
|---|---|
| domain `d(φ)` | footprint `I` |
| focusing `φ↓x` | septraction by ownership of what is forgotten |
| combination `⊗` | `*`, but only on disjoint domains |

- **Where it differs: duplication.** Information algebras are idempotent, `φ ⊗ φ↓x = φ`;
  separation logic is not, since `P * P` is usually unsatisfiable. Information can be copied;
  resources cannot. On disjoint domains, natural join is the product and agrees with `*`. On
  overlapping domains it behaves like `∧`.
- **Read-only resources.** These are exactly where `P * P = P`, so the read-only fragment is
  where separation logic becomes an information algebra.
- **Frame-style axioms.** The combination axiom `(φ ⊗ ψ)↓x = φ ⊗ ψ↓(x ∩ d(ψ))` (for
  `d(φ) ⊆ x`) reads as `P_K -⊛ (P * R) = P * (P_K -⊛ R)` when `K` is disjoint from `P`'s
  footprint.
- **Domain-free form.** Domain-free information algebras correspond to cylindric algebras
  (Kohlas). This matches the embedding of compatible assertions as cylinders.
- **Possible payoff.** Local computation (join trees, message passing) might transfer as a
  way of organising local reasoning over large states.

**First target.** For a coordinate system, show that precise assertions with their footprints
form a labelled information algebra with combination defined only on disjoint domains.

## 5. Prisms

There is one points-to, `o ↦ₐ v`, for anything with an update of a focus composing as functions
do (`SepAlg.Setter`, `SepAlg.ToSetter`): lenses, well-formed prisms (`prismSetter`), and lenses
followed by prisms (`Setter.comp`). Its rules hold for every setter (`triple_over`,
`mapsTo_D_iff`, `pt_sep_satisfiable`); only what it says of the state depends on the setter
(`embed_pt` for a lens, `embed_pt_prism` and `embed_pt_lens_prism` for prisms,
`embed_pt_setTo` in general). Through prisms (`SepAlg/Prism.lean`, examples in
`SepAlgTest/Prisms.lean`) it gives conditional ownership: "if `x` exists, it is `v`". Such
points-to separate alternatives rather than locations: those through the two cases of a sum
separate on the same state, since an update of one case is a no-op in the other, and their
conjunction owns one value per case. A program can update each case in turn and resolve which
held from the postcondition (the showcase's S1). For programs, `rg_vcgen` writes through any
setter (`setterWrite`, `wp_write_setter`), of a focus the environment keeps (`setterFixed`,
which writes through an independent setter do: `setterWrite_subset_setterFixed`), so two
threads can each update one case of a sum in parallel (`SepRGTest/PrismSL.lean`, the
showcase's S4). Reads stay through lenses: a read through a prism returns an `Option`, whose
rule would ask for the rest's precondition at both outcomes. Deletion is compatible with owning
the contents, but creation is not. Open questions:

- Do prism footprints fit the cylinder picture, perhaps over a sum-shaped site?

**Conditional ownership is not precise, by design.** A prism cell `x? ↦ v` reads the tag (which
case the sum is in) but does not claim it. So the assertion holds both when the cell owns the
sum and when the rest of the world owns the tag, and the split between them is ambiguous.
Concretely, the prism's basis already contains the case tests, so a frame owning only those
tests merges with the cell exactly as the empty frame does. This was checked by brute force in
the relational model on `Fin 2 ⊕ Fin 2` (§8).

This is the same mechanism as read-only resources (§1, `ReadOnly.not_precise`), restricted to
the tag. It is also the price of the weaker claim: not owning the tag is what makes deletion
compatible with owning the contents. To own a sum-typed field precisely, own the tag as well,
with the lens cell `x ↦ some v`, which is precise in the relational model.

## 6. Transporting resources along lenses

A lens `π : LawfulLens β α` transports updates by `π.over : End α → End β`, a monoid
homomorphism, and so closed sets by `S ↦ (π.over '' S)''`. The hope was that this gives a
morphism of partial monoids `closedResource α → closedResource β`, so that physical assertions
lift to ghost-augmented ones.

Brute-force search on `α = Fin 3`, `β = Fin 3 × Fin 2` (all commutants computed exhaustively)
shows:

- **Closure does not commute with transport in general.** For `X = {swap 0 1}` on `Fin 3`,
  `X'' = {id, swap, const 2}`, but `π.over (const 2)` is not in `(π.over '' X)''`. A ghost
  update may depend on which orbit of `X` the physical state lies in, and `const 2` moves
  states between orbits.
- **Merges of incompatible closed sets are not preserved.** Among all pairs of closures of
  single functions, 6 pairs have `(π.over '' (R ∨ S))'' ≠ (π.over '' R ∪ π.over '' S)''`.
- **Merges of compatible closed sets were always preserved** in every case tried: all pairs
  of closures of singletons, and 1500 random pairs of closures of one or two functions.

*Conjecture*: transport is a morphism of partial monoids, preserving merges exactly for
compatible pairs, which is all a partial-monoid morphism needs.

Ghost state does not depend on this: `SepAlg/Ghost.lean` works directly on the augmented
state, reaching physical locations through composed lenses. Transport would only be needed to
reuse proofs done over `α` inside `β`.

## 7. Forward reasoning and precision

The forward reasoning of Bannister, Höfner and Klein (*Backwards and Forwards with Separation
Logic*, ITP 2018) is partly ported. This section records what holds, what fails in the
current model, and the candidate fixes.

**Formalised.**

- `SepAlg/Septraction.lean`, directly on any convolution algebra over a proto-quantale `Q`
  (no Boolean structure):
  - septraction `(P -⊛ X) x := ⨆ y, P y * X (y·x)` and coimplication
    `(P ❀∗ R) z := ⨅ (y·x = z), P y ⊸ R x`; compare the wand, `(P -∗ R) x = ⨅ y, P y ⊸ R (y·x)`
    (`bres_apply`);
  - the Galois connection `P -⊛ X ≤ R ↔ X ≤ P ❀∗ R`, as a `Residuated` instance, so
    `residuate` introduces coimplication;
  - for assertions, agreement with the Boolean definitions `(P -∗ Xᶜ)ᶜ` and `(P ∗ Rᶜ)ᶜ`
    (`Assertion.sept_eq`, `Assertion.coimp_eq`);
  - reverse modus ponens `X ≤ P ∗ ⊤ → X ≤ P ∗ (P -⊛ X)` for assertions, by the split itself,
    with no precision needed;
  - `Precise P := ∀ R, P ∗ R ≤ P ❀∗ R`, equivalent to cancellation `P -⊛ (P ∗ R) ≤ R`
    (`precise_iff_sept_sep_le`), and for assertions to uniqueness of remainders
    (`Assertion.precise_iff`).
- `SepRG/Forward.lean`: `WPSpec.fwd`, the forward specification `{X} c {Q ∗ (P -⊛ X)}`, and
  forward rules for assignment and reading.

**The side condition.** In the paper, running a command without its resource fails, and partial
correctness absorbs the failure, so the forward specification holds for every `X`. Our triples
are tests on total states and nothing fails, so the forward rule needs `X ≤ P ∗ ⊤`. Forward
reasoning is therefore optional here: backward reasoning (`alg_wp`, `SepRG/Algebraic.lean`)
needs no frames and no precision.

**The obstruction: points-to is not precise in `closedResource`.** Brute force on states
`Fin 2 × Fin 3`, with `l` the lens onto the first component:

- `B_l'`, the commutant of the cell's basis, is the 27 maps `(a, c) ↦ (a, k c)`, i.e. `End(Fin 3)`.
- Two closed sets inside it, written as maps `k` on the second component:
  - `S` = all `k` with `k 0 = 0`;
  - `S'` = those that also map `{1, 2}` into `{1, 2}`.
- Both have `(B_l ∪ S)' = (B_l ∪ S')' = {id, (a, c) ↦ (a, 0)}`, so the same join with `B_l`.
- So `(l ↦ v) ∗ (S, id) = (l ↦ v) ∗ (S', id)`, and `P ∗ R ≰ P ❀∗ R` for `R = {(S, id)}`.

**Diagnosis.** Precision bundles two uniquenesses: the `P`-part, and the remainder
(cancellativity relative to `P`). Points-to is a single resource, so the first holds; the second
fails. For a frame `S ⊆ B'`,

    (B ∪ S)'' ∩ B'  =  (S' ∩ B')' ∩ B'  =  cl_{B'}(S),

the bicommutant of `S` computed *inside* `B'`. Merging closes the frame relative to `B'`, which
can be larger than `S`. `S'` is globally closed only because its commutant contains maps that
change `a` depending on `c`'s block. Inside `End(Fin 3)` those are unavailable, and the relative
closure of `S'` is `S`. In short, closedness is not intrinsic: it depends on the ambient monoid.

**Points are fine.** If `m ∗ r = m ∗ r'` for points-to `m`, the lens laws force the points of `r`
and `r'` to agree. So precision holds after embedding into states, and in particular

    embed ((l ↦ w) ∗ ((l ↦ v) -⊛ ((l ↦ v) ∗ F)))  ⊆  embed ((l ↦ w) ∗ F).

**A limitation that stays: imprecise predicates.** Septraction cancellation needs `P` to be
precise, and some useful predicates never are, whatever the model:

- read-only and other duplicable resources;
- conditional ownership through prisms (§5);
- in general, any predicate whose resource shares part of its basis with the frame.

For specifications involving them, the forward rule `WPSpec.fwd` is still valid (reverse modus
ponens needs no precision), but its postcondition `Q ∗ (P -⊛ X)` cannot be simplified by
cancelling `P`. Two partial escapes:

- commands that leave `P` unchanged, such as reads, can use rules that never introduce a
  septraction (`read_fwd` continues from `X` itself);
- backward reasoning needs no precision at all: weakest-precondition specifications compose with
  wands, and `alg_wp` closes the result with `sep_solve`.

So forward reasoning is a convenience for precise cells, and backward reasoning is the general
method.

**Candidate fixes.**

- *Locally closed bases.* Fix a family `𝔅` of bases, closed under merging compatible bases, with
  `S = cl_{B'}(S)` for compatible `B, S ∈ 𝔅`. Every singleton assertion is then precise, up to
  recovering points. There is no maximal such family: it is a design choice of generators
  (points-to cylinders, prism bases, read-only bases, …).
  - Brute force, relative to `l` only: 51 of the 57 closed sets inside `B_l'` are relatively
    closed. Compatible merges stayed relatively closed in all 285 pairs, and cancellation holds
    among them. Cylinder bases are a special case (§1).
- *A quantic nucleus.* Saturate frames under `r ~ r' ⟺ m ∗ r = m ∗ r'` for some compatible `m`,
  and work in the quotient quantale. If `m` ranges over all resources, `~` collapses resources
  with the same point but nested bases, and compatibility is no longer well defined. So `m` must
  range over a designated class.
- *Cancel on states only.* Use the embedded law above as a rule of consequence. It is enough for
  forward execution of assignments, but it is not an entailment between assertions.
- *Change the monoid* (§8). For relations, closedness becomes intrinsic for lens splits.

**First target.** Done for relations (§8): points-to is precise there, and the program logic
runs on the relational model. What remains is a forward-execution tactic over relational
resources, and the factor conjecture of §8.

## 8. Which monoid?

`ClosedSet` is generic over a symmetric relation on any monoid (`SymmRel M`). `closedResource`
is the instance `M = α → α`, with `Function.Commute`. The choice of monoid decides:

- what a footprint forbids (reading and writing, for functions);
- what points are, and how assertions embed into state predicates;
- which relation is natural;
- whether merging loses frame information (§7).

**Relations make points-to precise: formalised** in `SepAlg/RelResource.lean`, for every lawful
lens and any state type. `relResource σ` is `closedResource` with relations and the commutation
`r ⨾ s = s ⨾ r`. `RelLens.precise_pt` proves `Precise (l ↦ᵣ v)`, so `sept_sep_le` applies. The
proof avoids coordinates:

- relations commuting with the footprint are exactly those that *ignore the focus*: they never
  change `l.get`, and act the same whatever it is (`ignores_of_mem_polar`, `mem_polar_of_ignores`);
- every relation `y` is a union of `block ⨾ move`. `move` sets the focus from `a` to `a'`, and is
  in the footprint. `block` ignores the focus, and commutes with whatever `y` commutes with among
  focus-ignoring relations (`le_block`, `block_le`, `block_comm`);
- so an element of the merged basis that ignores the focus commutes with every such `y`, and lies
  in the frame (`frame_recover`). The frame's point is recovered by the lens laws (`point_cancel`).

The coordinate version of the same argument, with the numerical checks made before the proof,
follows. Take `M = Rel σ` under composition, with `σ ≅ A × C`:

- The commutant of the lens footprint is `id_A ⊗ Rel(C)`. Checked on `Fin 2 × Fin 2`: `B_l'` is
  exactly `id ⊗ Rel(Fin 2)`, and `B_l` has 16 elements, `Rel(Fin 2) ⊗ id`.
- *Block lemma.* For `S ⊆ id_A ⊗ Rel(C)`, a relation on `A × C` is an `A × A` matrix of relations
  on `C`, and it commutes with `id ⊗ s` exactly when every block commutes with `s`. So the global
  commutant of `S` is all block matrices over `K`, the commutant of `S` in `Rel(C)`. Checked on
  40 random `S` over `Fin 2 × Fin 2`: `|S'| = |K|^4` every time.
- Every commutant contains `∅` and `id`, so it contains the matrix units `E_{aa'} ⊗ id`. A
  relation commuting with all of them is `id ⊗ y`, so `S'' = id ⊗ cl_{Rel(C)}(S)`. Closedness of
  frames is intrinsic: the analogue of the commutation theorem for von Neumann algebras.
- So `(B_l ∪ S)'' ∩ B_l' = S` for every closed frame `S`, and the remainder is unique. Checked on
  `Fin 2 × Fin 2`: 19 closed frames, no failures. The points of points-to resources are recovered
  as before (`const_v ⊗ y = const_v ⊗ y'` forces `y = y'`). So points-to should be precise.

**Why functions fail.** The blocks of a function on `A × C` are partial maps on `C` with disjoint
domains, not elements of `End(C)`. The maps that kept `S'` closed are partial maps glued along
`a`. `Rel(C)` contains the partial pieces themselves, for instance the subidentity on `{1, 2}`.
That subidentity commutes with `S'` but not with `S`, so in `Rel(Fin 3)` the closures of `S` and
`S'` differ (50 and 10 elements), and relative closure no longer merges them.

**Open.**

- Points and embedding for relational resources: idempotent relations as points, the states
  as their range, and nondeterministic points.
- Which resources change. Commutants now range over nondeterministic relations, so read-only and
  duplicable resources need rechecking (§1).
- Precision for resources that are not lens-shaped (prisms, §5).
- The command algebra under `⨾`-commutation as a further instance, linking footprints to the
  rewrites of `docs/FrameRewrites.md`.

**Done since.**

- *Embedding.* The embedding into states only needs each resource's set of states, so it is now
  stated for any `StateResource` (`SepAlg/Embedding.lean`). Function-pointed models are
  instances via the range of the point. `relResource` is an instance via the range of its point
  relation, with `RelLens.embed_pt` giving `{s | l.get s = v}`. The program logic (`SepRG`) is
  generic over `StateResource`.
- *Assignment.* `SepRG/Relational.lean` proves `rel_wpspec_set`, the specification of assignment
  for relational points-to. `SepRGTest/Relational.lean` verifies `x := 1; y := 2` forwards, with
  `WPSpec.fwd` and septraction cancellation, which closedResource cannot do.
- *The counterexample is formalised.* `SepAlgTest/Imprecise.lean` proves
  `¬ Precise (fstL ↦ₐ v)` for `closedResource` on `Fin 2 × Fin 3`.
- *Read-only resources (§1).* The relational model is still not cancellative.
  `ReadOnly.readOnly p` has point the identity and a basis generated by the test for `p`. It is
  duplicable (`r ∗ r = r = r ∗ emp`), and its singleton is not precise (`ReadOnly.not_precise`).
  Precision is a property of particular resources, not of the model.
- *Prisms (§5).* Brute force on `Fin 2 ⊕ Fin 2`, with the prism onto `inl` and the conditional
  points-to `x? ↦ v`:
  - frame points are always recovered;
  - frame bases are not: 35 of 54 closed frames share their join with another;
  - smallest example: the empty frame `{∅, id}`, and the frame that also owns the case tests
    (the subidentities on `inl` and `inr`).

  The prism's basis already contains the case tests, so a frame owning them is absorbed. Conditional
  points-to is not precise, even with relations.

**A conjecture: precise cells are factors.** If `B ∩ B'` contains anything beyond `{∅, id}`, the
frame generated by it, with point the identity, merges with `m` as the empty frame does. So
precision of a singleton `{m}` with basis `B` requires `B` to be a *factor*, with trivial centre
`B ∩ B'`. This explains both failures:

- read-only bases are commutative, so they are their own centre;
- prism bases contain the case tests.

Lens bases are factors, and in the relational model the block decomposition gives the converse
for them. The von Neumann analogy is direct: factors are the algebras with trivial centre. Open:
is "factor" also sufficient for precision in the relational model, beyond lenses?

## 9. Convolving into commands

Convolution so far targets `Prop`: assertions are `ρ → Prop`. The aim is to target the command
algebra `C` instead, with resource-indexed specifications `ρ → C`. This needs a map
`⟦-⟧ : ρ → C` that is a lax morphism of partial monoids for some product on `C`.

**Encodings considered.**

- *Tests*, `⟦r⟧ = τ(states r)` with `⨾`. This collapses to conjunction: the `Prop` model again.
- *Steps*, `⟦r⟧ = π(point r)` with `⨾`. Not a morphism: one atomic step is not two, and the
  unit goes to a stuttering step rather than `nil`.
- *Interference*, which is the one formalised. The basis is a guarantee and its commutant a rely,
  with `∥` as the product:
  - compatibility is the rely-guarantee side condition;
  - merging is the parallel rule;
  - commutation gives stability.

**Formalised** in `SepRG/Interference.lean`, as an experiment in a concrete trace model. Commands
are sets of finite traces of program and environment steps, and `∥` synchronises traces. A
relational resource `x` has guarantee `⋃ basis`, rely `⋃ basis'` and precondition `states x`.
Its specification `⟦x⟧` is in assumption–commitment form: while the initial state is in
`states x` and environment steps are in the rely, program steps are in the guarantee.

- `par_AC` is the rely-guarantee parallel rule in this model.
- `par_spec`: `⟦y⟧ ∥ ⟦z⟧ ⊆ ⟦y ∗ z⟧` for compatible `y` and `z`, so `⟦-⟧` is a lax morphism.
  `par_rule` is its form for programs.
- `lift_mul_le`: lifting assertions to `ρ → Cmd` and convolving with `∥` gives
  `(P̂ ∗ Q̂) x ≤ ⟦x⟧`. `P ∗ Q` describes behaviours that split into a thread confined to a
  `P`-resource and one confined to a compatible `Q`-resource.
- `rely_stable`: the states of a resource are stable under its rely, from commutation alone.
- For points-to: the rely never changes the focus (`rely_pt`), and the guarantee contains every
  update of it (`set_mem_guar_pt`).
- Units are lax: `skip ⊆ ⟦emp⟧`. The empty resource also permits stuttering program steps.

**Design point.** The precondition and the rely must be *assumptions*: a violation releases the
commitment. With the precondition as a test instead, the lax morphism fails, because
`states (y ∗ z)` is only included in `states y ∩ states z`.

**In the algebra.** `RGAlgebra/Iteration.lean` and `RGAlgebra/Sync.lean` add what rely-guarantee
reasoning needs, following the synchronous algebra of Hayes and colleagues:

- ω-iteration `iter c`, the greatest fixpoint of `x ↦ nil ⊔ c ⨾ x`, with finite iteration
  `fiter c` (least fixpoint) and infinite iteration `infiter c` (greatest fixpoint of
  `x ↦ c ⨾ x`), ported from Isabelle's `Iteration` and `Distributive_Iteration`: isolation
  `iter c = fiter c ⊔ infiter c`, `fiter c = ⨆ n, cⁿ`, induction, leapfrog and decomposition.
  Laws that absorb what follows an infinite iteration need abort to be a left annihilator
  (the mixin `AbortSeq`), which the relational model lacks;
- `∥` is abort-strict (`abort_par`), and `chaos = iter (atom univ univ)` (`chaos_eq`), so
  guarantees may be introduced and relies removed (`guar_conj_le`, `le_rely_conj`); with
  infinite synchronisation (`InfiniteSync`, Hayes's `atomic_infiter_sync_refsto`), iterated
  atoms synchronise and guarantees combine exactly (`guar_par_guar_union`, `guar_conj_guar`);
- specifications by relations (`RelSpec`): `relSpec c q` constrains `c` to relate initial and
  final states by `q`, giving partial correctness `pspec q` (`c = chaos`) and total
  correctness `tspec q = pspec q ⋒ terminate` (`c = terminate`, `Termination`); assertion and
  final-test laws under `∥` and `⋒` (`Assert`); stability, trading and Lemma 18
  (`Trading`); the rely quotient and parallel introduction (`IntroPar`). Ported from
  Isabelle's `Test_Commands`, `Assertions`, `Termination`, `PartialSpecification`,
  `Specification`, `Relies_Guarantees`, `TradingRG`, `Rely_Quotient` and `IntroPar`.
  Isabelle's programming layer (`opt`, `idle`, expressions, assignment, if, while) is not
  ported;
- programs sorted by outcome (`Comp`): `Comp C β` is the runs that never return and, for
  each `b`, the runs that end returning `b`. It is a lawful monad, embedding faithfully into
  the continuation programs (`Comp.toProg_injective`), and carried componentwise along maps
  of command algebras preserving joins, `⨾` and `nil` (`SeqHom`, `Comp.map_bind`). When abort
  annihilates, programs form a completely distributive lattice, and programs from each index
  to the indices form a sequential algebra under Kleisli composition (`KEnd`), with families
  of predicates as tests. Loops carry their value as an index rather than in the state: a
  loop is the ω-iteration of its body there (`Comp.loop`), and its unfolding and rules for
  refinement, variants and families of invariants come from those of `iter` (`Comp.loop_unfold`,
  `Comp.loop_le`, `Comp.loop_le_of_wf`, `Comp.triple_loop`). A `SeqHom` preserving meets
  commutes with loops (`Comp.map_loop`). Parallel composition returns both results
  (`Comp.par`): a parallel composition finishes exactly when both sides do (`par_seq_bot`, from
  abort-strictness and exchange), so it is commutative, associative and has `skip` as unit up to
  rearranging results, and joining refines running sequences in parallel (`Comp.par_bind_le`).
  Statements are padded with idling (`idle`, Isabelle's `guar Id ⋒ term`), since parallel
  composition is synchronous and an unpadded `Comp.step` admits no environment steps: a padded
  step (`pstep`, `Comp.pstep`) guarantees its step or the identity, and two in parallel
  interleave (`step_seq_step_le_pstep_par`); under a rely a padded step refines its step between
  rely steps (`pstep_le_rely_pspec`), and terminates. Specifications stay commands, with `⋒`,
  relies and guarantees only in the algebra; a family of commands, one for each result, is a
  leaf of a program (`Comp.spec`), so refinement from a specification to code passes through
  programs whose leaves are specifications. The constructors are computed on such leaves result
  by result (`Comp.pure_le_spec`, `Comp.bind_le_spec`, `Comp.par_le_spec`, `Comp.map_spec`), so
  the algebra's sequential and parallel introduction apply to each result, and a loop refines a
  family of them by `Comp.loop_le_of_wf`. `SepRGTest/Sieve.lean` ports Isabelle's sieve
  (binary), with total correctness: the specification decomposes into two threads, each
  implemented by a loop of padded steps over a list, refining the specification as a program.
  `SepRGTest/FindP.lean` ports `findP` (Isabelle's is largely `sorry`): two threads search
  the even and odd indices, each carrying its index as a loop value, publishing its find for the
  other to stop early, and returning it; the parent returns the lesser, refining a
  specification of the result alone. Both use `rgt r g q` (`guar g ⋒ rely r ⋒ tspec q`,
  `RGSpec`), whose rules turn reasoning about a thread into reasoning about relations: composing
  sequentially, an initial test, trading, idling and padded steps, and parallel introduction.
  Relations are Mathlib's `SetRel` (`○`), relies and guarantees are given `IsRefl`/`IsTrans`
  instances so closures collapse (`relRTC_subset`, `idle_le_rgt_rely`, `pstep_le_rgt_rely`),
  and the remaining inclusions between set-builder relations are closed by `rel_grind`.
  Parallel introduction extends to finite families (`parBig`, `rgt_introduce_parBig`, and
  Isabelle's `spec_introduce_par_big` as `introduce_parBig`), keeping the joint guarantee so
  that induction can add one thread at a time. Still to do: n-ary parallel composition of
  programs returning results (`Comp.parFin`, with a result-wise rule), for an n-thread sieve;
  and refinement inside written code under a rely, if needed, as a judgement rather than a
  constructor.
- weakest preconditions and a verification-condition generator (`RGAlgebra.Wp`,
  `RGAlgebra.RGWp`, `RGAlgebra.RGVCGen`): the weakest precondition of a command is the residual
  of `⨾`, so it is conjunctive and exact for sequential composition by adjunction, with no
  model assumption. For programs, `Comp.wp m Q` is the weakest command after which `m` meets
  `spec Q`; the bind rule is an equivalence (`Comp.bind_le_spec_iff`), so `wp` commutes with
  `pure` and `bind` exactly. Relational residuals bound it from below through `rgt`, one rule per
  primitive, with stability built in. `rg_vcgen` computes the relational precondition backwards
  through a program and leaves inclusions of relations; the loop steps of the sieve and findP
  use it. Loops annotated with a specification family and a variant (`Comp.loopInv`) are
  handled too: each iteration is split on the loop value if the body matches on it, normalised so
  that each way it continues is checked at its own value, and reduced; the variant is left. The
  sieve's and findP's loops are `rg_vcgen` and their problem-specific facts. `for` loops over
  lists (`forIn`) are handled with specifications given to the tactic (`rg_vcgen [S]`), indexed
  by what is left of the list, needing no variant (the sieve's `remAll` is one); `match` on any
  variable by a case analysis of the precondition (`casesOn`) and a split; and `if h :` and `let`.
  One-state triples are encoded with a test (`Comp.RGTriple`: `seqL (τ p) m ≤ spec …`,
  equivalently `τ p ≤ wp m …` or `m ≤ seqL (assert p) (spec …)`), and reduced by the same
  tactic. Writes through a lens have a substitution rule (`SepRG.mem_relResid_lensWrite`). The
  conditions left are tagged (`step`, `done`, `variant`, `rely`, `guar`, `vc`), simplified, and
  rely and guarantee conditions are tried by `rg_side` (which is `rg_guar` once `SepRG.LensRG`
  is imported). Programs in `StateT`, `ExceptT`, `ReaderT` and `OptionT` over `Comp` are taken
  down to `Comp` by the transformers' `run` lemmas (the simp set `rg_unfold`): the monads are
  wrappers, local state an argument and a result, an exception a result matched on by each bind.
  A program with no rule is an error naming it. `for` loops over arrays and ranges of naturals
  are rewritten to loops over lists. `rg_vcgen with tac` closes the conditions `tac` closes
  (`grind` closes the toy loops entirely). Specifications of called functions need no
  registration: a stub `Comp.spec fun b => rgt r g (q b)` in the program is a leaf like any
  other. Lean's own `while`/`repeat` (`forIn` over `Lean.Loop`, which is `repeatM`) take a
  specification and a variant on the accumulator, `rg_vcgen [(S, v)]`. Lean pins `repeatM` only
  to some fixed point of its unfolding, and unfolds it only for an ordered monad
  (`Lean.Order.MonadTail`); programs are one, ordered by reverse refinement so that
  `partial_fixpoint` takes the fixed point with the infinite runs. With a variant every fixed
  point meets the specification (`Comp.loopForIn_le_spec`), by well-founded induction. Variants
  are proved by `rg_variant` (findP's by hand before). `break` and early `return` work; a
  `match` on a non-variable is generalised first. A loop whose termination rests on the shared
  state takes a variant on the state, `rg_vcgen [(S, ⟨v⟩)]`
  (`Comp.loopForIn_le_spec_of_stateVariant`): its specification is indexed by a bound `k` on the
  variant, asserted at the start of the rest of the loop, so the base case `k = 0` is abort, and
  each step is a triple from below `k + 1` to below `k`, after the environment's steps; so the
  rely must not increase the variant. The bounds meet in the specification itself. This needs no
  fixed point in particular, so it holds for whichever `repeatM` picks. Invariant suggestions are
  left to tools outside Lean.
- other monads, and `IO`. A monad whose meaning can be given in Lean is verified through a monad
  morphism into programs (`RGAlgebra.RGInterp`), as `Std.Do` interprets monads into predicate
  transformers (`WPMonad`); `rg_vcgen` pushes it through binds (`RGAlgebraTest/Interp.lean`: a
  freer monad of counter operations, handled by atomic steps). `IO` has no such morphism: its
  primitives are opaque, and `Std.Do` has no instance for it either. Programs meant to run are
  written against an interface of effects on a world (`RGAlgebra.MonadWorld`: an atomic step,
  `Comp.atomic`, and parallel composition), proved at programs and run in `IO` with the world in
  a reference cell and threads as tasks (`SepRGTest/World.lean`, checked by `#eval`). The
  trust is in the `IO` instance: `IO.Ref.modifyGet` is atomic as it runs (take and put), though
  not as defined in the logic (get then set; `implemented_by`). Programs written in a concrete
  monad are generalised over it by `rg_generalize foo over {m} [Monad m] [Cls m]`
  (`RGAlgebra.Generalize`): the concrete monad is replaced by `m`, instance arguments mentioning
  it are synthesised again from the classes given (with their universes solved again), the
  user's definitions in that monad are generalised in turn, and `foo.gen_eq : foo = foo.gen` at
  the concrete monad is proved by `rfl`, so the translation is checked rather than trusted. Code
  using more than the classes (printing, say) is refused, naming the instance missing
  (`SepRGTest/Generalize.lean`: a `WorldIO` program and ordinary `StateT ℕ IO` code, both
  proved at programs). Code using `IO.Ref` directly is generalised over
  `MonadHeap α` (a method per cell operation) and its threads, run by `ioPar`, over `MonadPar`
  (`RGAlgebra.Heap`): equations marked `@[rg_prim]`, by `rfl`, rewrite the operations into the
  methods before generalising. At programs the world is the heap `IO.Ref α → α`, references
  being opaque names of cells and each operation one atomic step; distinctness of cells is a
  hypothesis (`SepRGTest/Heap.lean`: moving one cell into another, and bumping two cells in
  parallel, proved and run). Allocation (`MonadAlloc`, `IO.mkRef`) is one step choosing a
  free cell, allocating and initialising it, or aborting if none is free
  (`Comp.atomicRelAssert`: once the environment has had its steps, a check and the step at once,
  so the environment cannot take the last free cell between them; `rg_vcgen` handles it by
  `le_wp_atomicRelAssert`). Nothing about the runtime is assumed: a specification shows a free
  cell exists at each allocation. `IO.Ref α` is opaque, so that there are infinitely many cells
  is a hypothesis (`Infinite (IO.Ref α)`), under which finitely many allocated leaves one free
  (`exists_free_of_finite`; `twoCells` and `mixed` are triples from finitely many allocated).
  An allocator proper would be a program over the heap. In separation logic there is one
  memory (`SepRG.Memory`: what each address holds, and which are allocated), and data types are
  laid out in it by layouts (`Layout`: for each base address, the region an object occupies and
  the object as a lens on its contents, and room beside finitely many allocated addresses),
  otherwise unseen; typed references are base addresses (`RefLayout`, an assumption, as
  `IO.Ref α` is opaque), and a reference is a lens onto its object (`refLens`). The free
  addresses are owned, by the one pool (`SepRG.SLAlloc`): `Pool A` says the allocated
  addresses are exactly the finite set `A` and owns which are allocated and every address
  outside `A`, so no frame can claim the region the runtime picks, and creating an object
  splits its region off, from `Pool A` to `r ↦ v ∗ Pool (A ∪ region r)` with the region clear
  of `A` (`create_sl`). The split needs only that the object's and the smaller pool's
  footprints lie within the pool's, and are independent, not an equality of resources; if the
  layout leaves padding, the object's padding is what the region held. `rg_vcgen` uses it as a
  registered specification (`SepRGTest/HeapSL.lean`: `twoCells`, `copy`, creating beside a
  given object with no hypothesis that they differ, and `mixed`, objects of two types from the
  one pool). The per-type cells (`Cells α`, `HasCells`) remain the model of the relational
  examples. The
  models at programs are in the separation layer (`SepRG.Cells`): a world reaches each type's
  cells through lenses (`HasCells`, a lens onto the cells however the world holds them, giving
  `HasHeap` and `HasAlloc`; worlds compose by products), a cell is a lens
  onto its contents (`cellLens`), writes are writes through it (`lensWrite`, so `rg_guar`
  closes guarantees), and threads own cells as they own lenses (`lensMoves`, relying on
  `lensFixed`); the rely conditions of threads owning distinct cells close by `rg_side`. Cells
  of different types are in different heaps, so cannot alias (`SepRGTest/Heap.lean`).
  Separation-logic specifications are relations (`SepRG.SLRel`): `slRel P Q`, from `P` to `Q`
  keeping any frame, `{x | ∀ R, x.1 ∈ embed (P ∗ R) → x.2 ∈ embed (Q ∗ R)}`, equivalently by
  the wand `∀ R, x.1 ∈ embed (P ∗ (Q -∗ R)) → x.2 ∈ embed R`. They compose, frame and weaken as
  triples do, an update with a triple is in its relation (`graph_subset_slRel`), and so the
  lenses' small axioms are those of cells. `rg_vcgen` takes them as any relational
  specification (`SepRGTest/HeapSL.lean`: `moveInto` from `r ↦ n ∗ s ↦ m` to
  `r ↦ 0 ∗ s ↦ n + m`, with no distinctness hypothesis). Through a step the precondition
  is again a family, each member's postcondition `Q ∗ R` pulled back (`relResid_slRel`, what
  `rg_vcgen` computes). Factoring one assertion out of it, `wp Q ∗ R`, is sound but stronger
  (`factored_not_weakest`). The member-wise wand form of a write is not always the weakest
  precondition either: resources carry partial permissions (a closed set of allowed updates),
  which the small axiom's full points-to cannot shrink into (`wand_ne_wlp`, on a boolean
  state). Whether it is the weakest precondition for postconditions made of points-to is open.
  So separation logic is a convenient form for some weakest preconditions, not a replacement:
  `rg_vcgen` computes the exact one, which through a write on a lens is substitution
  (`forall_mem_lensWrite`, in the extensible `rg_vc` simp set). Separation-logic proofs go
  backwards, as `alg_wp` does (`SepRG.SLWp`): a specification is a family of ordinary
  one-state triples over frames, `∀ R, RGTriple (frameRely r R) g (embed (P ∗ R)) m
  (embed (Q · ∗ R))`, with no separate kind of specification. The member at `R` relies on the
  environment keeping `R` (`frameRely`, the largest part of the rely under which `R` is a stable
  frame; without interference the rely itself, and a sequential specification states the
  diagonal directly). Each rule is a triple whose precondition is
  a function of its postcondition, in the wand form, so no frame is computed: a write through a
  lens `⨆ v, l ↦ v ∗ (l ↦ f v -∗ Y)`, a read `⨆ v, l ↦ v ∗ (l ↦ v -∗ W v)`, a call
  `⨆ i, P i ∗ (⨅ b, Q i b -∗ Y b)` over the specification's parameters (`wp_call_fam`; a
  procedure's frame rule is its specification's being a family), a loop its invariant beside the
  wand from the invariant at the end (`wp_forIn`, `wp_while`), and a conditional the conditional
  of the branches'. The suprema come from `rgt` distributing over unions (`rgt_iUnion`, the
  algebra's `conj_sSup`, giving `RGTriple.pre_iUnion`). What is left is one entailment from the
  specification's precondition, which `rg_vcgen` closes as `sep_cancel` and `sep_wand` do:
  cancelling points-to up to associativity and commutativity (values by equations), introducing
  wands by the adjunction, pure facts and suprema on the left as hypotheses, witnesses on the
  right as metavariables found by the cancellation (`SepRGTest/HeapSL.lean`: `moveInto`,
  `swap`, `moveTwice` calling `moveInto` twice, `forget`, allocation from the one pool, and the
  loops `sumInto` and `bumpN`, `rg_vcgen [I]`). There is one tactic, `rg_vcgen`, with two
  backward engines that talk through the algebra (the separate `sl_vcgen` is merged into it):
  on a triple from an assertion, or a family of them over frames, the precondition is kept an
  assertion (`SepRG.SLWp`); on any other goal it is a relation. Where the assertion engine has no
  rule, the precondition is `pull` of the exact relational one (`wp_any`), which the entailment
  turns back by the adjunction of `embed` and `pull` and hands to the relational engine, after
  which separation logic continues with the rest of the program, already processed (`fetchAdd`,
  a relationally specified callee; `double`, an update with no lens); and the relational engine
  uses separation-logic specifications through `rg_spec_bridge`, a family over what a call does
  not fix and the frame giving its relational precondition, exactly (`le_wp_of_frames`). One
  registry, `@[rg_spec]`. Writes have no rule of their own: their specifications are the small
  axioms over frames (`lensWrite_sl`, `setterWrite_sl`), registered, and a write is a call,
  framed by the wand. What separation logic adds to the engine is then the frame at a call, a
  residual (the stable wand), and the read rule; the entailment at the start is closed by the
  generic moves of `sep_solve`, `ac_cancel` (with one hint, `pt_le_of_eq`: points-to through
  the same setter cancel, leaving equations of values) and `residuate`, between which come the
  rules of the assertions: pure facts and existentials on either side, a stable wand entailed
  by a frame, splitting and joining structures, and `pull`. `ac_cancel` learned two things for
  it: a side of one factor, with no operator, and matching factors that hold the goal's own
  metavariables (witnesses not yet found), which stay as they are. Under interference a wand need not be
  stable: it describes states by what they could be completed to, and the environment may spoil
  a completion. So the frame of a step is the stable wand (`SepRG.stableWand`), the largest frame
  stable under the rely beside which the step's postcondition gives the rest's precondition: a
  frame since frames are closed under suprema (`stableFrame_iSup`), below the wand, the wand
  itself without interference (`stableWand_of_subset_diagonal`), and entailed by any frame
  beside which the premise gives the conclusion (`le_stableWand`). The entailment closes it
  with the given frame beside local parts (points-to on cells the rely fixes), so the side
  conditions of a write are only that the environment fixes the cell written; reads need no
  stability, so their wand stays plain. The same engine proves `bump`, `bumpTwo` and `bumpPar`
  under interference; the forward engine is gone. A `while` loop whose progress is in the state
  takes an invariant indexed by a bound, a ghost variant (`WhileBound`, `wp_while_bound`): each
  iteration that continues lands at a smaller bound, `⨆ n, ⌜n < k⌝ ∗ I n`, and the loop starts
  at some bound. Underneath is `Comp.RGTriple.loop_ghost`, by strong induction on the bound,
  which asks nothing of the rely: a triple's postcondition already holds after the
  environment's steps, so the environment cannot raise the bound past what the invariant says
  (`drain`, counting a cell down to zero, without interference and under a rely fixing the
  cell). Septraction (`SepRG.Forward`, `P -⊛ X`) is the forward dual of the wand, for
  preconditions not of the form `P ∗ F`. A relational specification gives the family
  (`rgTriple_frames_of_le_spec`); the converse
  needs specifications to preserve meets over the frames. Under interference the family ranges
  over frames stable under the rely (`SepRG.SLStable`): an assertion is local when its
  resources are idempotent and the environment keeps the states each describes (points-to on
  a cell the rely fixes, closed under `∗`), and a frame is stable beside any local part, which
  is what a thread's steps push through. A specification holds in any environment within its
  rely, so a caller in a stronger environment uses it, framing its rest (`bumpTwo` calls
  `bump` twice under a rely fixing both cells, each time framing the other). RGSep's shared
  state is not modelled by frames here: what the environment changes stays in the rely and
  guarantee relations. In parallel (`SepRG.SLPar`, `rgTriple_par_sep`): from the threads'
  preconditions separated to their postconditions separated, keeping any frame the environment
  keeps, with the rely-guarantee side conditions. Each thread contributes only its member at the
  frame `⊤`, kept by every environment (`frameRely_top`), so threads need no stable frames.
  Each thread's rely need admit the other's guarantee only where their footprints separate,
  as they do wherever the precondition holds; then the other's moves commute with what this
  thread owns (`outside`, `movesWithin_outside`), so a rely keeping the thread's foci admits
  them, and no independence of the threads' lenses or prisms is stated, and the triples combine by the rule for triples (`Comp.RGTriple.par`, from
  `assert_par` and `rgt_par_rgt_le`). The outer frame comes from footprints: each thread's
  assertions own a fixed closed set of updates and its guarantee moves within it, so the frame
  beside a resource owning both footprints, and saying nothing of their contents, is an
  invariant (`Comp.RGTriple.inv`); at the end the idempotent postconditions merge with it.
  `rg_vcgen` applies it backwards to threads with `@[rg_spec]` specifications, the threads'
  preconditions beside the stable wand from their postconditions (`wp_par_fam`; `bumpPar`: `bump` on two
  cells in parallel, with the side conditions closed from the cells' distinctness, and the
  case of one cell twice a precondition describing no state). Next: frames such as `∃ v, s ↦ v` that are stable but
  not local; reads and writes of cells described by more than a points-to
  (partial permissions), which the generators stop at; allocation in parallel (the pool is owned by one thread, the rely
  leaving it alone; threads allocating would share it under a grow-only protocol); models of console and files; and the outside world as the environment, primitives' behaviour and other
  processes as relies. No proof mode is needed: the conditions are
  ordinary propositions about relations, not entailments of an assertion language as in
  `mvcgen`.
- relies and guarantees from lenses (`SepRG.LensRG`): a thread owning the focus of a lens under a
  protocol `ρ` guarantees `lensMoves l ρ`, the relational lift `RelLens.over l ρ`, so in the
  lens's footprint. Reflexivity and transitivity come from the lens laws, a write keeping to the
  protocol is guaranteed (`rg_guar`), and the rely of a thread is the others' guarantee. findP's
  relations are now these, for function-coordinate lenses. `rg_vcgen` handles `Comp.par` by the
  rely-guarantee rule (`Comp.le_wp_par`), taking each thread's specification from lemmas marked
  `@[rg_spec]`; with relies that are the others' guarantees, the rely conditions close by
  reflexivity, and findP's top level is `rg_vcgen` plus its one mathematical fact. Not yet:
  postconditions as separation-logic assertions (findP's are about shared state, so would not
  benefit), and n threads (`parBig`). Shared ownership (`SepRG.famMoves`): a thread owns several
  foci of a family of independent lenses under a protocol, and owners may overlap; for a
  preorder protocol their moves compose within the union (`famMoves_comp_subset`), sharing
  without fractions for writes. The sieve's threads own the membership of their multiples under
  "only decreases", overlapping at common multiples, and `sieve_impl` is `rg_vcgen` with its
  side conditions by `rg_guar`.
  `⋒` and `∥` have AC instances, so `ac_rfl` rearranges them; In the model, pulling
  commands back along a surjective map of states and labels is a `SeqHom` that also preserves
  meets (`IndexedObs.pullHom`), whether or not the map of states is injective; exactness for
  `⨾` uses left cancellation of observations (`LeftCancel`, a new field of `IndexedObs`);
- environment steps `ε r`, with axioms (`SyncSteps`) synchronising them with program steps:
  - under `∥`: `π ∥ π = ⊥`, `π r ∥ ε s = π (r ∩ s)`, `ε r ∥ ε s = ε (r ∩ s)`;
  - under `⋒`: `π r ⋒ π s = π (r ∩ s)`, `ε r ⋒ ε s = ε (r ∩ s)`, `π ⋒ ε = ⊥`;
  - sequences headed by atomic steps synchronise step by step, and `nil` cannot synchronise
    with a step;
  - `skip = iter (ε univ)`. Tests distribute over both sides of `∥` (`Tests`, Hayes et al.'s
    axiom 50); the one-sided `c ∥ (τ p ⨾ d) = τ p ⨾ (c ∥ d)` holds only when `c ∥ ⊥ = ⊥`
    (their Lemma 4), since `∥` is abort-strict;
- `assert p`, the precondition as an assumption: abort if it fails;
- `rgSpec r g`: program steps in `g` while environment steps are in `r`, abort once the
  environment leaves `r`. `guar g` and `rely r` are its halves, with
  `rely r ⋒ guar g ≤ rgSpec r g`.

Proved from the axioms, by coinduction:

- the parallel rule `rgSpec_par`, and `spec_par` with preconditions;
- `skip` meets every specification.

`SepRG/RelyGuarantee.lean` then gives the resource specification
`⟦x⟧ = assert (states x) ⨾ rgSpec (⋃ basis') (⋃ basis)` in any such algebra. It proves
`par_rspec` (the lax morphism), `par_rule`, `skip_le_rspec` and `lift_mul_le` for the convolution
into `(C, ∥)`. `⟦emp⟧` is `guar (id)`: the empty resource allows stuttering program steps, and
`skip ≤ ⟦emp⟧` is all that holds.

The finite-trace version (`SepRG/Interference.lean`) remains as the first experiment. It is not a
model of the axioms: it has no termination, so no `nil`.

**Next.**

- ~~A nontrivial model of `SyncSteps`~~: done in `Obs`. Commands over runs, finite or infinite,
  satisfy every `RGAlgebra` class, and tell termination from divergence
  (`Run.terminate_lt_chaos`). See `docs/InfiniteObservations.md`.
- Compatibility of points-to on independent lenses in the relational model, so that
  `⟦x ↦ v⟧ ∥ ⟦y ↦ w⟧ ≤ ⟦x ↦ v ∗ y ↦ w⟧` can be stated for concrete programs.
- Sequential composition and ownership transfer: the pointwise `⨾` on `ρ → C` against the
  convolution `∥`, through the exchange law (`docs/FrameRewrites.md`).
- Using commutation beyond rely-guarantee: for compatible resources, interleavings of their
  steps can be reordered, which RG relies alone cannot justify.
- ~~Equality under a rely~~: done in `RGAlgebra.RelyClose`. Closing
  under a rely, `rely r ⋒ c`, is a nucleus: monotone, inflationary, idempotent, and lax for
  sequencing (`(rely r ⋒ c) ⨾ (rely r ⋒ d) ≤ rely r ⋒ (c ⨾ d)`), which is what holds in place of
  distributing weak conjunction over `⨾`; so closing the pieces and the whole is closing the
  whole. Rely-guarantee specifications are closed, so a command may be replaced by one equal
  to it under the rely. For programs, the closure acts on divergence and each result's
  returns and is lax for bind, so equality under the rely (`Comp.RelyEq`) is a congruence, and
  specifications and triples transfer along it. Padding an instruction with the
  environment's steps is equal under the rely to padding it with rely-closed idling, where
  stable guards survive.
- ~~Partial correctness under a rely~~: done in `RGAlgebra.Partial`. `rgp r g q` is
  `rgSpec r g ⋒ pspec q`: the guarantee on every run, finite or infinite, and `q` if it ends.
  A loop that need not exit meets it by an invariant alone, no variant, provided each
  iteration that continues takes a step: iterating forever without one is Zeno, and abort
  (`infiter nil = ⊤`). The progress is carried in the specification, `rgps r g q`, with
  `rgSpec r g ⨾ atom g r ⨾ rgSpec r g` in place of `rgSpec r g`, by sequential composition
  rather than weak conjunction with a stepping command, as weak conjunction does not
  distribute over `⨾`. Infinitely many such iterations are infinitely many atoms
  (`infiter_le_of_pos`, from `infiter_decomp` and leapfrogging), so stay within the rely and
  guarantee; the invariant bounds the infinite part of the loop's matrix iteration
  (`Comp.infiter_body_div_le_inv`), and `Comp.loop` meets the specification
  (`Comp.RGPTriple.loop`). Lean's `while` is some fixed point of its unfolding and `Comp.loop`
  the greatest, so the rule carries over (`Comp.forIn_loop_le`, `Comp.RGPTriple.while_`).
  A padded step is stepping (`pstep_le_rgps`), and total triples are partial ones
  (`RGPTriple.of_rgTriple`). `RGAlgebraTest/Polling.lean`: spinning until a flag is set, and a
  handshake whose acknowledgement relies on the flag staying set. Reads are tests, with no
  environment steps of their own, so a polling loop pauses (a stuttering step) to let the
  environment act; a loop of bare reads is Zeno.
- ~~Partial correctness in `rg_vcgen`~~: done in `RGAlgebra.SpecFamily` and
  `RGAlgebra.PartialWp`. Partial correctness is a different set of specifications, not a
  different engine: the backward rules are stated once for a family of relational
  specifications with the laws they need (`RGFamily`: monotone, composing by `⨾`, `rgt` below
  it, a padded step below it, trading, asserting where it ends), with `rgt` and `rgp` as
  instances. A member carries a flag, that it takes a step, so the stepping specifications
  `rgps` are the flagged members of the partial family; backwards, a step clears the flag and
  what does not step passes it back, and the branches of a conditional join theirs. A `while`
  loop that need not exit is given its partial specification without a variant
  (`RGFamily.le_wp_while_partial`): one iteration followed by the rest meets it, which is sound
  for the runs that exit, and every iteration that continues steps, so the runs that never exit
  stay within the rely and guarantee (`Comp.loop_le_of_steps`). An iteration that may continue
  without a step leaves the condition `False`, named `progress`. The tactic reads the family off
  the goal (`rgt`/`RGTriple` or `rgp`/`RGPTriple`). Next: progress, which may not need the
  library yet: termination is total correctness, infinitely
  many steps is what the stepping specifications give, and a bound on the steps or time left is
  a safety property once a clock or deadline is part of the state. Progress under a fair
  environment would need fairness (Hayes and Meinicke's `fair` command, by weak conjunction)
  and leads-to rules about `iter` and `infiter`.

- ~~Partial correctness in `rg_vcgen`~~: done in `RGAlgebra.FamilyTriple`, `SepRG.SLFamily`
  and `SepRG.SLWp`. The one-state triples are those of any family (`Comp.FTriple`), total and
  partial triples by definition; a separation-logic specification of a family is a family of
  its triples over frames, and a total triple is one of every family (`FTriple.of_rgTriple`), so
  a partial program calls totally specified ones. The step a loop asks of each iteration that continues is a flag on the
  triple, that a step was taken before (`Comp.FTripleS`), computed backwards as in `rg_vcgen`:
  a write steps, what does not step owes what is asked of it, and bind asks the first part for
  the step the rest owes. A partial `while` loop then needs only an invariant and its exit
  (`PWhileInv`), and its rule is `RGPTriple.while_` (`wp_while_partial`): the Collatz loop on a
  cell, with no variant (`SepRGTest/PartialSL.lean`). A partial call in a relational
  proof (`rg_spec_bridge`) is not yet used.
- ~~Partial threads in parallel~~: parallel composition is a law of the family (`RGFamily.par_le`).
  For partial specifications it needs no synchronisation assumption: weak conjunction
  exchanges with `∥`, the rely-guarantee parts compose by `rgSpec_par` and the postconditions by
  `par_pspec_pspec` (`rgp_par_rgp_le`). The one-state rule and the invariant rule are stated
  for any family (`Comp.FTriple.par`, `Comp.FTriple.inv`), so the separation-logic rule is too
  (`fTriple_par_sep`, of which `rgTriple_par_sep` is the total case). `rg_vcgen` takes threads by
  registered specifications of the goal's family (`RGFamily.le_wp_par_fam`, two waiters in
  `RGAlgebraTest/Polling.lean`), and `rg_vcgen` by partial separation-logic ones (two Collatz
  runs on separate cells). Footprints and idempotence now see through existentials
  (`footprint_iSup`, `idem_iSup`).
- ~~Steps in parallel~~: a thread that steps makes the composition step
  (`rgStep_par_rgSpec`, in `RGAlgebra.PartialWp`): unfolded, the stepping thread starts with a
  step or aborts, and against the other thread's first move each pair is a step within the
  guarantee or one outside the rely, by the cases of `rgSpec_par`. So the family's parallel law
  carries the flags (`RGFamily.par_le`: the composition steps if either thread does), as does
  its rely-guarantee weakening (`rgStep_mono_rg`). `rg_vcgen` clears the flag at a `par` whose
  threads' registered specifications step (`RGFamily.le_wp_par_step`; `waitPar` in
  `RGAlgebraTest/Polling.lean`, which pauses only inside a `par`). In `rg_vcgen`, by
  separation-logic specifications that say the program steps (families of `Comp.FTripleS`, with
  the results on which it does): a call of one owes no step there, and threads in parallel step
  where either does (`fTripleS_par_sep`; `bumpWhile` in `SepRGTest/PartialSL.lean`). The frame invariant
  of the parallel rule needed trading for stepping members (`rgps_trading`), from
  `rgStep ≤ rgStep ⋒ pspec (relRTC (r ∪ g))`: each part of a stepping run relates by rely and
  guarantee steps, and that relation is transitive. So the family's trading law, too, carries
  flags.

- ~~A spatial test under interference~~: the 6502 zero-page clearing loop (`STA $00,X; INX;
  BNE`, as in Pinobatch's NROM template), lifted to a `repeat` loop over registers, the zero
  page, page one and a device register, by `rg_vcgen` (`SepRGTest/ClearZp.lean`). The
  invariant owns the zero page and the registers it uses, indexed by the rounds left; the device
  register is in no assertion, only in the rely, which fixes the processor's cells, so their
  points-to are stable. The library's extension points were enough: which cells the device
  fixes is three `sl_fixes` rules, and that the processor leaves the device alone one `rg_side`
  rule. Reads, writes, frames and stability closed automatically; what is left is arithmetic and
  the bounds the existentials are at, given by hand. A caller owning page one calls it by its
  specification, page one the frame. Two fixes to `rg_vcgen` came out of it: a bound annotation
  that also elaborates as a partial one no longer stops the loop rule, and a fact about a value
  not yet found is no longer closed by unification, which had found a wrong one. The device is
  also a thread owning its register, and runs in parallel with the loop (`system_sl`), once the
  loop's guarantee is its moves of the index and the zero page; `rg_vcgen` now shows that a
  guarantee made of several cells' moves keeps within the footprint (`sl_moves`), and finds a
  footprint asked for as a function of a specification's parameter (`footprint_of_eq`). Read-to-clear
  registers, shared between the processor and a device, are not tested: they would need the
  processor to own part of a cell the device also changes.

- ~~Splitting a structure along a lens~~: done in `SepAlg.LensSplit` and `SepRG.SLSplit`. A
  structure owned through `l` splits into a part, through `lensComp l m`, and the rest outside
  it, `l ↦ v = (l∘m ↦ m.get v) ∗ rest l m v` (`pt_split`); putting any part back gives the whole
  with it (`pt_join`), so the rest is a wand from part to whole (`rest_le_wand`). The rest is a
  resource: its point sets the focus outside the part, its basis is generated by the updates of
  the focus commuting with the part's, and the two bases generate the whole's, since anything
  commuting with both commutes with every setter of the focus. `rg_vcgen` splits when a part is
  asked for and joins when the whole is (`le_of_split`, `le_of_join`); the clear_zp loop storing
  one byte at a time has the same proof as storing the page. The rest remembers the parts taken
  out, as one lens onto them all (`prodLens`, for independent parts), and splits again along a
  part independent of them (`rest_split`, `rest_join`): the setters resetting everything outside
  the parts generate every update commuting with them (`commute_of_restSet`). So several parts
  are held at once with nothing registered, only independence of parts to show (`sl_indep`;
  for array elements, `i ≠ j`); swapping two array elements goes through
  (`SepRGTest/Arrays.lean`). Where a part has a complement, independent of it and with it
  determining the structure, the rest is a points-to on the complement
  (`rest_eq_pt_of_compl`), so an array is its slice over `I` beside its slice over `Iᶜ`
  (`sliceLens`, `pt_split_slice`). Separating conjunction over a finite set of elements is a
  theorem about slices: `∏ i ∈ s, (l∘funLens i ↦ v i) = (l∘slice s ↦ v)` (`sep_cells_eq_slice`,
  by induction, from `pt_eq_mul_of_factor`: a lens whose setters factor through two independent
  lenses, each updating only through it, is owned by owning both), so an array is its elements
  over `s` beside the slice over the rest (`pt_eq_cells_sep_slice`). Assertions are a
  commutative monoid, so this is `Finset.prod`.

## 10. Sharing without fractions

RGSep and similar logics use fractional permissions for shared reading, and recombine the
fractions to regain write access. Two alternatives have been considered here:

- *Native shares.* Transport to a state where each address is stored as many copies, kept equal
  by an invariant. A share is ownership of a subset of the copies (a lens cell, so precise),
  reading uses any copy owned, writing needs all of them, and the result projects back to the
  diagonal. Not formalised.
- *Static, scoped permissions.* Formalised in `SepRG/Sharing.lean`, described below.

**Static, scoped permissions.** As in rely-guarantee reasoning, permissions are a static
parameter of a specification scoped over a command. Ownership flows by composing scopes, not by
splitting and rejoining fractions. Values are kept out of it, in tests and triples.

- `perm x`: the rely-guarantee specification of `x`'s permissions alone, with no precondition.
  With states included, sequential composition fails: after a write, the precondition of the
  next phase need not hold.
- *Permission order* `PermLe y x`: `y`'s basis is contained in `x`'s, and `y`'s states contain
  `x`'s. Both `perm` and `rspec` are monotone in it. A smaller basis gives a smaller guarantee
  and, through a larger commutant, a larger rely.
- The *reader* of a lens cell has point the identity, and a basis generated by the tests on the
  focus:
  - it never changes the focus (`guar_reader`), and relies on nobody else changing it
    (`rely_reader`);
  - it is compatible with itself and duplicable;
  - it lies below points-to.
- *Recombination at the boundary*, `readers_le_writer`:

      perm read ∥ perm read  ≤  perm (read ∗ read)  =  perm read  ≤  perm (x ↦ v)

  The same holds with states, `readers_le_writer_spec`.
- *Ownership through phases*, `write_share_write`:

      perm x ⨾ (perm read ∥ perm read) ⨾ perm x  ≤  perm x

  This uses `rgSpec_seq` (`rgSpec r g ⨾ rgSpec r g ≤ rgSpec r g`) and the monotonicity
  lemmas added to `RGAlgebra/Sync.lean`.

**Limits.**

- Only fork/join-shaped flow. Handing a permission between running threads, through a lock or a
  channel, needs dynamic ownership: native shares, or FCSL-style protocols.
- Counting contributions (FCSL's counter, where the final value is the sum of what each thread
  added) needs auxiliary state. Commutation does let concurrent increments coexist without it,
  since a resource generated by increments is self-compatible.
- Locks and other non-commuting shared protocols need a cooperative rely (FCSL's transposed
  guarantee), not the commutant.

## 11. How SL interacts with the program algebra

SL is meant as a sublanguage for the sharing disciplines it expresses simply, with
rely-guarantee doing the rest. The interface, all without extra axioms:

- *Degradation to tests.*
  - SL assertions embed into tests: monotonically, preserving joins, with `emp` going to `nil`.
  - `∗` goes to conjunction laxly, and exactly for independent cells.
  - SL triples are Hoare triples on embedded tests.
  - `pull` lifts state predicates back into SL.
  - Wands and septraction have no test counterpart; they stay inside SL.
- *Resources as specifications.*
  - `⟦y⟧ ∥ ⟦z⟧ ≤ ⟦y ∗ z⟧` (lax morphism).
  - `skip ≤ ⟦emp⟧ = guar(id)`.
  - The permission order maps to refinement.
  - `rgSpec` is closed under `⨾`.
  - SL assertions are stable under the derived rely.
- *Parallel introduction*, `par_intro` and `perm_par_intro`:
  `(⟦y⟧ ⋒ c) ∥ (⟦z⟧ ⋒ d) ≤ ⟦y ∗ z⟧ ⋒ (c ∥ d)`, from `par_conj_exchange`.
- *Exchange, for a fixed split*, `exchange_split` and `perm_phases`:
  `(F y ∥ G z) ⨾ (H y ∥ K z) ≤ ((F ⨾ H) ∗ (G ⨾ K)) (y ∗ z)`, from `seq_par_exchange`. The
  unrestricted `(F ∗ G) ⨾ (H ∗ K) ≤ (F ⨾ H) ∗ (G ⨾ K)` fails in general. Its left side also
  re-splits the resource between phases, which is ownership transfer at the boundary. It holds
  when splits are unique, so precision matters again.

**Reduction was considered and set aside.** Commutation of compatible steps would suggest
`c ∥ d ≤ c ⨾ d` for confined, compatible commands. In a trace algebra this fails, because
`c ∥ d` has observable intermediate states that `c ⨾ d` does not, even when the step relations
commute. It holds only in two narrow cases:

- after the end-to-end abstraction, at the boundary of a closed program;
- in a model quotiented by swapping independent steps.

The quotient would need a guarded axiom, because in the synchronous algebra a parallel partner
observes each step through its environment step (`π r ∥ ε e = π (r ∩ e)`). Compatibility is
exactly the guard, but the law is narrow, so it is not pursued. Only `c ⨾ d ≤ c ∥ d` (given
idling) holds in general.

One-sided commutation, as in Lipton's movers, remains a possible direction. Locks are movers,
and an asymmetric "moves right of" relation gives a concept lattice instead of closed sets.

## 12. Liberation

**Superseded (December 2026).** Liberation is now Meinicke and Hayes's axioms in the algebra
(`RGAlgebra.Liberation`), with the runs model as an instance computed by septraction over spans,
and local variable blocks in `RGAlgebra.LocalVar`; see `rg-algebra/docs/Liberation.md`. The
files below moved to the archive libraries (`SepAlgArchive`, `SepRGArchive`,
`RGAlgebraArchive`), where they still compile.

Meinicke and Hayes (*Handling localisation in rely/guarantee concurrency: an algebraic
approach*) axiomatise liberation `E_x`, which makes `x` arbitrary in every state of a run, and
use it for local variables: `local x · c = E_x(demand id(x) ∩ c) ∩ guar id(x)`. On relations
it is `E_x Q = H ; Q ; H`, with `H` changing `x` arbitrarily and nothing else. Its universal
dual `A_x = ¬E_x¬` liberates relies: `E_x(rely r) = rely(A_x r)`.

**Formalised, for one step** (`SepAlg/Liberation.lean`, relational resources, one lens cell).

- A step `Q` is `stepA Q`: the downward closure of `(Q, UNIV)`, permission to do anything with
  behaviour within `Q`.
- `lib x R = ownNE x ∗ (ownNE x -⊛ R)`, removing a non-empty focus-part and putting back an
  arbitrary one, computes liberation: `⋃ points (lib x (stepA Q)) = H ; Q ; H`
  (`lib_points`). Correlated steps such as `q := p` are covered by their product pieces
  `(p = v)? × (q := v)`.
- The focus-part must be non-empty. The empty relation is in every basis and absorbs
  composition, so with it every remainder qualifies vacuously.
- `ownNE x` is precise (`ownNE_precise`), so `lib` is idempotent by cancellation and reverse
  modus ponens (`lib_lib`), and normal (`lib_bot`). The closure form `P ❀∗ (P -⊛ ·)` is not
  needed, and does not work here: on full resources, correlated points have no split, so
  coimplication holds of them vacuously.
- The wand form `ownNE x ∗ (ownNE x -∗ ·)` computes the universal dual (`all_points`).
- The basis of a lens cell and its commutant generate every relation (`basis_mul_polar`).

**Two readings of ownership.**

- *Mover* (`⟦·⟧` of `SepRG.Interference`): a resource's steps change only its own part; its
  rely says no-one else changes it. This is forced by asking commuting resources to compose
  under `∥`, and gives the rely-guarantee parallel rule. But each step then has one author,
  so `∥` can never produce a step that changes two resources' parts at once. Liberation needs
  exactly such steps.
- *Constrainer* (`SepRG/Constrainer.lean`): a resource constrains only its own part of each
  step and leaves the rest free, `cyl r = point r ; ⋃ basis′`. Resources combine by weak
  conjunction, both taking every step. Joint steps are the intersection of what each part
  says.

**Formalised, for the focus and the rest.**

- One step: `cyl (y ∗ z) ≤ cyl y ⊓ cyl z` in general, with equality for the focus and the
  rest (`cyl_inf_le`); and liberation is septraction alone, `⋃ cyl (ownNE x -⊛ stepA Q) =
  H ; Q ; H` (`lib_cyl`).
- Runs: weak conjunction of constrainer specifications is the specification of the merge
  whenever relies, step commitments and end-to-end relations intersect to the merge's
  (`wconj_cspec`); for the focus and the rest they do (`cspec_mul`).
- The local variable law: liberating the merge, with the environment demanded to leave the
  focus alone, refines the rest-owner, exactly when the focus is unconstrained (`local_le`,
  `local_eq`). Without the demand it fails, since liberating a rely uses the universal dual.
- Interleaving is a special case: `par (bspec y) (bspec r)` meets the weak conjunction
  (`par_le_wconj`).

**Liberation from `∥`, in the trace model** (`SepRGArchive/ParLiberation.lean`). The abstract
`E c = P ∥ L c` (`RGAlgebraArchive/ParLiberation.lean`) needs `L` left adjoint to `P ∥ ·` and
cancellation. On all commands the adjoint does not exist (`par_not_inf`): a step of `P`'s kind
could be either side's. Relative to remainders (saturated, never taking `P`'s steps) it does
(`L_subset_iff`), and threads that can idle cancel (`cancel`), so the abstract file now asks
for a relative adjunction (`RelAdj`). But the result only forgets authorship of `P`-steps and
keeps all states (`libE_eq`, `libE_states`): in the interleaving model `∥` relabels steps and
cannot liberate state, the run-level form of the mover reading's limitation.

With remainders blind to the focus (`SepRGArchive/CylLiberation.lean`: closed under havocking it
state by state, stuttering, and changing who took a focus-only step), the degeneracy goes.
Remainders are the fixed points of `P ∥ ·` (`par_rem`), `L` is closure and a relative
adjoint, single pieces cancel (`piece_precise`), the piece law holds (`libE_pieces`,
`libE_guarded`), and `P ∥ L c` contains `libT c` (`libT_subset_libE`). Blindness to
authorship of idle steps replaces an earlier positivity condition, so pieces need no
footprint labels.

**Open.**

- Using the raw rest-pieces rather than their closure: `piece A ∥ L y ⊆ L (piece A ∥ y)`.
- `RelAdj` and `libE_pieces` in a model of the full algebra. `SepRGArchive/ParLiberation.lean` works in the
  finite-trace model of `SepRG.Interference`, which has no `nil`; runs (`Obs`, §9) are now a
  model of every class, so the construction can be redone there and instantiated directly.
- Two independent cells in a larger state (needs relational independence of lenses), and so
  `E_x E_y = E_y E_x` and C3 over runs.
- Weak conjunction on arbitrary commands with explicit aborts, rather than only on
  assumption–commitment specifications.
- The relation between the readings over runs in general: is the constrainer reading the mover
  reading with everything unowned liberated?
- The `⨾` law `E_x(c ; E_x^first d) = E_x c ; E_x d` from the constrainer reading.
- Sections 3 and 4: `lib = (P_K ∗ -) ∘ (P_K -⊛ -)` is pullback after image, and vacuous
  extension (the havoc resource) is the neutral element of a domain; the constrainer reading
  is the domain-free side of an information or valuation algebra.

## 13. Probabilistic models

Not a priority for a general-purpose tool, but relevant to cryptographic protocols. The algebra
looks modular enough that probability weakens particular laws rather than the whole structure.

- **Tests need not be Boolean.** `SeqTests C P` takes any complete Boolean algebra; weighted
  tests `α → [0,1]` with `¬p = 1 - p` form a complete lattice that is not Boolean. The laws
  using the complement weaken: `τ p ⊔ τ ¬p = nil` to `≤`, and `τ p ⨾ τ ¬p = magic` fails. They
  are what the if and while rules use; `rg_vcgen` mostly avoids them, since a Lean `if` is split
  on a Lean proposition and a read sums over a partition of states.
- **Steps can stay relational.** A relational step guarded by a weighted test, `τ p ⨾ π r`, is a
  step taken with weight `p s`. For Boolean tests `τ p ⨾ c ⊔ τ ¬p ⨾ d` is both a choice and a
  sum, the branches being disjoint; weighted tests separate them: `⊔` stays nondeterministic
  choice, and probabilistic choice is `τ p ⨾ c + τ (1 - p) ⨾ d` for a sum `+` on commands that
  is not `⊔`.
- **Weak distribution.** With nondeterminism and probability together (convex sets of
  distributions), `⨾` distributes over choice on the left only: `sSup_seq` survives, and
  `seq_sSup` weakens to `c ⨾ (d ⊔ e) ≥ c ⨾ d ⊔ c ⨾ e`, the choice after a coin being able to
  depend on its outcome (McIver and Weber's probabilistic Kleene algebra; McIver, Rabehaja and
  Struth's probabilistic concurrent Kleene algebra and rely-guarantee calculus). So it is not a
  quantale. `par_sSup` and `conj_sSup` probably weaken likewise, and convex sets are not a
  distributive lattice, against `SeqAlgebra extends CompletelyDistribLattice`.
- **Weakest preconditions survive.** `Comp.wp` is the residual of `· ⨾ d`, which exists because
  `⨾` preserves joins on the left (`sSup_seq`), and bind only takes joins on the left of `⨾`. So
  `rg_vcgen`'s backward structure should carry over; its leaf rules and the language of its
  conditions (inequalities of expectations, rather than inclusions of relations) would change.
- **Observations.** Downsets are presheaves valued in `Bool`, and span convolution is Day
  convolution, which generalises to presheaves. Quantale-valued downsets (Dongol, Hayes and
  Struth's convolution algebras) keep the lattice but give best-case weights. Probabilities need
  sums: a weighting of finite observations in which a prefix weighs what its one-step extensions
  and stopping there weigh together, a measure on runs by Kolmogorov extension. Sequential
  composition then sums over the intermediate state, a convolution semiring rather than a
  lattice; nondeterminism returns through convex sets, and weak distribution with it.

**Open.** Which of the derived laws use `seq_sSup`, `par_sSup`, `conj_sSup`, lattice
distributivity or the test complement (`seq_sup_right` alone is used in about 15 files), and so
which rely-guarantee results hold in a probabilistic model.

## 14. Compatibility with Lean's `vcgen`

Programs under a rely can be handed to Lean's own `vcgen` (`RGAlgebra/StdWP.lean`, a prototype;
`RGAlgebraTest/StdWP.lean` proves S5's examples with it and `grind`). `RGProg C r g` is `Comp`
with the rely and guarantee in its type, interpreted in `Std.WP` with assertions relating the
initial state to the current one. A relation stands for the join of its pairs' specifications,
so the empty relation is magic rather than `rgt r g ∅` (which keeps the runs on which the
environment acts forever); with that, `pure` and `bind` are sound for all result types, and Lean
lifts the interpretation through `StateT`, `ExceptT`, `ReaderT` and `OptionT` itself.

The predicate transformer does no rely-guarantee reasoning: the rely and guarantee are fixed by
the program's type, the weakest precondition is computed in the algebra and read off as a
relation, and the primitives' triples are `rg_vcgen`'s rules restated, with their rely and
guarantee conditions as hypotheses. Parallel composition is one more primitive, whose rule takes
each thread's triple; `vcgen` computes backwards, so the threads' postconditions are annotated
in the program (`parWith`), as loop invariants are.

The tool is better built on the algebra: what is not a weakest precondition does not pass
through a predicate transformer (weak conjunction, refinement between programs, liberation,
data refinement), and `rg_vcgen` finds threads' specifications rather than asking for them. The
compatibility is worth keeping, since `vcgen` is more mature: its library of specifications, its
invariant suggestions and its `grind` integration apply to sequential parts as they are.

`while` and `repeat` loops written at `RGProg` are the loops of programs, and `vcgen` takes them
by Lean's own rule for loops restated for them (`RGProg.forIn_loop_spec`): an invariant with the
loop's exit flag and a measure each iteration decreases, on the shared state if the rely does not
increase it (`RGAlgebraTest/StdWP.lean`, a countdown beside an environment that lowers the
counter).

Under `StateT`, `ReaderT`, `ExceptT` and `OptionT` over a monad with a greatest loop
(`RGAlgebra.GreatestLoop`, which programs have), stacked or not, `while` is the greatest loop,
whose `run`s are the loop of programs carrying what the transformers add, and `rg_vcgen` takes it
annotated over that. Code written for any monad has Lean's own loop, some solution of its
unfolding chosen without saying which; it is below the greatest
(`GreatestLoop.leanLoop_le_gloop`), so `rg_vcgen` proves the greatest in its place, and over
`RGProg` it unfolds (`RGProg.instMonadTail`), so `vcgen` takes it by Lean's own rule
(`RGAlgebraTest/VCGen.lean`, `RGAlgebraTest/StdWP.lean`).

**Open.** `Comp.spec` leaves, and dropping the `∥` rule's side condition that its postcondition
relates something.

## 15. Contracts and nondeterminism inside programs

Done, in `RGAlgebra.Contracts`: Dafny's statements as commands of programs, with rules for
`rg_vcgen` for any family of specifications. `Comp.assertion p` aborts outside `p` (the
algebra's `assert`), so proving a program against a specification that does not abort proves
the assertion where it stands (`RGFamily.le_wp_assertion`); `Comp.assume p` is a test
(`le_wp_assume`); `Comp.choice` and `Comp.nondet` need every branch (`le_wp_choice`,
`le_wp_nondet`). `Comp.pick P` (`var k :| P k`) asserts that a value exists and chooses any;
`Comp.method pre post body` asserts `pre` on entry and `post`, relating to the entry state read
at the start (Dafny's `old`), on exit; `Comp.contract r g pre post` is the specification
statement as a program, `assert pre` then `rgt r g post`, which code refines and a program may
use in place of code (`RGAlgebraTest/Contracts.lean`, the showcase's S5). Modular use of a
method's contract at call sites goes through the contract as a program and monotonicity of
`bind`, not through `@[rg_spec]`, whose specifications are `m ≤ Comp.spec P`; registering
`m ≤ Comp.contract …` directly is open.

## 16. Limits stated in the showcase

The showcase's README lists what its examples stop short of. Those not covered above:

- **Separation-logic specifications from hypotheses.** Done: the separation-logic engine takes a
  program's specification from a hypothesis of the goal before the registered lemmas, its
  premises before the frame asserted as pure facts (`SepRG.SLWp.specFamily?`,
  `fTripleS_pure_imp`, `SepRGTest/LocalSpecs.lean`); a `match` on a call's result splits there
  and in the entailment; and an assertion defined as an existential is opened before witnesses
  are chosen. S9's rule is stated in separation logic and proved by `rg_vcgen`
  (`runFrom_sl`). Its knot still uses the rule over sets of states. **First target:** the knot's
  two bodies checked against `runFrom_sl`, with the hot-swapping rely as a frame-keeping
  environment.
- **Data refinement and separation logic.** Done for the simulation (`SepRG.SLCoupling`): a
  coupling is an assertion on the joint state, pairs of the user's cells coupled through a
  function (`cell`), and a simulation asked beside every frame (`LocalSim`) frames
  (`LocalSim.frame`) and splits by ownership (`LocalSim.sep`); with the observable parts a pair
  coupled by equality (`obsAgree`), the side conditions about them come from the coupling's
  shape, and `dr_vcgen sim` takes it (the showcase's S15). What is still relational: coupled
  refinement of the programs themselves (`CoupledRefS`), whose frame and parallel rules
  (`keep`, `par_pieces`) split states as products. **First target:** `CoupledRefS.par` for
  threads on separate pairs of cells, the pieces footprints rather than components, with steps
  of shared cells under a rely's stable frames (`frameRely`).
- **Assertions inside a data-refined block.** Blocks take their environment as a relation
  (`RGAlgebra.DataReifEnv`), and an assertion the code before it establishes, under the rely of
  the block's environment, is erased from the block (`blockE_erase_assert`): inside the block
  the environment keeps to its relation, so the rely constrains nothing there
  (`rely_conj_envOf`), and padded code closed under the rely keeps its instructions' Hoare
  triples between stable guards (`rely_conj_rawPadded_htriple`). This is the NES experiment's
  discharge of its palette domains, made general; weak conjunction with the environment need not
  split over `⨾`. What is left is `CoupledRef` at the block: a block whose body is refined
  thread by thread implementing the abstract block. **First target:** `ImplementsE` from a
  `CoupledRef` of the bodies, the initial states coupled and each environment step of the
  concrete block matched by one of the abstract block keeping the coupling.
- **Calls from a phase.** A step keeps to the guarantee from the states it can be taken in
  (Jones's rule, `RGFamily.le_wp_pstep_guarded`), and a call whose specification's rely and
  guarantee fit the caller's only from some states is made from a *phase*: a set they keep, a
  hypothesis `Stable S T` or a lemma registered `@[rg_phase]`. `rg_vcgen` then asks the state in
  the phase before the call and the fit on steps from there, and knows the call ends in it
  (`RGFamily.le_wp_spec_rgp_phase`; for separation-logic specifications,
  `SepRG.le_wp_of_frames_const_phase`). The showcase's S10 proves its separation-logic thread so,
  in one call, the critical section by its specification: concurrent separation logic's rule for
  a critical section, applied by the tactic. A lock library is not planned: S10 and S11 show how
  locks are built. What is left: phases for separation-logic specifications whose rely keeps the
  frame (`frameRely`); the backward engine for assertions (`wp_call`), which still asks a
  callee's rely and guarantee to fit from every state; and registered phases with parameters the
  callee's steps do not fix (S10 gives `held_stable w` as a hypothesis). **First target:** the
  phase rule in `wp_call`, the phase an assertion beside the frame.
- **Stuttering and mumbling.** The model's traces are compared step for step, not closed under
  stuttering or mumbling as Brookes's transition traces are (`docs/DataRefinement.md` in
  `rg-algebra`). Stuttering is handled by padding and equality under a rely (`RelyClose`), and
  mumbling is a choice made in the abstract program (`step r ⨾ step s ⊔ step (r ∘ s)`). How
  often mumbling is needed in practice is unexplored. Closing every specification under it
  would be unusual for concurrency, since a specification could then run the whole program as
  one step. **First target:** an abstract program that offers merged steps where a coupled
  refinement needs them, and a combinator that offers them for a whole program.
- **Pulling joins out of commands.** The entailment tactics run on commands
  (`SepRG.CommandTactics`, the showcase's S2), apart from the distribution of joins on the
  left. `sep_pull` and `sep_auto` distribute only the separating conjunction over joins, with
  its own lemmas. On commands, `⨾` distributes over every join on the left
  (`seq_iSup_left`) and `∥`, `⋒` and `⨾` on the right over nonempty ones (`par_iSup`, …).
  **First target:** a simp set of distribution laws, extended by each library, so that one
  `pull` serves `∗`, `∥`, `⋒` and `⨾`, with `sep_pull` and `sep_auto` its separation-logic
  instances.
