# The interval [0,1] is the lattice of cyclic flats of a matroid

A Lean 4 proof, with a proof on paper, of one case of a question on infinite matroids.

A *circuit* of a matroid is a minimal dependent set. A *cyclic flat* is a flat that is a union of circuits. The cyclic flats of a matroid, ordered by inclusion, form a complete lattice. Which complete lattices arise in this way? S. H. Afzali Borujeni, A.-K. Elm, H.-F. Law and M. Müller ask it as Question 16 of their paper in the *Electronic Journal of Combinatorics* 33(2) (2026), #P2.16 ([doi:10.37236/14517](https://doi.org/10.37236/14517)). They report a conjecture of Nathan Bowler (private communication, 2016): the interval [0,1] does not arise.

**Theorem (ZFC).** There is a matroid on a countable set whose lattice of cyclic flats is isomorphic to the real interval [0,1].

So the conjecture is false. The question for all complete lattices stays open.

```lean
theorem exists_matroid_cyclicFlats_orderIso_Icc :
    ∃ (α : Type) (_ : Countable α) (M : Matroid α), Nonempty
      ({F : Set α // M.IsFlat F ∧ ∀ e ∈ F, ∃ C, M.IsCircuit C ∧ C ⊆ F ∧ e ∈ C} ≃o
        Set.Icc (0 : ℝ) 1)
```

This statement, in [`CyclicFlats/Check.lean`](CyclicFlats/Check.lean), uses only definitions of Mathlib. Mathlib's `Matroid` is the infinite matroid of Bruhn, Diestel, Kriesell, Pendavingh and Wollan, as in the paper.

## The proof in short

The ground set is countable, and each point has a position in [0,1). A set is small if its density tends to 0. A recursion of length continuum builds a family of sets, called pieces, on intervals with ends in [0,1]. Two properties matter: pieces that agree up to small sets are equal, and any two sets I ⊆ X can be compared with a finite chain of pieces from 0 to 1. A base is a set that follows such a chain up to small sets and has, in a suitable sense, the same size. The cyclic flats of the resulting matroid are the sets F_t of all points with position below t, for t in [0,1].

The proof on paper is in [`paper/cyclic-flats.pdf`](paper/cyclic-flats.pdf) (11 pages, [source](paper/cyclic-flats.tex)).

| File | Content | Section on paper |
|---|---|---|
| `Blocks`, `Split` | ground set, small sets, splitting | 1 |
| `Size` | size function, large and very deficient sets | 1, 2 |
| `Chains` | values along several pieces, interpolation | 5 |
| `Systems`, `Extend` | systems of pieces, the extension step | 3 |
| `Recursion` | the recursion | 4 |
| `Bases` | bases, exchange, a circuit and a cocircuit never meet in exactly one point | 6 |
| `Indep`, `Between` | independent sets, a base between I and X | 7 |
| `Final`, `Check` | the matroid, its circuits and its cyclic flats | 8, 9 |

The Lean proof is not a line-by-line copy of the paper. It uses an integer size function, lists of pieces where the paper uses whole tilings, and chains of indices where the paper uses runs. So Lean confirms the theorem, not each sentence of the text.

## Checking it

```
lake exe cache get
lake build
```

Lean 4.37.1 and Mathlib v4.37.1. The last step prints the axioms of the theorem.

| Check, on 27 December 2026 | Outcome |
|---|---|
| `lake build` with an empty build folder, Mathlib from its cache | no errors, 80 seconds, no `sorry` |
| `#print axioms` | `propext`, `Classical.choice`, `Quot.sound` |
| `leanchecker` on each file | no errors |
| [`nanoda`](https://github.com/ammkrn/nanoda_lib) 0.4.31, a checker independent of Lean, on the exported theorem | 20,415 declarations, no errors |
| [Prove2Me](https://prove2.me/theorems/5ebaa442-d07c-54ff-a917-f74a28797a54), the same proof in one file for Lean 4.33.1 | accepted |

## What is not known to us

We searched for an earlier answer on 27 December 2026 and found none in the sources we could read. One relevant paper, N. Bowler and M. Storm, *Cyclic flats of an infinite matroid*, is cited as submitted in Storm's thesis (West Virginia University, 2019). We did not find it, and do not know what it contains. If you know of an earlier proof, please open an issue.

## Credits

- The question: Afzali Borujeni, Elm, Law and Müller. The conjecture that led to this case: Nathan Bowler.
- The density ideal, the splitting of columns, the size function and the deletion argument come from OpenAI's Lean proof that self-dual uniform matroids exist on a countable set ([openai/math](https://github.com/openai/math), folder `InfiniteMatroid`, Apache 2.0). The Lean code here is written afresh.
- The transfinite scheme goes back to N. Bowler and S. Geschke, *Self-dual uniform matroids on infinite sets*, Proc. Amer. Math. Soc. 144 (2016).
- The proof, the text and the Lean code were written by Claude, an AI model of Anthropic, through Claude Code. Carlo Perassi chose the direction and approved each step. Two further Claude agents reviewed the proof on paper without seeing each other's report. No mathematician has reviewed it yet.

Licence: Apache 2.0.
