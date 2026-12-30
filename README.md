# A homogeneous metrizable space with a continuous selection for its nonempty closed subsets that is not orderable

For a space `X` let `F(X)` be the family of its nonempty closed subsets with the Vietoris topology. A
*continuous selection* for `F(X)` chooses from every nonempty closed set `S` a point of `S` that depends
continuously on `S`; `Sel[F(X)]` is the set of all continuous selections. Question 14 of V. Gutev and T.
Nogura, *Selection problems for hyperspaces* (Open Problems in Topology II, 2007, Chapter 17), is (text of
the authors' public draft):

> Does there exist a homogeneous metrizable space X such that Sel[F(X)] ≠ ∅, but X is not orderable?

A space is *homogeneous* if for any two points there is a homeomorphism of the space onto itself that maps
the first point to the second. It is *orderable* if its topology is the topology of a linear order.

**The answer is yes.**

**What is proved**

* **Theorem 1.** There is an infinite homogeneous completely metrizable space `H` with a base of clopen
  sets such that `F(H)` has a continuous selection, but `H` is not orderable. `H` has positive dimension,
  and it is not even homeomorphic to a subspace of an ordered space.
* **Theorem 2.** Let `X` be the space of our answer to Question 15 of the same chapter,
  [closed-set-selection-positive-dimension](https://github.com/m5991/closed-set-selection-positive-dimension):
  a completely metrizable space with a base of clopen sets and positive dimension such that `F(X)` has a
  continuous selection. Then `F(Z)` has a continuous selection for every nonempty closed subspace `Z` of
  the countable power `X^ω`.

New is Theorem 2 and its method. For the other parts of Theorem 1 there are published theorems (see
below). We prove them again, so that the Lean file is complete.

**How.** The points of `X` are sequences of countable ordinals. Let `Y` be the closed subspace of all
sequences in `X` in which the letter 0 is followed only by 0. The example is the countable power `H =
Y^ω`.

*The selection.* A continuous selection for `F(X)` does not directly give one for the power of `X`. So we
use a stronger property that is inherited by countable powers and by closed subspaces. A *cut* is a map
that replaces a nonempty set `S` by a nonempty part of `S`, namely the part in a clopen set `K`, where the
same `K` works for all sets near `S` in the Vietoris topology. A *selection scheme* is a sequence of cuts
such that every decreasing sequence of nonempty sets shrinks to a point if every cut is applied infinitely
often. A Hausdorff space with a base of clopen sets and a selection scheme has a continuous selection. The
space `X` has a selection scheme: one usually takes the points with the least letter at a certain place,
and in one case this choice is delayed until later letters are known. This also gives a new proof for `X`
itself.

*Homogeneous.* By a theorem of A. Dow and E. Pearl the countable power of every first countable Hausdorff
space with a base of clopen sets is homogeneous. So `X^ω` is an example, too. We use `Y` because its
isolated points are dense and it contains an infinite clopen set of isolated points. For such spaces the
homogeneity of the power is an older result of T. Terada with a short proof, and the Lean file contains a
proof of this kind.

*Not orderable.* This follows from the positive dimension by a known theorem: a subspace of an ordered
space that is totally disconnected has covering dimension zero (essentially H. Herrlich; S. Purisch). The
Lean file uses the following direct proof. Suppose that `Y^ω` is a subspace of an ordered space. Fix
points `q_n → q` in `Y`, `q_n ≠ q`. The points `(y, q_n, q, q, …)` converge to `(y, q, q, …)`. For every
fixed `n` the closure of these points does not meet the copy of `Y` that consists of the points `(y, q, q,
…)`, but together they cut this copy into small clopen pieces. So any two disjoint closed subsets of `Y`
would be separated by a clopen set. This is false, because `Y` contains a closed copy of a space like `X`.

## Files

* [`PROOF.md`](PROOF.md): the complete written proof. Only some facts about the space `X` are quoted from
  our earlier repository; the definition of `X` is repeated in section 2.
* [`HomogeneousSelection.lean`](HomogeneousSelection.lean): both theorems with complete proofs in Lean 4
  with Mathlib 4.36.0, including the quoted facts. The main statements are `SelectionPowers.question_14`
  (the question), `SelectionPowers.homogeneous_example` (Theorem 1), and `SelectionPowers.powers_of_space`
  and `SelectionPowers.hasSelection_of_closed_power` (Theorem 2). There is no `sorry` and no
  `native_decide`, and only the three standard axioms are used (`propext`, `Classical.choice`,
  `Quot.sound`).
* `check/run.sh`: compiles the file and checks it with Lean's own kernel and with nanoda, an independent
  kernel written in Rust. The output of one run is in `check/results.txt`.
* `check/definitions.py`: compares the three copied definitions with the current file of Formal
  Conjectures.

```
./check/run.sh                 # needs elan, git and about 7 GB of disk for the compiled Mathlib
python3 check/definitions.py
```

## What is assumed, and what was not checked

* The statement that answers the question (`question_14`) is completely in Lean. Only the words "positive
  dimension" are translated: in the Lean file they mean that there are two disjoint closed sets that no
  clopen set separates. For normal spaces this is the usual meaning of `dim > 0`.
* The theorems of Dow and Pearl, Terada, Herrlich and Purisch are quoted for orientation. The proofs do
  not use them.
* The question is quoted from the public draft of the book. We did not compare it with the printed page.
* We searched the surveys of the authors, zbMATH, arXiv and the public collections of machine-made proofs,
  including their issues and pull requests, on 30 December 2026. We found no earlier answer. This is not a
  proof that there is none.

## Earlier work used or compared

* The question: V. Gutev and T. Nogura (above). They explain there why it is natural: a homogeneous
  metrizable space with a continuous selection has a base of clopen sets (V. Gutev, *Approaching points by
  continuous selections*, J. Math. Soc. Japan 58 (2006), 1203–1210), and if it is also separable, then it
  is orderable. The public collection
  [topology-by-example](https://github.com/DRMacIver/topology-by-example) lists the question as
  TBE-OP-1204, still open there on 30 December 2026.
* The space `X` is a variant of a space of J. Kulesza, *An example in the dimension theory of metrizable
  spaces*, Topology Appl. 35 (1990), 109–120. The proof of positive dimension follows M. Levin, *A remark
  on Kulesza's example*, Proc. Amer. Math. Soc. 128 (2000), 623–624. The disjoint stationary sets are
  constructed with the matrix of S. Ulam, Fund. Math. 16 (1930), 140–150.
* Homogeneous powers: A. Dow, E. Pearl, *Homogeneity in powers of zero-dimensional first-countable
  spaces*, Proc. Amer. Math. Soc. 125 (1997), 2503–2510. For spaces with a dense set of isolated points
  there are earlier results: D. B. Motorov (compact spaces; Russian Math. Surveys 44:6 (1989), 190–191)
  and T. Terada, *Spaces whose all nonempty clopen subspaces are homeomorphic*, Yokohama Math. J. 40
  (1993), 87–93 (spaces that are not pseudocompact; this covers `Y`). A. Medini, *Products and
  h-homogeneity*, Topology Appl. 158 (2011), 2520–2527, proves this for all such spaces. We know the
  papers of Motorov and Terada only from Medini's paper.
* Ordered spaces: H. Herrlich, *Ordnungsfähigkeit total-diskontinuierlicher Räume*, Math. Ann. 159 (1965),
  77–80: a totally disconnected metrizable space is orderable if and only if its covering dimension is
  zero. S. Purisch, *The orderability and suborderability of metrizable spaces*, Trans. Amer. Math. Soc.
  226 (1977), 59–76, Proposition 2.3: a totally disconnected subspace of an ordered space has covering
  dimension zero. We quote both from V. Gutev's survey *Extension of hyperspace selections*,
  arXiv:2310.19085.
* A metrizable space with a continuous selection for `F(X)` is completely metrizable: J. van Mill, J.
  Pelant, R. Pol, *Selections that characterize topological completeness*, Fund. Math. 149 (1996),
  127–141.

## How this was made

AI agents (Claude, by Anthropic) found and wrote this proof, wrote the Lean file and wrote this text, on
30 December 2026. Two other AI agents that had not taken part checked it: one searched the written proof
for an error, the other compared the Lean statements and these texts with the question. They found no
error in the statement or the proof; their remarks on the wording and on earlier work are worked in. No
human mathematician has taken part yet. Corrections and references to earlier work are welcome.

## Licence

Apache License 2.0, see [LICENSE](LICENSE) and [NOTICE](NOTICE).
