# Two Variables and Two-Dimensional Structures: Lean formalization

A Lean 4 formalization, with Mathlib, of the results of the paper

> Bartosz Jan Bednarczyk, Daumantas Kojelis, Krzysztof Szymański.
> *Two Variables and Two-Dimensional Structures.* STACS 2027.
> Full version: [arXiv:2610.20937](https://arxiv.org/abs/2610.20937).

It is archived on Lax as [lax-238815](https://laxarchive.org/lax-238815/), where
every definition and statement can be read next to the passage of the paper that
it formalizes.

## What is here

| Path | Content |
|---|---|
| `concepts/` | the definitions and the statements of the paper, one module per definition, lemma, theorem and claim (76 modules, 92 statements) |
| `proofs/` | the proofs (91 proofs of statements, with their helper lemmas) |
| `paper/` | the LaTeX sources of the full version; the comment lines `% lax begin <id>` and `% lax end` link its passages to the Lean modules |
| `manifest.yaml`, `abstract.md` | the description of the submission for Lax |

## What is proved

One known result is stated and left open: finite satisfiability of the
two-variable fragment with counting over a linear order and its successor is
decidable, for sentences without constants whose predicates have arity 1 or 2
(Charatonik and Witkowski, *Two-Variable Logic with Counting and a Linear Order*,
2016, Theorem 6.20). It is the statement
`Lax238815.CountingOrderSuccessor.counting_order_successor`.

Four statements, all in the two corollaries on counting, are proved relative to
it. The other 87 statements are proved outright, the four main theorems of the
paper among them. The proofs use no axioms beyond `propext`, `Classical.choice`
and `Quot.sound`.

The formalization builds on the Lax submission lax-434930, *Classical Complexity
Classes*.

Section 7 and Appendix C of the paper say how the formalization was produced and
how it relates to the text.

## Checking it

With the [Lax](https://laxarchive.org) command-line tool, from this folder:

```sh
lax build            # compiles both packages, inspects the statements, builds the paper
lax build --replay   # the same, and replays every proof in Lean's kernel
```

With Lean alone (version v4.33.0; the Mathlib revision is pinned in the two
`lakefile.toml` files):

```sh
cd proofs && lake build
```

## License

Apache License 2.0, see `LICENSE`.
