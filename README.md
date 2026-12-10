# Lean Normal Forms

A Lean 4 formalization of normal forms for classical propositional logic.

The project defines literals and three negation-sensitive normal-form
representations:

- Negation normal form (NNF)
- Conjunctive normal form (CNF)
- Disjunctive normal form (DNF)

It converts general propositional formulas into these representations and
proves that the conversions preserve Boolean semantics.

## Normal-form representations

[`NormalForms/NormalForms.lean`](NormalForms/NormalForms.lean) defines:

| Type | Representation |
| --- | --- |
| `Lit α` | A positive or negated propositional atom |
| `CC α` | A conjunction clause: literals combined by conjunction |
| `DC α` | A disjunction clause: literals combined by disjunction |
| `NNF α` | A formula in which negation occurs only on atoms |
| `CNF α` | A conjunction of disjunction clauses |
| `DNF α` | A disjunction of conjunction clauses |

Normal forms can be reconstructed as ordinary formulas with `toFormula`.
The `Lit`, `CC`, `DC`, `NNF`, `CNF`, and `DNF` types also have readable
`ToString` instances.

## Converting a formula

Import the mutually recursive normal-form implementation:

```lean
import NormalForms.NormalForms
```

The main conversion functions are:

- `Formula.toNNF`
- `Formula.toCNF`
- `Formula.toDNF`

For example:

```lean
def example : Formula Nat :=
  var 0 ∧ (var 1 ∨ neg (var 2))

#eval example.toNNF
#eval example.toCNF
#eval example.toDNF
```

Each conversion can be reconstructed as a formula:

```lean
#eval example.toNNF.toFormula
#eval example.toCNF.toFormula
#eval example.toDNF.toFormula
```

## Conversion pipeline

The mutual implementation:

1. Eliminates implication and bi-implication.
2. Pushes negation through conjunction and disjunction.
3. Produces NNF, where every negation is applied directly to an atom.
4. Distributes disjunction over conjunction to produce CNF.
5. Distributes conjunction over disjunction to produce DNF.

Implication becomes `¬φ ∨ ψ`, and bi-implication becomes
`(¬φ ∨ ψ) ∧ (¬ψ ∨ φ)`.

The positive and negated conversion functions are mutually recursive:

- `Formula.toNNF` converts the formula itself.
- `Formula.toNNFNeg` converts a formula occurring under negation.

This mutual structure lets De Morgan transformations be applied directly while
constructing NNF.

## CNF and DNF

NNF can be distributed into either normal form:

- `NNF.toCNF` applies clause distribution and returns a conjunction of
  disjunction clauses.
- `NNF.toDNF` applies the corresponding distribution and returns a disjunction
  of conjunction clauses.

The CNF and DNF types have separate clause types and distribution functions,
which preserve the structure of the converted normal form.

## Alternative implementation

[`NormalForms/NAFormula/NormalForms_NAFormula.lean`](NormalForms/NAFormula/NormalForms_NAFormula.lean)
provides an alternative conversion route:

```text
Formula → NAFormula → NNF → CNF
                         ↘ DNF
```

This implementation uses `NAFormula` as an intermediate representation, while
the main implementation in
[`NormalForms/NormalForms.lean`](NormalForms/NormalForms.lean) converts directly
between formulas and NNF through mutually recursive functions.

Both implementations expose `toNNF`, `toCNF`, and `toDNF`, and both use the
same `Lit`, `CC`, `DC`, `CNF`, `DNF`, and `NNF` result types. Downstream code
should not mix the conversion implementations without a clear reason.

## Semantics

[`NormalForms/Semantics.lean`](NormalForms/Semantics.lean) defines
`Val α`, a function from propositional atoms to `Bool`. `Val.eval` evaluates
formulas under a valuation.

The semantics module also defines:

- `Sat Γ`: satisfiability of a set of formulas.
- `Γ ⊨ φ`: logical consequence.
- `Valid φ`: validity under every valuation.
- `φ ⟚ ψ`: logical equivalence.

## Soundness proofs

The normal-form conversions are not merely syntactic transformations.
Their semantic soundness is proved in
[`NormalForms/Equivalence.lean`](NormalForms/Equivalence.lean):

- NNF preserves the truth value of every formula.
- CNF preserves the truth value of every formula.
- DNF preserves the truth value of every formula.
- NNF, CNF, and DNF are logically equivalent to their source formulas.

The corresponding proofs for the `NAFormula` implementation are in
[`NormalForms/NAFormula/EquivalenceNAFormula.lean`](NormalForms/NAFormula/EquivalenceNAFormula.lean).

These proofs establish semantic equivalence, not syntactic equality.

## Experimental canonicalization

[`NormalForms/Canon_Functions.lean`](NormalForms/Canon_Functions.lean) is
currently incomplete and incorrect. It contains experiments for idempotence
reduction, commutativity sorting, and clause completion, but it should not yet
be used as a canonicalization implementation.

In particular:

- `idpotRed` is not a complete idempotence-based normal-form canonicalizer.
- `idcomRed` is not a validated canonical or canonicalizing commutative representation.
- `maxForm` and the clause-completion helpers are unfinished.
- No reliable uniqueness or correctness guarantee should currently be inferred
  from this module.

The normal-form conversions and their soundness proofs should be used instead.
The canonicalization module should be treated as work in progress and reviewed
before any of its functions are used in downstream code.

## Project structure

- [`NormalForms/Syntax.lean`](NormalForms/Syntax.lean): general formula syntax,
  variables, subformulas, complexity, and substitution.
- [`NormalForms/Semantics.lean`](NormalForms/Semantics.lean): valuations,
  evaluation, satisfaction, consequence, validity, and equivalence.
- [`NormalForms/NormalForms.lean`](NormalForms/NormalForms.lean): normal-form
  types and the mutually recursive conversion implementation.
- [`NormalForms/Equivalence.lean`](NormalForms/Equivalence.lean): soundness
  proofs for the mutual implementation.
- [`NormalForms/NAFormula/NormalForms_NAFormula.lean`](NormalForms/NAFormula/NormalForms_NAFormula.lean):
  intermediate-representation conversion implementation.
- [`NormalForms/NAFormula/EquivalenceNAFormula.lean`](NormalForms/NAFormula/EquivalenceNAFormula.lean):
  soundness proofs for the intermediate implementation.
- [`NormalForms/Canon_Functions.lean`](NormalForms/Canon_Functions.lean):
  unfinished and currently incorrect canonicalization experiments.
- [`Example.lean`](Example.lean): runnable normal-form conversion examples.

## Requirements

- Lean 4 `v4.29.0-rc4`
- mathlib4 `v4.29.0-rc4`
- Lake, normally included with Lean

The versions are pinned in [`lean-toolchain`](lean-toolchain) and
[`lakefile.toml`](lakefile.toml).

## Build

Retrieve dependencies:

```sh
lake exe cache get
```

Run the conversion examples:

```sh
lake env lean Example.lean
```

Compile the normal-form implementation and proof modules:

```sh
lake env lean NormalForms/NormalForms.lean
lake env lean NormalForms/Equivalence.lean
lake env lean NormalForms/NAFormula/NormalForms_NAFormula.lean
lake env lean NormalForms/NAFormula/EquivalenceNAFormula.lean
```

Do not rely on the build status of `NormalForms/Canon_Functions.lean` as
validation of canonicalization correctness.
