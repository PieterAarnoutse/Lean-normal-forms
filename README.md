# Lean Normal Forms

A Lean 4 formalization of normal forms for classical propositional logic.

The project defines literals and three negation-sensitive normal-form
representations:

- Negation normal form (NNF)
- Conjunctive normal form (CNF)
- Disjunctive normal form (DNF)

It converts general propositional formulas into these representations and
proves that the conversions preserve Boolean semantics.

See the [documentation](documentation.pdf) for definitions and design choices.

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

Import the library (the mutually recursive implementation and its proofs):

```lean
import NormalForms
```

The main conversion functions are:

- `Formula.toNNF`
- `Formula.toCNF`
- `Formula.toDNF`

For example:

```lean
open Formula

def sample : Formula Nat :=
  var 0 ∧ (var 1 ∨ neg (var 2))

#eval sample.toNNF
#eval sample.toCNF
#eval sample.toDNF
```

Each conversion can be reconstructed as a formula:

```lean
#eval sample.toNNF.toFormula
#eval sample.toCNF.toFormula
#eval sample.toDNF.toFormula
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

Both implementations expose `toNNF`, `toCNF`, and `toDNF`. Each declares its own
`Lit`, `CC`, `DC`, `CNF`, `DNF`, and `NNF` types under the same names, so the two
cannot be imported into the same file.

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
[`NormalForms/NAFormula/Equivalence_NAFormula.lean`](NormalForms/NAFormula/Equivalence_NAFormula.lean).

These proofs establish semantic equivalence, not syntactic equality.

## Project structure

```text
.
├── Example.lean          # runnable conversion examples
├── NormalForms.lean      # library root
├── documentation.tex     # documentation source (LuaLaTeX)
├── documentation.pdf     # compiled documentation
├── lakefile.toml         # Lake configuration, mathlib dependency
├── lean-toolchain        # pinned Lean version
└── NormalForms/
    ├── Syntax.lean       # formula syntax and basic operations
    ├── Semantics.lean    # valuations, consequence, equivalence
    ├── NormalForms.lean  # normal-form types and conversions
    ├── Equivalence.lean  # soundness proofs
    └── NAFormula/
        ├── NormalForms_NAFormula.lean  # conversions via NAFormula
        └── Equivalence_NAFormula.lean  # their soundness proofs
```

Experimental, unfinished and currently incorrect canonicalization functions
(`Canon_Functions.lean`) are kept on the
[`clause-type-approach`](https://github.com/PieterAarnoutse/Lean-normal-forms/tree/clause-type-approach)
branch.

## Requirements

- Lean 4 `v4.29.0-rc4`
- mathlib4 `v4.29.0-rc4`
- Lake, normally included with Lean

The versions are pinned in [`lean-toolchain`](lean-toolchain) and
[`lakefile.toml`](lakefile.toml).

## Build

```sh
lake exe cache get                # download prebuilt mathlib
lake build                        # main implementation and proofs
lake build NormalForms.NAFormula.Equivalence_NAFormula   # alternative implementation
lake env lean Example.lean        # run the examples
```