# Lean Normal Forms

A Lean 4 formalization of normal forms for classical propositional logic.

The project contains:

- Literals, negation normal form (NNF), conjunctive normal form (CNF),
  disjunctive normal form (DNF), conjunction clauses, and disjunction clauses.
- Conversions from propositional formulas to NNF, CNF, and DNF.
- Reconstruction of normal forms as ordinary propositional formulas.
- Boolean semantics for formulas and normal forms.
- Proofs that NNF, CNF, and DNF conversions preserve truth values.
- Idempotence reduction, commutativity sorting, and clause-completion helpers.

## Normal-form representations

Normal forms are implemented in
[`NormalForms/NormalForms.lean`](NormalForms/NormalForms.lean).
Their types are separate from the general propositional syntax:

| Type | Meaning |
| --- | --- |
| `Lit α` | A positive or negated atom |
| `CC α` | A conjunction clause, or list of literals |
| `DC α` | A disjunction clause, or list of literals |
| `NNF α` | Negations occur only directly before atoms |
| `CNF α` | A conjunction of disjunction clauses |
| `DNF α` | A disjunction of conjunction clauses |

Each representation provides `toFormula`, and each normal-form type is
coercible to `Formula α`:

```lean
example (n : NNF α) : Formula α := n
example (n : CNF α) : Formula α := n
example (n : DNF α) : Formula α := n
```

The representations also have `ToString` instances for readable output.

## Converting formulas

Import the normal-form module:

```lean
import NormalForms.NormalForms
```

The mutually recursive implementation exposes:

```lean
Formula.toNNF  (φ : Formula α) : NNF α
Formula.toCNF  (φ : Formula α) : CNF α
Formula.toDNF  (φ : Formula α) : DNF α
```

It also exposes `Formula.toNNFNeg`, which converts a formula from a context
where it is negated.

For example:

```lean
def phi : Formula Nat :=
  var 0 ∧ (var 1 ∨ neg (var 2))

#eval phi.toNNF
#eval phi.toCNF
#eval phi.toDNF
```

The conversion can also be reconstructed as an ordinary formula:

```lean
#eval phi.toNNF.toFormula
#eval phi.toCNF.toFormula
#eval phi.toDNF.toFormula
```

## Conversion pipeline

The mutually recursive implementation follows this pipeline:

1. Translate `imp` and `iff`.
2. Push negation through conjunction and disjunction.
3. Keep negation only on atoms to obtain NNF.
4. Distribute disjunction over conjunction to obtain CNF.
5. Distribute conjunction over disjunction to obtain DNF.

Implication is handled by

```text
φ → ψ  :=  ¬φ ∨ ψ
```

and bi-implication by

```text
φ ↔ ψ  :=  (¬φ ∨ ψ) ∧ (¬ψ ∨ φ)
```

The NNF implementation is mutual because conversion of a formula and conversion
of its negation interact:

```lean
mutual
  def toNNF : Formula α → NNF α
  def toNNFNeg : Formula α → NNF α
end
```

`NNF.toCNF` and `NNF.toDNF` then distribute the remaining operators into
clause structures.

## CNF and DNF distribution

CNF is represented as conjunctions of `DC` disjunction clauses.
Disjunction with a CNF expression uses clause distribution:

```lean
CNF.distributeClause dc cnf
CNF.distributeDisj left right
NNF.toCNF nnf
```

DNF is represented as disjunctions of `CC` conjunction clauses.
Conjunction with a DNF expression uses matching distribution:

```lean
DNF.distributeClause cc dnf
DNF.distributeConj left right
NNF.toDNF nnf
```

These operations preserve the Boolean meaning of the two constituent normal
forms.

## Alternative `NAFormula` implementation

[`NormalForms/NAFormula/NormalForms_NAFormula.lean`](NormalForms/NAFormula/NormalForms_NAFormula.lean)
provides a separate conversion route using an intermediate `NAFormula` type:

```text
Formula → NAFormula → NNF → CNF
                         ↘ DNF
```

It exposes the same public normal-form result types and conversion names:

```lean
Formula.toNAFormula
Formula.toNNF
Formula.toCNF
Formula.toDNF
```

The alternative implementation is useful for comparing conversion strategies.
Downstream code should use one implementation consistently rather than mixing
its values with those from `NormalForms.NormalForms`.

## Semantics

The Boolean semantics are defined in
[`NormalForms/Semantics.lean`](NormalForms/Semantics.lean).

`Val α` maps propositional atoms to `Bool`:

```lean
abbrev Val (α : Type u) := α → Bool
```

Evaluate a formula with:

```lean
Val.eval φ valuation
⟦φ, valuation⟧
```

The semantics module also defines satisfaction, logical consequence,
validity, and logical equivalence:

- `Sat Γ`
- `Γ ⊨ φ`
- `Valid φ`
- `φ ⟚ ψ`

## Soundness proofs

The normal-form conversions are proved semantically sound.

The mutual implementation is proved in
[`NormalForms/Equivalence.lean`](NormalForms/Equivalence.lean):

- NNF conversion preserves evaluation.
- CNF conversion preserves evaluation.
- DNF conversion preserves evaluation.
- Conversions preserve logical equivalence.

Typical proof shapes are:

```lean
theorem toNNF_sound (φ : Formula α) (v : Val α) :
    ⟦φ, v⟧ = ⟦φ.toNNF, v⟧

theorem CNF_eqv (φ : Formula α) :
    φ ⟚ φ.toCNF

theorem DNF_eqv (φ : Formula α) :
    φ ⟚ φ.toDNF
```

The intermediate implementation has matching proofs in
[`NormalForms/NAFormula/EquivalenceNAFormula.lean`](NormalForms/NAFormula/EquivalenceNAFormula.lean),
including `CNF_sound` and `DNF_sound`.

These proofs establish semantic equivalence. They do not claim that two
different normal-form trees are syntactically identical.

## Normalization helpers

[`NormalForms/Canon_Functions.lean`](NormalForms/Canon_Functions.lean)
provides helper operations for formula and normal-form representations:

```lean
Formula.idpotRed (Formula.toDNF phi)
Formula.idcomRed (Formula.toDNF phi)
Formula.maxForm (Formula.toDNF phi)
```

- `idpotRed` removes repeated adjacent terms.
- `idcomRed` combines idempotence and commutativity normalization.
- `maxForm` completes clauses over atoms found in the input.

For each helper, the implementation preserves the input type when an instance
is provided. These helpers are not currently documented as canonical
representations unless their stronger canonicality properties are proved.

## Project structure

- [`NormalForms/NormalForms.lean`](NormalForms/NormalForms.lean): mutually
  recursive NNF, CNF, and DNF representations and conversions.
- [`NormalForms/Syntax.lean`](NormalForms/Syntax.lean): formula syntax,
  complexity, variables, subformulas, and substitution.
- [`NormalForms/Semantics.lean`](NormalForms/Semantics.lean): valuations,
  Boolean evaluation, consequence, validity, and equivalence.
- [`NormalForms/Equivalence.lean`](NormalForms/Equivalence.lean): soundness
  proofs for the mutually recursive implementation.
- [`NormalForms/Canon_Functions.lean`](NormalForms/Canon_Functions.lean):
  normalization and clause-completion helpers.
- [`NormalForms/NAFormula/NormalForms_NAFormula.lean`](NormalForms/NAFormula/NormalForms_NAFormula.lean):
  intermediate-representation implementation.
- [`NormalForms/NAFormula/EquivalenceNAFormula.lean`](NormalForms/NAFormula/EquivalenceNAFormula.lean):
  soundness proofs for the intermediate-representation implementation.
- [`Example.lean`](Example.lean): runnable conversion examples.

## Requirements

- Lean 4 `v4.29.0-rc4`
- mathlib4 `v4.29.0-rc4`
- Lake, normally included with Lean

The exact versions are pinned by
[`lean-toolchain`](lean-toolchain) and [`lakefile.toml`](lakefile.toml).

## Build

Retrieve dependencies:

```sh
lake exe cache get
```

Run the conversion examples:

```sh
lake env lean Example.lean
```

Compile the normal-form modules directly:

```sh
lake env lean NormalForms/NormalForms.lean
lake env lean NormalForms/Equivalence.lean
lake env lean NormalForms/Canon_Functions.lean
lake env lean NormalForms/NAFormula/NormalForms_NAFormula.lean
lake env lean NormalForms/NAFormula/EquivalenceNAFormula.lean
```
