# bend-algebra

The algebra Agda's standard library gives a development that is
parametrized by its scalars, in Bend 2, kernel-checked: a commutative ring
over propositional equality (`Algebra.Structures.IsCommutativeRing _≡_`),
the ring properties derived from it, and (next) finite sums and a total
order compatible with the ring. Written for the Bend port of
aanalyzer-classic's Agda specification (Spectra2), whose `Scalar` record
is exactly this.

## How a generic lemma is checked

A lemma takes the carrier and the record as templates, `~C: Kind(&2)` and
`~r: CRing<C>`, so Bend checks it once with both abstract: the kernel
(`--verdict`) takes them as opaque constants, so a proof that leans on
what one particular ring computes is refused (`{==}` for `0 + a = a` fails;
the axiom has to be used). The kernel also wants a model of each template a
file uses, which it finds among the instances the file applies: `model.*`
apply every lemma at the one-element ring (`model.ring`, carrier `Unit`),
which satisfies every axiom. They are examples, not laws.

## Ring.bend

`CRing<C>`: `zero one add mul neg` and the fewest axioms, one side each
(`add_assoc add_comm add_idl neg_invl mul_assoc mul_comm mul_idl distl`;
commutativity gives the other sides). Derived, with Agda's name:

| Bend | Agda (stdlib) |
|---|---|
| `cr.add_idr` | `+-identityʳ` |
| `cr.neg_invr` | `-‿inverseʳ` |
| `cr.mul_idr` | `*-identityʳ` |
| `cr.distr` | `distribʳ` |
| `cr.add_cancel_l` | `+-cancelˡ` |
| `cr.zero_l`, `cr.zero_r` | `zeroˡ`, `zeroʳ` |
| `cr.neg_unique` | `-‿inverseʳ-unique` (as `b = - a`) |
| `cr.neg_invol` | `-‿involutive` |
| `cr.neg_zero` | `-0#≈0#` |
| `cr.neg_mul_l`, `cr.neg_mul_r` | `-‿distribˡ-*`, `-‿distribʳ-*` |
| `cr.neg_add` | `-‿anti-homo-+` |

`bend Ring.bend --verdict`: ALL PROOFS CHECK (Bend 2.0.39). Each of three
planted one-token changes to the proofs is refused.
