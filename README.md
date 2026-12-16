# bend-algebra

The algebra Agda's standard library gives a development that is
parametrized by its scalars, in Bend 2, kernel-checked: a commutative ring
over propositional equality (`Algebra.Structures.IsCommutativeRing _≡_`),
the ring properties derived from it, vectors and their finite sums, a
total order compatible with the ring, and matrices over it. Written for the
Bend port of aanalyzer-classic's Agda specification (Spectra2): `Ring`,
`Vec` and `Order` are its `Scalar` module, `Matrix` its `Matrix` module.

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

And rearrangements the later files use: `cr.neg_cancel_l` (`- a + (a + b) =
b`), `cr.neg_sq`, `cr.add_cong`, `cr.mul_cong`, `cr.add_ex` (`(a + b) + (c +
d) = (a + c) + (b + d)`), `cr.mul_shuffle`, `cr.mul_swap` (`a (b c) = b (a
c)`).

## Vec.bend

Agda's vectors are functions `Fin n → C`; a Bend closure is affine and not
Data, so `Vec(C, n)` is n entries in a row (computed from n like Base's
`Word(n)`), and `Fin(n)` an index below n. Propositional equality of two
vectors is then Agda's pointwise `_≗_`. Operations: `v.at v.rep v.app v.sum
v.neg v.upd v.set v.add v.mul v.scale` (`v.set` is Agda's `_[_]≔_`;
`v.apart(n, i, j)` is `i ≢ j` as Data, so a proof of it can be used
twice). Lemmas: Scalar's `sum-++` (`v.sum_app`),
`sum-updateAt-+` (`v.sum_upd`), `sum-neg`, `sum-replicate-zero`,
`∑-distrib-+`, `*-distribˡ-sum` (`v.mul_distrib_sum`); the vector group and
scaling laws (`v.add_* v.neg_* v.scale_*`); entries of each operation
(`v.at_rep v.at_add v.at_mul v.at_scale v.at_neg`, and `v.at_set_same`,
`v.at_set_other`: Agda's `updateAt-updates`, `updateAt-minimal`; `v.at_sel`,
`(b ∘ J) i = b (J i)`, and `v.at_fsmap`, `(suc ∘ J) j = suc (J j)`).

## Order.bend

`COrd<C, r>`: a decidable total order on the ring's carrier, `≤` a Data
relation (a proof can be used twice), with `add_mono` and `mul_nonneg`.
Derived: `co.reflexive co.add_monol co.add_monor co.add_cancel_l
co.add_cancel_r co.swap_le co.neg_nonneg co.square_nonneg co.sum_nonneg
co.sum_mono`; `co.nonneg` and `co.le_all` are the "every entry" predicates.

## Matrix.bend

Spectra2's `Matrix` module, whole. A matrix is its m rows,
`Mat(C, m, n) = Vec(Vec(C, n), m)`; products go a row at a time through
the row-vector product `vm(x, B) = ∑ x_j B_j`. Agda's `≈ᴹ` is equality, so
its congruence lemmas (`·ᴹ-cong`, `·ᵥ-cong`, `+ᴹ-cong`, `-ᴹ-cong`) are
`Equal.cong`, and its matrix reasoning combinators are `Equal.trans`.

| Bend | Agda |
|---|---|
| `mx.dot`, `mx.dotw` | `⟨_,_⟩`, `⟨_,_⟩[_]` |
| `mx.mz mx.madd mx.mneg mx.msub mx.mmul mx.mv` | `0ᴹ _+ᴹ_ -ᴹ_ _-ᴹ_ _·ᴹ_ _·ᵥ_` |
| `mx.id`, `mx.delta`, `mx.diag`, `mx.tr` | `I`, `δ`, `diag`, `_ᵀ` |
| `mx.dotw_* mx.dot_*` | the inner-product laws |
| `mx.madd_* mx.mneg_*` | `+ᴹ-assoc` … `-ᴹ‿inverseʳ` |
| `mx.mmul_assoc`, `mx.mmul_distl/r`, `mx.mmul_negl/r`, `mx.mmul_zerol/r` | `·ᴹ-assoc`, `·ᴹ-distribˡ/ʳ`, `·ᴹ-negˡ/ʳ`, `·ᴹ-zeroˡ/ʳ` |
| `mx.mmul_idl/r`, `mx.mv_id` | `·ᴹ-identityˡ/ʳ`, `·ᵥ-identity` |
| `mx.mv_add mx.madd_mv mx.mv_neg mx.mv_scale mx.mv_mmul` | `·ᵥ-+ +ᴹ-·ᵥ ·ᵥ-neg ·ᵥ-· ·ᵥ-·ᴹ` |
| `mx.tr_mmul`, `mx.tr_madd`, `mx.adjoint` | `ᵀ-·ᴹ`, `ᵀ-+ᴹ`, `adjoint` |
| `mx.delta_diag mx.delta_ne mx.delta_sym` | `δ-diag δ-≢ δ-sym` |
| `mx.sum_delta_l`, `mx.sum_delta_r` | `∑-δˡ`, `∑-δʳ` |
| `mx.diag_sym mx.diag_mv mx.diag_dot` | `diag-sym diag-·ᵥ diag-⟨⟩` |
| `mx.Inverse mx.inv mx.left_right_unique mx.inverse_unique` | the same |

Agda's `δ` decides `i ≟ j`; here `δ i j` is read off `I`, and the three
facts Agda proves about it are proved again. `Inverse` is a `Sigma` at
quantity `&2`, so a witness is Data and can be used more than once.

## Block.bend

Spectra2's `Block` module: block matrices and the Schur complement. A
matrix of a + b rows is its first a rows on top of its last b (`bk.vcat`,
Agda's `_++_` on the rows), a row of a + b entries its first a then its
last b (`bk.hcat`); `bk.pp bk.pq bk.qp bk.qq` cut the four blocks out and
`bk.block` puts them together (`bk.block_eta`, `bk.pp_block` …). The
product of block matrices is the block matrix of the products
(`bk.block_mul`). `bk.schur` is S = A - B D⁻¹ C, `bk.schur_inverse` the
block matrix Agda's `schurInverse` builds from D⁻¹ and S⁻¹;
`bk.schur_right_inverse` shows M times it is I, `bk.full_schur` that it is
M⁻¹ whenever M has an inverse, and `bk.full_pp` (Theorem 4.1 of
Herrera-Gómez and Porter) that the upper-left block of M⁻¹ is S⁻¹.

## Semiring.bend

`CSemiring<C>`: a commutative ring without negation (Agda's
`IsCommutativeSemiring _≡_`), from the fewest axioms; `0 a = 0` is one of
them, since without negation it no longer follows. Derived: the other
sides (`sr.add_idr sr.mul_idr sr.mul_zeror sr.distr`) and
`sr.add_swap sr.mul_swap`. Every commutative ring is one (`sr.of_ring`).
The natural numbers are the example it exists for (bend-rational builds
the rationals from them).

## Solver.bend

A commutative-semiring solver by reflection, as Agda's
`Algebra.Solver.CommutativeSemiring`, simplified: an identity between two
polynomial expressions (`SExp`: variables, numerals, `+`, `*`) holds in
every commutative semiring when their normal forms (`sv.norm`: expanded,
each monomial's variables sorted, the monomials sorted) are equal.
`sv.solve(~C, ~s, env, e1, e2, {==})` proves `{eval(e1) == eval(e2) : C}`;
the normal forms are closed terms, so the side condition is computed. Its
soundness (`sv.norm_ok`, from `sv.expand_ok`, `sv.sortM_ok`, `sv.sortP_ok`)
is proved once, for every semiring.

## Use

Put this repository beside your program and import a module:
`import ../bend-algebra/Matrix.bend as X`. In a Nix build, copy the flake's
source (its `packages.default`) there. From the Bend hub, see below.

## Checking

`nix flake check` (the pinned Bend 2.0.39) runs:

- `verdict-Ring` … `verdict-Solver`: `bend F.bend --verdict` prints ALL
  PROOFS CHECK for each module, each a check of its own so they run at once
  (about 3 s together on 16 cores);
- `mutants`: `./mutants.sh` plants each mistake in `probe/mutants/` (one
  `patch -p1` each, all at once, one per core), and the kernel must refuse a
  module of each broken copy. The mistakes: a sum that starts at one, vector
  addition that multiplies, an identity matrix with zeros on its diagonal, a
  weighted inner product that adds the weight, a Schur complement that adds,
  subtraction that forgets the negation, `0 ≤ -x` from `x ≤ 0` flipped, the
  right distributive law with a product for the sum, a product of
  polynomials that forgets a factor, a replacement that only reaches the
  first entry, and two equal indices counted as apart. All eleven are
  refused, by the law they break (`v.sum_app`, `v.sum_distrib`, `mx.vm_id`,
  `mx.dotw_comm`, `bk.schur_right_inverse`, `mx.sub_def`, `co.neg_nonneg`,
  `sr.distr`, `sv.evalP_mulMP`, `v.at_set_same`, `v.at_set_other`).
  `./mkmutant.sh FILE NAME 'SED'` writes a new one;
- `hub`: the hub's package (below), alone, under `--verdict`.

**License**: MIT (`LICENSE`).

## From the Bend hub

Published as `hhefesto-algebra@1.2.0.0` (`0x0844eac98651ff4f1b20d796422eea66`,
public and permanent, MIT; 2026-12-15), the package `nix build .#hub` makes
(`checks.hub` checks it alone, under --verdict):

```python
import hhefesto-algebra@1.2.0.0/Matrix.bend as X
```

Every module is in it at the path it has here (`hub/Package.bend`, its
entry, imports them all). Version 1.1.0.0 (`0x9a5e0fe14565e4c7494b0375f07366df`)
has no `v.at_sel` or `v.at_fsmap`; 1.0.0.0 (`0x8ce333c26df419cdb6de6d46ff894582`)
no `v.set`. Fetched from the hub into an empty `BEND_LIB`, it
checks under Bend 2.0.39. To publish a new version, in a writable copy of
`nix build .#hub`: `bend Package.bend --publish hhefesto-algebra@VERSION`
(after `bend login`).
