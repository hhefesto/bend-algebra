# bend-algebra on the Bend hub: every module of it, so that an import of
# any one (hhefesto-algebra@VERSION/FILE.bend) finds it: Ring.bend (a
# commutative ring over propositional equality, Agda's IsCommutativeRing
# _≡_, and the properties derived from it), Vec.bend (vectors and their
# finite sums), Order.bend (a total order compatible with the ring),
# Matrix.bend (matrices over it, Spectra2's Matrix module), Block.bend
# (block matrices and the Schur complement), Semiring.bend and Solver.bend
# (commutative semirings and a normalizer that proves identities between
# polynomials over one). Every law is kernel-checked (--verdict).
#
# The README and the planted mistakes the laws refuse:
# https://github.com/hhefesto/bend-algebra. Checked with Bend 2.0.39.
import Base
import ./Block.bend as Block
import ./Matrix.bend as Matrix
import ./Order.bend as Order
import ./Ring.bend as Ring
import ./Semiring.bend as Semiring
import ./Solver.bend as Solver
import ./Vec.bend as Vec
