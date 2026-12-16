import Base
import ./Ring.bend as R

# A commutative semiring over propositional equality, as a template record:
# a commutative ring without negation (Agda's IsCommutativeSemiring _≡_ _+_
# _*_ 0# 1#), from the fewest axioms. Without negation, 0 a = 0 no longer
# follows from the others, so it is an axiom here. The natural numbers are
# the example this exists for (bend-rational builds the rationals from
# them), and every commutative ring is one (sr.of_ring), so Solver's
# normalizer serves both.
type CSemiring<-C: Kind(&2)> is Type:
  CSemiring{
    zero: C,
    one: C,
    add: C -> C -> C,
    mul: C -> C -> C,
    add_assoc: @+a: C -> @+b: C -> @+c: C -> {add(add(a, b), c) == add(a, add(b, c)) : C},
    add_comm: @+a: C -> @+b: C -> {add(a, b) == add(b, a) : C},
    add_idl: @+a: C -> {add(zero, a) == a : C},
    mul_assoc: @+a: C -> @+b: C -> @+c: C -> {mul(mul(a, b), c) == mul(a, mul(b, c)) : C},
    mul_comm: @+a: C -> @+b: C -> {mul(a, b) == mul(b, a) : C},
    mul_idl: @+a: C -> {mul(one, a) == a : C},
    mul_zerol: @+a: C -> {mul(zero, a) == zero : C},
    distl: @+a: C -> @+b: C -> @+c: C -> {mul(a, add(b, c)) == add(mul(a, b), mul(a, c)) : C}
  }

# the record's fields

def CSemiring.zero(-C: Kind(&2), s: CSemiring<C>) -> C:
  match s:
    case CSemiring{zero, _, _, _, _, _, _, _, _, _, _, _}:
      zero

def CSemiring.one(-C: Kind(&2), s: CSemiring<C>) -> C:
  match s:
    case CSemiring{_, one, _, _, _, _, _, _, _, _, _, _}:
      one

def CSemiring.add(-C: Kind(&2), s: CSemiring<C>) -> C -> C -> C:
  match s:
    case CSemiring{_, _, add, _, _, _, _, _, _, _, _, _}:
      add

def CSemiring.mul(-C: Kind(&2), s: CSemiring<C>) -> C -> C -> C:
  match s:
    case CSemiring{_, _, _, mul, _, _, _, _, _, _, _, _}:
      mul

def CSemiring.add_assoc(-C: Kind(&2), s: CSemiring<C>) -> @+a: C -> @+b: C -> @+c: C -> {CSemiring.add(C, s)(CSemiring.add(C, s)(a, b), c) == CSemiring.add(C, s)(a, CSemiring.add(C, s)(b, c)) : C}:
  match s:
    case CSemiring{_, _, _, _, add_assoc, _, _, _, _, _, _, _}:
      add_assoc

def CSemiring.add_comm(-C: Kind(&2), s: CSemiring<C>) -> @+a: C -> @+b: C -> {CSemiring.add(C, s)(a, b) == CSemiring.add(C, s)(b, a) : C}:
  match s:
    case CSemiring{_, _, _, _, _, add_comm, _, _, _, _, _, _}:
      add_comm

def CSemiring.add_idl(-C: Kind(&2), s: CSemiring<C>) -> @+a: C -> {CSemiring.add(C, s)(CSemiring.zero(C, s), a) == a : C}:
  match s:
    case CSemiring{_, _, _, _, _, _, add_idl, _, _, _, _, _}:
      add_idl

def CSemiring.mul_assoc(-C: Kind(&2), s: CSemiring<C>) -> @+a: C -> @+b: C -> @+c: C -> {CSemiring.mul(C, s)(CSemiring.mul(C, s)(a, b), c) == CSemiring.mul(C, s)(a, CSemiring.mul(C, s)(b, c)) : C}:
  match s:
    case CSemiring{_, _, _, _, _, _, _, mul_assoc, _, _, _, _}:
      mul_assoc

def CSemiring.mul_comm(-C: Kind(&2), s: CSemiring<C>) -> @+a: C -> @+b: C -> {CSemiring.mul(C, s)(a, b) == CSemiring.mul(C, s)(b, a) : C}:
  match s:
    case CSemiring{_, _, _, _, _, _, _, _, mul_comm, _, _, _}:
      mul_comm

def CSemiring.mul_idl(-C: Kind(&2), s: CSemiring<C>) -> @+a: C -> {CSemiring.mul(C, s)(CSemiring.one(C, s), a) == a : C}:
  match s:
    case CSemiring{_, _, _, _, _, _, _, _, _, mul_idl, _, _}:
      mul_idl

def CSemiring.mul_zerol(-C: Kind(&2), s: CSemiring<C>) -> @+a: C -> {CSemiring.mul(C, s)(CSemiring.zero(C, s), a) == CSemiring.zero(C, s) : C}:
  match s:
    case CSemiring{_, _, _, _, _, _, _, _, _, _, mul_zerol, _}:
      mul_zerol

def CSemiring.distl(-C: Kind(&2), s: CSemiring<C>) -> @+a: C -> @+b: C -> @+c: C -> {CSemiring.mul(C, s)(a, CSemiring.add(C, s)(b, c)) == CSemiring.add(C, s)(CSemiring.mul(C, s)(a, b), CSemiring.mul(C, s)(a, c)) : C}:
  match s:
    case CSemiring{_, _, _, _, _, _, _, _, _, _, _, distl}:
      distl

# the operations, as templates

def sr.zero(~C: Kind(&2), ~s: CSemiring<C>) -> C:
  CSemiring.zero(C, s)

def sr.one(~C: Kind(&2), ~s: CSemiring<C>) -> C:
  CSemiring.one(C, s)

def sr.add(~C: Kind(&2), ~s: CSemiring<C>, a: C, b: C) -> C:
  CSemiring.add(C, s)(a, b)

def sr.mul(~C: Kind(&2), ~s: CSemiring<C>, a: C, b: C) -> C:
  CSemiring.mul(C, s)(a, b)

# the axioms, at the templates

def sr.add_assoc(~C: Kind(&2), ~s: CSemiring<C>, +a: C, +b: C, +c: C) -> {sr.add(~C, ~s, sr.add(~C, ~s, a, b), c) == sr.add(~C, ~s, a, sr.add(~C, ~s, b, c)) : C}:
  CSemiring.add_assoc(C, s)(a, b, c)

def sr.add_comm(~C: Kind(&2), ~s: CSemiring<C>, +a: C, +b: C) -> {sr.add(~C, ~s, a, b) == sr.add(~C, ~s, b, a) : C}:
  CSemiring.add_comm(C, s)(a, b)

def sr.add_idl(~C: Kind(&2), ~s: CSemiring<C>, +a: C) -> {sr.add(~C, ~s, sr.zero(~C, ~s), a) == a : C}:
  CSemiring.add_idl(C, s)(a)

def sr.mul_assoc(~C: Kind(&2), ~s: CSemiring<C>, +a: C, +b: C, +c: C) -> {sr.mul(~C, ~s, sr.mul(~C, ~s, a, b), c) == sr.mul(~C, ~s, a, sr.mul(~C, ~s, b, c)) : C}:
  CSemiring.mul_assoc(C, s)(a, b, c)

def sr.mul_comm(~C: Kind(&2), ~s: CSemiring<C>, +a: C, +b: C) -> {sr.mul(~C, ~s, a, b) == sr.mul(~C, ~s, b, a) : C}:
  CSemiring.mul_comm(C, s)(a, b)

def sr.mul_idl(~C: Kind(&2), ~s: CSemiring<C>, +a: C) -> {sr.mul(~C, ~s, sr.one(~C, ~s), a) == a : C}:
  CSemiring.mul_idl(C, s)(a)

def sr.mul_zerol(~C: Kind(&2), ~s: CSemiring<C>, +a: C) -> {sr.mul(~C, ~s, sr.zero(~C, ~s), a) == sr.zero(~C, ~s) : C}:
  CSemiring.mul_zerol(C, s)(a)

def sr.distl(~C: Kind(&2), ~s: CSemiring<C>, +a: C, +b: C, +c: C) -> {sr.mul(~C, ~s, a, sr.add(~C, ~s, b, c)) == sr.add(~C, ~s, sr.mul(~C, ~s, a, b), sr.mul(~C, ~s, a, c)) : C}:
  CSemiring.distl(C, s)(a, b, c)

# the other sides

def sr.add_idr(~C: Kind(&2), ~s: CSemiring<C>, +a: C) -> {sr.add(~C, ~s, a, sr.zero(~C, ~s)) == a : C}:
  Equal.trans(C, sr.add(~C, ~s, a, sr.zero(~C, ~s)), sr.add(~C, ~s, sr.zero(~C, ~s), a), a,
    sr.add_comm(~C, ~s, a, sr.zero(~C, ~s)), sr.add_idl(~C, ~s, a))

def sr.mul_idr(~C: Kind(&2), ~s: CSemiring<C>, +a: C) -> {sr.mul(~C, ~s, a, sr.one(~C, ~s)) == a : C}:
  Equal.trans(C, sr.mul(~C, ~s, a, sr.one(~C, ~s)), sr.mul(~C, ~s, sr.one(~C, ~s), a), a,
    sr.mul_comm(~C, ~s, a, sr.one(~C, ~s)), sr.mul_idl(~C, ~s, a))

def sr.mul_zeror(~C: Kind(&2), ~s: CSemiring<C>, +a: C) -> {sr.mul(~C, ~s, a, sr.zero(~C, ~s)) == sr.zero(~C, ~s) : C}:
  Equal.trans(C, sr.mul(~C, ~s, a, sr.zero(~C, ~s)), sr.mul(~C, ~s, sr.zero(~C, ~s), a), sr.zero(~C, ~s),
    sr.mul_comm(~C, ~s, a, sr.zero(~C, ~s)), sr.mul_zerol(~C, ~s, a))

# (b + c) a = b a + c a
def sr.distr(~C: Kind(&2), ~s: CSemiring<C>, +a: C, +b: C, +c: C) -> {sr.mul(~C, ~s, sr.add(~C, ~s, b, c), a) == sr.add(~C, ~s, sr.mul(~C, ~s, b, a), sr.mul(~C, ~s, c, a)) : C}:
  %sr.mul_comm(~C, ~s, a, c) : {sr.mul(~C, ~s, sr.add(~C, ~s, b, c), a) == sr.add(~C, ~s, sr.mul(~C, ~s, b, a), _) : C}
  %sr.mul_comm(~C, ~s, a, b) : {sr.mul(~C, ~s, sr.add(~C, ~s, b, c), a) == sr.add(~C, ~s, _, sr.mul(~C, ~s, a, c)) : C}
  %sr.distl(~C, ~s, a, b, c) : {sr.mul(~C, ~s, sr.add(~C, ~s, b, c), a) == _ : C}
  sr.mul_comm(~C, ~s, sr.add(~C, ~s, b, c), a)

# a + (b + c) = b + (a + c)
def sr.add_swap(~C: Kind(&2), ~s: CSemiring<C>, +a: C, +b: C, +c: C) -> {sr.add(~C, ~s, a, sr.add(~C, ~s, b, c)) == sr.add(~C, ~s, b, sr.add(~C, ~s, a, c)) : C}:
  Equal.trans(C, sr.add(~C, ~s, a, sr.add(~C, ~s, b, c)), sr.add(~C, ~s, sr.add(~C, ~s, a, b), c), sr.add(~C, ~s, b, sr.add(~C, ~s, a, c)),
    Equal.sym(C, sr.add(~C, ~s, sr.add(~C, ~s, a, b), c), sr.add(~C, ~s, a, sr.add(~C, ~s, b, c)), sr.add_assoc(~C, ~s, a, b, c)),
    Equal.trans(C, sr.add(~C, ~s, sr.add(~C, ~s, a, b), c), sr.add(~C, ~s, sr.add(~C, ~s, b, a), c), sr.add(~C, ~s, b, sr.add(~C, ~s, a, c)),
      Equal.cong(C, C, x => sr.add(~C, ~s, x, c), sr.add(~C, ~s, a, b), sr.add(~C, ~s, b, a), sr.add_comm(~C, ~s, a, b)),
      sr.add_assoc(~C, ~s, b, a, c)))

# a (b c) = b (a c)
def sr.mul_swap(~C: Kind(&2), ~s: CSemiring<C>, +a: C, +b: C, +c: C) -> {sr.mul(~C, ~s, a, sr.mul(~C, ~s, b, c)) == sr.mul(~C, ~s, b, sr.mul(~C, ~s, a, c)) : C}:
  Equal.trans(C, sr.mul(~C, ~s, a, sr.mul(~C, ~s, b, c)), sr.mul(~C, ~s, sr.mul(~C, ~s, a, b), c), sr.mul(~C, ~s, b, sr.mul(~C, ~s, a, c)),
    Equal.sym(C, sr.mul(~C, ~s, sr.mul(~C, ~s, a, b), c), sr.mul(~C, ~s, a, sr.mul(~C, ~s, b, c)), sr.mul_assoc(~C, ~s, a, b, c)),
    Equal.trans(C, sr.mul(~C, ~s, sr.mul(~C, ~s, a, b), c), sr.mul(~C, ~s, sr.mul(~C, ~s, b, a), c), sr.mul(~C, ~s, b, sr.mul(~C, ~s, a, c)),
      Equal.cong(C, C, x => sr.mul(~C, ~s, x, c), sr.mul(~C, ~s, a, b), sr.mul(~C, ~s, b, a), sr.mul_comm(~C, ~s, a, b)),
      sr.mul_assoc(~C, ~s, b, a, c)))

# every commutative ring is a commutative semiring, with 0 a = 0 from
# Ring's zero_l
def sr.of_ring(~C: Kind(&2), ~r: R.CRing<C>) -> CSemiring<C>:
  CSemiring{R.cr.zero(~C, ~r), R.cr.one(~C, ~r), a => b => R.cr.add(~C, ~r, a, b), a => b => R.cr.mul(~C, ~r, a, b),
    +a => +b => +c => R.cr.add_assoc(~C, ~r, a, b, c), +a => +b => R.cr.add_comm(~C, ~r, a, b), +a => R.cr.add_idl(~C, ~r, a),
    +a => +b => +c => R.cr.mul_assoc(~C, ~r, a, b, c), +a => +b => R.cr.mul_comm(~C, ~r, a, b), +a => R.cr.mul_idl(~C, ~r, a),
    +a => R.cr.zero_l(~C, ~r, a), +a => +b => +c => R.cr.distl(~C, ~r, a, b, c)}

# the one-element semiring, and each template at it
def model.semiring() -> CSemiring<Unit>:
  CSemiring{Unit{}, Unit{}, a => b => Unit{}, a => b => Unit{},
    +a => +b => +c => {==}, +a => +b => {==}, +a => R.model.unit(a),
    +a => +b => +c => {==}, +a => +b => {==}, +a => R.model.unit(a),
    +a => {==}, +a => +b => +c => {==}}

def model.laws() -> Unit:
  +u = {Unit{} : Unit}
  o1 = sr.zero(~Unit, ~model.semiring())
  o2 = sr.one(~Unit, ~model.semiring())
  o3 = sr.add(~Unit, ~model.semiring(), u, u)
  o4 = sr.mul(~Unit, ~model.semiring(), u, u)
  a1 = sr.add_assoc(~Unit, ~model.semiring(), u, u, u)
  a2 = sr.add_comm(~Unit, ~model.semiring(), u, u)
  a3 = sr.add_idl(~Unit, ~model.semiring(), u)
  a4 = sr.mul_assoc(~Unit, ~model.semiring(), u, u, u)
  a5 = sr.mul_comm(~Unit, ~model.semiring(), u, u)
  a6 = sr.mul_idl(~Unit, ~model.semiring(), u)
  a7 = sr.mul_zerol(~Unit, ~model.semiring(), u)
  a8 = sr.distl(~Unit, ~model.semiring(), u, u, u)
  b1 = sr.add_idr(~Unit, ~model.semiring(), u)
  b2 = sr.mul_idr(~Unit, ~model.semiring(), u)
  b3 = sr.mul_zeror(~Unit, ~model.semiring(), u)
  b4 = sr.distr(~Unit, ~model.semiring(), u, u, u)
  b5 = sr.add_swap(~Unit, ~model.semiring(), u, u, u)
  b6 = sr.mul_swap(~Unit, ~model.semiring(), u, u, u)
  c1 = sr.of_ring(~Unit, ~R.model.ring())
  c2 = sr.add_assoc(~Unit, ~sr.of_ring(~Unit, ~R.model.ring()), u, u, u)
  Unit{}

def main() -> Unit:
  model.laws()
