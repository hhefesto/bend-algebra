import Base
import ./Ring.bend as R
import ./Vec.bend as V

# A total order that respects a commutative ring: Spectra2's OrderedScalar.
# The order is a decidable total order over propositional equality (Agda's
# IsTotalOrder _≡_ _≤_ with _≤?_), and only two compatibility axioms are
# assumed: addition is monotone, and a product of non-negatives is
# non-negative. Everything else the minimization arguments use (the
# one-sided monotonicity, cancellation, squares and sums of non-negatives,
# monotone sums) is derived below, as in the Agda.
#
# x <= y is a Data-kinded type, so that a proof of it may be used twice
# (a square needs 0 <= x twice).
type COrd<-C: Kind(&2), -r: R.CRing<C>> is Type:
  COrd{
    le: C -> C -> Data,
    le_refl: @+x: C -> le(x, x),
    le_trans: @+x: C -> @+y: C -> @+z: C -> le(x, y) -> le(y, z) -> le(x, z),
    le_antisym: @+x: C -> @+y: C -> le(x, y) -> le(y, x) -> {x == y : C},
    le_total: @+x: C -> @+y: C -> Either<&2, &2, le(x, y), le(y, x)>,
    le_dec: @+x: C -> @+y: C -> Either<&2, &1, le(x, y), le(x, y) -> Empty>,
    add_mono: @+x: C -> @+y: C -> @+u: C -> @+v: C -> le(x, y) -> le(u, v) -> le(R.CRing.add(C, r)(x, u), R.CRing.add(C, r)(y, v)),
    mul_nonneg: @+x: C -> @+y: C -> le(R.CRing.zero(C, r), x) -> le(R.CRing.zero(C, r), y) -> le(R.CRing.zero(C, r), R.CRing.mul(C, r)(x, y))
  }

# the record's fields

def COrd.le(-C: Kind(&2), -r: R.CRing<C>, o: COrd<C, r>) -> C -> C -> Data:
  match o:
    case COrd{le, _, _, _, _, _, _, _}:
      le

def COrd.le_refl(-C: Kind(&2), -r: R.CRing<C>, o: COrd<C, r>) -> @+x: C -> COrd.le(C, r, o)(x, x):
  match o:
    case COrd{_, le_refl, _, _, _, _, _, _}:
      le_refl

def COrd.le_trans(-C: Kind(&2), -r: R.CRing<C>, o: COrd<C, r>) -> @+x: C -> @+y: C -> @+z: C -> COrd.le(C, r, o)(x, y) -> COrd.le(C, r, o)(y, z) -> COrd.le(C, r, o)(x, z):
  match o:
    case COrd{_, _, le_trans, _, _, _, _, _}:
      le_trans

def COrd.le_antisym(-C: Kind(&2), -r: R.CRing<C>, o: COrd<C, r>) -> @+x: C -> @+y: C -> COrd.le(C, r, o)(x, y) -> COrd.le(C, r, o)(y, x) -> {x == y : C}:
  match o:
    case COrd{_, _, _, le_antisym, _, _, _, _}:
      le_antisym

def COrd.le_total(-C: Kind(&2), -r: R.CRing<C>, o: COrd<C, r>) -> @+x: C -> @+y: C -> Either<&2, &2, COrd.le(C, r, o)(x, y), COrd.le(C, r, o)(y, x)>:
  match o:
    case COrd{_, _, _, _, le_total, _, _, _}:
      le_total

def COrd.le_dec(-C: Kind(&2), -r: R.CRing<C>, o: COrd<C, r>) -> @+x: C -> @+y: C -> Either<&2, &1, COrd.le(C, r, o)(x, y), COrd.le(C, r, o)(x, y) -> Empty>:
  match o:
    case COrd{_, _, _, _, _, le_dec, _, _}:
      le_dec

def COrd.add_mono(-C: Kind(&2), -r: R.CRing<C>, o: COrd<C, r>) -> @+x: C -> @+y: C -> @+u: C -> @+v: C -> COrd.le(C, r, o)(x, y) -> COrd.le(C, r, o)(u, v) -> COrd.le(C, r, o)(R.CRing.add(C, r)(x, u), R.CRing.add(C, r)(y, v)):
  match o:
    case COrd{_, _, _, _, _, _, add_mono, _}:
      add_mono

def COrd.mul_nonneg(-C: Kind(&2), -r: R.CRing<C>, o: COrd<C, r>) -> @+x: C -> @+y: C -> COrd.le(C, r, o)(R.CRing.zero(C, r), x) -> COrd.le(C, r, o)(R.CRing.zero(C, r), y) -> COrd.le(C, r, o)(R.CRing.zero(C, r), R.CRing.mul(C, r)(x, y)):
  match o:
    case COrd{_, _, _, _, _, _, _, mul_nonneg}:
      mul_nonneg

# the relation and the axioms, at the templates

def co.le(~C: Kind(&2), ~r: R.CRing<C>, ~o: COrd<C, r>, x: C, y: C) -> Data:
  COrd.le(C, r, o)(x, y)

def co.refl(~C: Kind(&2), ~r: R.CRing<C>, ~o: COrd<C, r>, +x: C) -> co.le(~C, ~r, ~o, x, x):
  COrd.le_refl(C, r, o)(x)

def co.trans(~C: Kind(&2), ~r: R.CRing<C>, ~o: COrd<C, r>, +x: C, +y: C, +z: C, h: co.le(~C, ~r, ~o, x, y), k: co.le(~C, ~r, ~o, y, z)) -> co.le(~C, ~r, ~o, x, z):
  COrd.le_trans(C, r, o)(x, y, z, h, k)

def co.antisym(~C: Kind(&2), ~r: R.CRing<C>, ~o: COrd<C, r>, +x: C, +y: C, h: co.le(~C, ~r, ~o, x, y), k: co.le(~C, ~r, ~o, y, x)) -> {x == y : C}:
  COrd.le_antisym(C, r, o)(x, y, h, k)

def co.total(~C: Kind(&2), ~r: R.CRing<C>, ~o: COrd<C, r>, +x: C, +y: C) -> Either<&2, &2, co.le(~C, ~r, ~o, x, y), co.le(~C, ~r, ~o, y, x)>:
  COrd.le_total(C, r, o)(x, y)

def co.dec(~C: Kind(&2), ~r: R.CRing<C>, ~o: COrd<C, r>, +x: C, +y: C) -> Either<&2, &1, co.le(~C, ~r, ~o, x, y), co.le(~C, ~r, ~o, x, y) -> Empty>:
  COrd.le_dec(C, r, o)(x, y)

def co.add_mono(~C: Kind(&2), ~r: R.CRing<C>, ~o: COrd<C, r>, +x: C, +y: C, +u: C, +v: C, h: co.le(~C, ~r, ~o, x, y), k: co.le(~C, ~r, ~o, u, v)) -> co.le(~C, ~r, ~o, R.cr.add(~C, ~r, x, u), R.cr.add(~C, ~r, y, v)):
  COrd.add_mono(C, r, o)(x, y, u, v, h, k)

def co.mul_nonneg(~C: Kind(&2), ~r: R.CRing<C>, ~o: COrd<C, r>, +x: C, +y: C, h: co.le(~C, ~r, ~o, R.cr.zero(~C, ~r), x), k: co.le(~C, ~r, ~o, R.cr.zero(~C, ~r), y)) -> co.le(~C, ~r, ~o, R.cr.zero(~C, ~r), R.cr.mul(~C, ~r, x, y)):
  COrd.mul_nonneg(C, r, o)(x, y, h, k)

# Agda's ≤-reflexive: x = y gives x <= y
def co.reflexive(~C: Kind(&2), ~r: R.CRing<C>, ~o: COrd<C, r>, +x: C, +y: C, e: {x == y : C}) -> co.le(~C, ~r, ~o, x, y):
  %e : co.le(~C, ~r, ~o, x, _)
  co.refl(~C, ~r, ~o, x)

# +-monoˡ-≤: x <= y gives x + u <= y + u
def co.add_monol(~C: Kind(&2), ~r: R.CRing<C>, ~o: COrd<C, r>, +x: C, +y: C, +u: C, h: co.le(~C, ~r, ~o, x, y)) -> co.le(~C, ~r, ~o, R.cr.add(~C, ~r, x, u), R.cr.add(~C, ~r, y, u)):
  co.add_mono(~C, ~r, ~o, x, y, u, u, h, co.refl(~C, ~r, ~o, u))

# +-monoʳ-≤: u <= v gives x + u <= x + v
def co.add_monor(~C: Kind(&2), ~r: R.CRing<C>, ~o: COrd<C, r>, +x: C, +u: C, +v: C, h: co.le(~C, ~r, ~o, u, v)) -> co.le(~C, ~r, ~o, R.cr.add(~C, ~r, x, u), R.cr.add(~C, ~r, x, v)):
  co.add_mono(~C, ~r, ~o, x, x, u, v, co.refl(~C, ~r, ~o, x), h)

# +-cancelˡ-≤: x + u <= x + v gives u <= v
def co.add_cancel_l(~C: Kind(&2), ~r: R.CRing<C>, ~o: COrd<C, r>, +x: C, +u: C, +v: C, h: co.le(~C, ~r, ~o, R.cr.add(~C, ~r, x, u), R.cr.add(~C, ~r, x, v))) -> co.le(~C, ~r, ~o, u, v):
  +nx = R.cr.neg(~C, ~r, x)
  %R.cr.neg_cancel_l(~C, ~r, x, u) : co.le(~C, ~r, ~o, _, v)
  %R.cr.neg_cancel_l(~C, ~r, x, v) : co.le(~C, ~r, ~o, R.cr.add(~C, ~r, nx, R.cr.add(~C, ~r, x, u)), _)
  co.add_monor(~C, ~r, ~o, nx, R.cr.add(~C, ~r, x, u), R.cr.add(~C, ~r, x, v), h)

# u + z <= v + z gives z + u <= z + v
def co.swap_le(~C: Kind(&2), ~r: R.CRing<C>, ~o: COrd<C, r>, +z: C, +u: C, +v: C, h: co.le(~C, ~r, ~o, R.cr.add(~C, ~r, u, z), R.cr.add(~C, ~r, v, z))) -> co.le(~C, ~r, ~o, R.cr.add(~C, ~r, z, u), R.cr.add(~C, ~r, z, v)):
  %R.cr.add_comm(~C, ~r, u, z) : co.le(~C, ~r, ~o, _, R.cr.add(~C, ~r, z, v))
  %R.cr.add_comm(~C, ~r, v, z) : co.le(~C, ~r, ~o, R.cr.add(~C, ~r, u, z), _)
  h

# +-cancelʳ-≤: u + z <= v + z gives u <= v
def co.add_cancel_r(~C: Kind(&2), ~r: R.CRing<C>, ~o: COrd<C, r>, +z: C, +u: C, +v: C, h: co.le(~C, ~r, ~o, R.cr.add(~C, ~r, u, z), R.cr.add(~C, ~r, v, z))) -> co.le(~C, ~r, ~o, u, v):
  co.add_cancel_l(~C, ~r, ~o, z, u, v, co.swap_le(~C, ~r, ~o, z, u, v, h))

# neg-≥0: x <= 0 gives 0 <= - x
def co.neg_nonneg(~C: Kind(&2), ~r: R.CRing<C>, ~o: COrd<C, r>, +x: C, h: co.le(~C, ~r, ~o, x, R.cr.zero(~C, ~r))) -> co.le(~C, ~r, ~o, R.cr.zero(~C, ~r), R.cr.neg(~C, ~r, x)):
  +nx = R.cr.neg(~C, ~r, x)
  +z = R.cr.zero(~C, ~r)
  %R.cr.neg_invr(~C, ~r, x) : co.le(~C, ~r, ~o, _, nx)
  %R.cr.add_idl(~C, ~r, nx) : co.le(~C, ~r, ~o, R.cr.add(~C, ~r, x, nx), _)
  co.add_monol(~C, ~r, ~o, x, z, nx, h)

def co.square_nonneg.go(~C: Kind(&2), ~r: R.CRing<C>, ~o: COrd<C, r>, +x: C, t: Either<&2, &2, co.le(~C, ~r, ~o, R.cr.zero(~C, ~r), x), co.le(~C, ~r, ~o, x, R.cr.zero(~C, ~r))>) -> co.le(~C, ~r, ~o, R.cr.zero(~C, ~r), R.cr.mul(~C, ~r, x, x)):
  match t:
    case Inl{+h}:
      co.mul_nonneg(~C, ~r, ~o, x, x, h, h)
    case Inr{+h}:
      +nx = R.cr.neg(~C, ~r, x)
      +p = co.neg_nonneg(~C, ~r, ~o, x, h)
      %R.cr.neg_sq(~C, ~r, x) : co.le(~C, ~r, ~o, R.cr.zero(~C, ~r), _)
      co.mul_nonneg(~C, ~r, ~o, nx, nx, p, p)

# square-≥0: 0 <= x x
def co.square_nonneg(~C: Kind(&2), ~r: R.CRing<C>, ~o: COrd<C, r>, +x: C) -> co.le(~C, ~r, ~o, R.cr.zero(~C, ~r), R.cr.mul(~C, ~r, x, x)):
  co.square_nonneg.go(~C, ~r, ~o, x, co.total(~C, ~r, ~o, R.cr.zero(~C, ~r), x))

# Agda's ∀ i → 0# ≤ f i, for a vector: a proof per entry
type Both<-A: Data, -B: Data> is Data:
  Both{fst: A, snd: B}

def co.nonneg(~C: Kind(&2), ~r: R.CRing<C>, ~o: COrd<C, r>, n: Nat, u: V.Vec(C, n)) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+p:
      match u:
        case V.VCon{a, t}:
          Both<co.le(~C, ~r, ~o, R.cr.zero(~C, ~r), a), co.nonneg(~C, ~r, ~o, p, t)>

# Agda's ∀ i → f i ≤ g i
def co.le_all(~C: Kind(&2), ~r: R.CRing<C>, ~o: COrd<C, r>, n: Nat, u: V.Vec(C, n), w: V.Vec(C, n)) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+p:
      match u w:
        case V.VCon{a, t} V.VCon{b, s}:
          Both<co.le(~C, ~r, ~o, a, b), co.le_all(~C, ~r, ~o, p, t, s)>

# sum-≥0: a sum of non-negatives is non-negative
def co.sum_nonneg(~C: Kind(&2), ~r: R.CRing<C>, ~o: COrd<C, r>, +n: Nat, +u: V.Vec(C, n), pos: co.nonneg(~C, ~r, ~o, n, u)) -> co.le(~C, ~r, ~o, R.cr.zero(~C, ~r), V.v.sum(~C, ~r, n, u)):
  match n:
    case 0n:
      co.refl(~C, ~r, ~o, R.cr.zero(~C, ~r))
    case 1n+p:
      match u:
        case V.VCon{+a, +t}:
          match pos:
            case Both{ha, ht}:
              +z = R.cr.zero(~C, ~r)
              +s = V.v.sum(~C, ~r, p, t)
              %R.cr.add_idl(~C, ~r, z) : co.le(~C, ~r, ~o, _, R.cr.add(~C, ~r, a, s))
              co.add_mono(~C, ~r, ~o, z, a, z, s, ha, co.sum_nonneg(~C, ~r, ~o, p, t, ht))

# sum-mono: sums are monotone
def co.sum_mono(~C: Kind(&2), ~r: R.CRing<C>, ~o: COrd<C, r>, +n: Nat, +u: V.Vec(C, n), +w: V.Vec(C, n), le: co.le_all(~C, ~r, ~o, n, u, w)) -> co.le(~C, ~r, ~o, V.v.sum(~C, ~r, n, u), V.v.sum(~C, ~r, n, w)):
  match n:
    case 0n:
      co.refl(~C, ~r, ~o, R.cr.zero(~C, ~r))
    case 1n+p:
      match u w:
        case V.VCon{+a, +t} V.VCon{+b, +s}:
          match le:
            case Both{hab, hts}:
              co.add_mono(~C, ~r, ~o, a, b, V.v.sum(~C, ~r, p, t), V.v.sum(~C, ~r, p, s), hab, co.sum_mono(~C, ~r, ~o, p, t, s, hts))

# the terms of a weighted sum of squares, w i * (u i * u i), are
# non-negative when the weights are (with sum_nonneg: 0 <= ⟨ u , u ⟩[ w ])
def co.wsq_nonneg(~C: Kind(&2), ~r: R.CRing<C>, ~o: COrd<C, r>, +n: Nat, +w: V.Vec(C, n), +u: V.Vec(C, n), pos: co.nonneg(~C, ~r, ~o, n, w)) -> co.nonneg(~C, ~r, ~o, n, V.v.mul(~C, ~r, n, w, V.v.mul(~C, ~r, n, u, u))):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      match w u:
        case V.VCon{+a, +t} V.VCon{+b, +s}:
          match pos:
            case Both{ha, ht}:
              Both{co.mul_nonneg(~C, ~r, ~o, a, R.cr.mul(~C, ~r, b, b), ha, co.square_nonneg(~C, ~r, ~o, b)), co.wsq_nonneg(~C, ~r, ~o, p, t, s, ht)}

# the one-element ordered ring, where x <= y always holds
def model.le(x: Unit, y: Unit) -> Data:
  Unit

def model.same(+x: Unit, +y: Unit) -> {x == y : Unit}:
  match x y:
    case Unit{} Unit{}:
      {==}

def model.ord() -> COrd<Unit, R.model.ring()>:
  COrd{model.le, +x => Unit{}, +x => +y => +z => h => k => Unit{},
    +x => +y => h => k => model.same(x, y), +x => +y => Inl{Unit{}}, +x => +y => Inl{Unit{}},
    +x => +y => +u => +v => h => k => Unit{}, +x => +y => h => k => Unit{}}

def model.vec2() -> V.Vec(Unit, 2n):
  V.VCon{Unit{}, V.VCon{Unit{}, V.VNil{}}}

def model.ops() -> List<Data>:
  [co.le(~Unit, ~R.model.ring(), ~model.ord(), Unit{}, Unit{}),
   co.nonneg(~Unit, ~R.model.ring(), ~model.ord(), 2n, model.vec2()),
   co.le_all(~Unit, ~R.model.ring(), ~model.ord(), 2n, model.vec2(), model.vec2())]

def model.trans(+x: Unit, +y: Unit, +z: Unit, h: co.le(~Unit, ~R.model.ring(), ~model.ord(), x, y), k: co.le(~Unit, ~R.model.ring(), ~model.ord(), y, z)) -> co.le(~Unit, ~R.model.ring(), ~model.ord(), x, z):
  co.trans(~Unit, ~R.model.ring(), ~model.ord(), x, y, z, h, k)

def model.antisym(+x: Unit, +y: Unit, h: co.le(~Unit, ~R.model.ring(), ~model.ord(), x, y), k: co.le(~Unit, ~R.model.ring(), ~model.ord(), y, x)) -> {x == y : Unit}:
  co.antisym(~Unit, ~R.model.ring(), ~model.ord(), x, y, h, k)

def model.dec(+x: Unit, +y: Unit) -> Either<&2, &1, co.le(~Unit, ~R.model.ring(), ~model.ord(), x, y), co.le(~Unit, ~R.model.ring(), ~model.ord(), x, y) -> Empty>:
  co.dec(~Unit, ~R.model.ring(), ~model.ord(), x, y)

def model.reflexive(+x: Unit, +y: Unit, e: {x == y : Unit}) -> co.le(~Unit, ~R.model.ring(), ~model.ord(), x, y):
  co.reflexive(~Unit, ~R.model.ring(), ~model.ord(), x, y, e)

def model.add_cancel_r(+z: Unit, +u: Unit, +v: Unit, h: co.le(~Unit, ~R.model.ring(), ~model.ord(), R.cr.add(~Unit, ~R.model.ring(), u, z), R.cr.add(~Unit, ~R.model.ring(), v, z))) -> co.le(~Unit, ~R.model.ring(), ~model.ord(), u, v):
  co.add_cancel_r(~Unit, ~R.model.ring(), ~model.ord(), z, u, v, h)

def model.square_nonneg(+x: Unit) -> co.le(~Unit, ~R.model.ring(), ~model.ord(), R.cr.zero(~Unit, ~R.model.ring()), R.cr.mul(~Unit, ~R.model.ring(), x, x)):
  co.square_nonneg(~Unit, ~R.model.ring(), ~model.ord(), x)

def model.sum_nonneg(+n: Nat, +u: V.Vec(Unit, n), pos: co.nonneg(~Unit, ~R.model.ring(), ~model.ord(), n, u)) -> co.le(~Unit, ~R.model.ring(), ~model.ord(), R.cr.zero(~Unit, ~R.model.ring()), V.v.sum(~Unit, ~R.model.ring(), n, u)):
  co.sum_nonneg(~Unit, ~R.model.ring(), ~model.ord(), n, u, pos)

def model.sum_mono(+n: Nat, +u: V.Vec(Unit, n), +w: V.Vec(Unit, n), le: co.le_all(~Unit, ~R.model.ring(), ~model.ord(), n, u, w)) -> co.le(~Unit, ~R.model.ring(), ~model.ord(), V.v.sum(~Unit, ~R.model.ring(), n, u), V.v.sum(~Unit, ~R.model.ring(), n, w)):
  co.sum_mono(~Unit, ~R.model.ring(), ~model.ord(), n, u, w, le)

def model.wsq_nonneg(+n: Nat, +w: V.Vec(Unit, n), +u: V.Vec(Unit, n), pos: co.nonneg(~Unit, ~R.model.ring(), ~model.ord(), n, w)) -> co.nonneg(~Unit, ~R.model.ring(), ~model.ord(), n, V.v.mul(~Unit, ~R.model.ring(), n, w, V.v.mul(~Unit, ~R.model.ring(), n, u, u))):
  co.wsq_nonneg(~Unit, ~R.model.ring(), ~model.ord(), n, w, u, pos)

def main() -> List<Data>:
  model.ops()
