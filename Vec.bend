import Base
import ./Ring.bend as R

# Vectors of a fixed length and their sums over a commutative ring: the part
# of Agda's Data.Vec.Functional and Algebra.Properties.Semiring.Sum that
# Spectra2 uses, and the lemmas its Scalar module adds (sum-++,
# sum-updateAt-+, sum-neg).
#
# Agda's Vector C n is a function Fin n -> C. A Bend closure may be called
# only once and is not Data, so a vector here is n entries in a row, a type
# computed from n the way Base computes Word(n): Vec(C, n) is Data whenever
# C is, and a vector can be shared, compared and normalized.

type Vec.Nil is Data:
  VNil{}

type Vec.Con<-C: Data, -p: Nat> is Data:
  VCon{head: C, tail: Vec(C, p)}

def Vec(C: Data, n: Nat) -> Data:
  match n:
    case 0n:
      Vec.Nil
    case 1n+p:
      Vec.Con<C, p>

# Agda's Fin n: an index below n
type Fin.Con<-p: Nat> is Data:
  FZ{}
  FS{pred: Fin(p)}

def Fin(n: Nat) -> Data:
  match n:
    case 0n:
      Empty
    case 1n+p:
      Fin.Con<p>

# the entry at an index
def v.at(-C: Data, n: Nat, u: Vec(C, n), i: Fin(n)) -> C:
  match n:
    case 0n:
      match i:
    case 1n+p:
      match u i:
        case VCon{a, _} FZ{}:
          a
        case VCon{_, t} FS{j}:
          v.at(C, p, t, j)

# Agda's toℕ: the index as a number
def v.fin_nat(n: Nat, i: Fin(n)) -> Nat:
  match n:
    case 0n:
      match i:
    case 1n+p:
      match i:
        case FZ{}:
          0n
        case FS{j}:
          1n+v.fin_nat(p, j)

# a number as an index below 1 + d, the last index for any above it
def v.fin_clamp(d: Nat, k: Nat) -> Fin(1n+d):
  match d:
    case 0n:
      FZ{}
    case 1n+e:
      match k:
        case 0n:
          FZ{}
        case 1n+j:
          FS{v.fin_clamp(e, j)}

# Agda's k mod (1 + d), as an index below 1 + d (the remainder is below
# 1 + d, so the clamp never fires)
def v.fin_mod(+d: Nat, k: Nat) -> Fin(1n+d):
  v.fin_clamp(d, Nat.mod(k, 1n+d))

# Agda's replicate n x
def v.rep(~C: Data, n: Nat, +x: C) -> Vec(C, n):
  match n:
    case 0n:
      VNil{}
    case 1n+p:
      VCon{x, v.rep(~C, p, x)}

# Agda's _++_
def v.app(~C: Data, m: Nat, n: Nat, f: Vec(C, m), g: Vec(C, n)) -> Vec(C, Nat.add(m, n)):
  match m:
    case 0n:
      match f:
        case VNil{}:
          g
    case 1n+p:
      match f:
        case VCon{a, t}:
          VCon{a, v.app(~C, p, n, t, g)}

# Agda's sum: sum (x , xs) = x + sum xs, sum [] = 0#
def v.sum(~C: Data, ~r: R.CRing<C>, n: Nat, u: Vec(C, n)) -> C:
  match n:
    case 0n:
      R.cr.zero(~C, ~r)
    case 1n+p:
      match u:
        case VCon{a, t}:
          R.cr.add(~C, ~r, a, v.sum(~C, ~r, p, t))

# Agda's map (-_)
def v.neg(~C: Data, ~r: R.CRing<C>, n: Nat, u: Vec(C, n)) -> Vec(C, n):
  match n:
    case 0n:
      VNil{}
    case 1n+p:
      match u:
        case VCon{a, t}:
          VCon{R.cr.neg(~C, ~r, a), v.neg(~C, ~r, p, t)}

# Agda's updateAt f j (_+ x): add x to the entry at j
def v.upd(~C: Data, ~r: R.CRing<C>, n: Nat, u: Vec(C, n), j: Fin(n), x: C) -> Vec(C, n):
  match n:
    case 0n:
      match j:
    case 1n+p:
      match u j:
        case VCon{a, t} FZ{}:
          VCon{R.cr.add(~C, ~r, a, x), t}
        case VCon{a, t} FS{i}:
          VCon{a, v.upd(~C, ~r, p, t, i, x)}

# Agda's u [ j ]≔ x (updateAt j (const x)): the entry at j replaced by x
def v.set(~C: Data, n: Nat, u: Vec(C, n), j: Fin(n), x: C) -> Vec(C, n):
  match n:
    case 0n:
      match j:
    case 1n+p:
      match u j:
        case VCon{_, t} FZ{}:
          VCon{x, t}
        case VCon{a, t} FS{i}:
          VCon{a, v.set(~C, p, t, i, x)}

# i and j are different indices, as Data (so a proof of it can be used
# twice): Agda's i ≢ j, decided by the indices' shapes
def v.apart(n: Nat, i: Fin(n), j: Fin(n)) -> Data:
  match n:
    case 0n:
      match i:
    case 1n+p:
      match i j:
        case FZ{} FZ{}:
          Empty
        case FZ{} FS{_}:
          Unit
        case FS{_} FZ{}:
          Unit
        case FS{k} FS{l}:
          v.apart(p, k, l)

# Agda's updateAt-updates: (u [ j ]≔ x) j = x
def v.at_set_same(~C: Data, +n: Nat, +u: Vec(C, n), +j: Fin(n), +x: C) -> {v.at(C, n, v.set(~C, n, u, j, x), j) == x : C}:
  match n:
    case 0n:
      match j:
    case 1n+p:
      match u j:
        case VCon{+a, +t} FZ{}:
          {==}
        case VCon{+a, +t} FS{+i}:
          v.at_set_same(~C, p, t, i, x)

# Agda's updateAt-minimal: (u [ j ]≔ x) i = u i when i ≢ j
def v.at_set_other(~C: Data, +n: Nat, +u: Vec(C, n), +j: Fin(n), +x: C, +i: Fin(n), ap: v.apart(n, i, j)) -> {v.at(C, n, v.set(~C, n, u, j, x), i) == v.at(C, n, u, i) : C}:
  match n:
    case 0n:
      match j:
    case 1n+p:
      match u j i:
        case VCon{+a, +t} FZ{} FZ{}:
          Empty.absurd({x == a : C}, ap)
        case VCon{+a, +t} FZ{} FS{+k}:
          {==}
        case VCon{+a, +t} FS{+l} FZ{}:
          {==}
        case VCon{+a, +t} FS{+l} FS{+k}:
          v.at_set_other(~C, p, t, l, x, k, ap)

# Scalar's sum-++: sum (f ++ g) = sum f + sum g
def v.sum_app(~C: Data, ~r: R.CRing<C>, +m: Nat, +n: Nat, f: Vec(C, m), +g: Vec(C, n)) -> {v.sum(~C, ~r, Nat.add(m, n), v.app(~C, m, n, f, g)) == R.cr.add(~C, ~r, v.sum(~C, ~r, m, f), v.sum(~C, ~r, n, g)) : C}:
  match m:
    case 0n:
      match f:
        case VNil{}:
          +q = v.sum(~C, ~r, n, g)
          Equal.sym(C, R.cr.add(~C, ~r, R.cr.zero(~C, ~r), q), q, R.cr.add_idl(~C, ~r, q))
    case 1n+p:
      match f:
        case VCon{+a, +t}:
          +s = v.sum(~C, ~r, p, t)
          +q = v.sum(~C, ~r, n, g)
          +st = v.sum(~C, ~r, Nat.add(p, n), v.app(~C, p, n, t, g))
          %Equal.sym(C, R.cr.add(~C, ~r, R.cr.add(~C, ~r, a, s), q), R.cr.add(~C, ~r, a, R.cr.add(~C, ~r, s, q)), R.cr.add_assoc(~C, ~r, a, s, q)) : {R.cr.add(~C, ~r, a, st) == _ : C}
          %v.sum_app(~C, ~r, p, n, t, g) : {R.cr.add(~C, ~r, a, st) == R.cr.add(~C, ~r, a, _) : C}
          {==}

# a + x + y = a + y + x
def v.swap_r(~C: Data, ~r: R.CRing<C>, +a: C, +x: C, +y: C) -> {R.cr.add(~C, ~r, R.cr.add(~C, ~r, a, x), y) == R.cr.add(~C, ~r, R.cr.add(~C, ~r, a, y), x) : C}:
  %Equal.sym(C, R.cr.add(~C, ~r, R.cr.add(~C, ~r, a, y), x), R.cr.add(~C, ~r, a, R.cr.add(~C, ~r, y, x)), R.cr.add_assoc(~C, ~r, a, y, x)) : {R.cr.add(~C, ~r, R.cr.add(~C, ~r, a, x), y) == _ : C}
  %R.cr.add_comm(~C, ~r, x, y) : {R.cr.add(~C, ~r, R.cr.add(~C, ~r, a, x), y) == R.cr.add(~C, ~r, a, _) : C}
  R.cr.add_assoc(~C, ~r, a, x, y)

# Scalar's sum-updateAt-+: sum (updateAt f j (_+ x)) = sum f + x
def v.sum_upd(~C: Data, ~r: R.CRing<C>, +n: Nat, u: Vec(C, n), j: Fin(n), +x: C) -> {v.sum(~C, ~r, n, v.upd(~C, ~r, n, u, j, x)) == R.cr.add(~C, ~r, v.sum(~C, ~r, n, u), x) : C}:
  match n:
    case 0n:
      match j:
    case 1n+p:
      match u j:
        case VCon{+a, +t} FZ{}:
          v.swap_r(~C, ~r, a, x, v.sum(~C, ~r, p, t))
        case VCon{+a, +t} FS{+i}:
          +s = v.sum(~C, ~r, p, t)
          +su = v.sum(~C, ~r, p, v.upd(~C, ~r, p, t, i, x))
          %Equal.sym(C, R.cr.add(~C, ~r, R.cr.add(~C, ~r, a, s), x), R.cr.add(~C, ~r, a, R.cr.add(~C, ~r, s, x)), R.cr.add_assoc(~C, ~r, a, s, x)) : {R.cr.add(~C, ~r, a, su) == _ : C}
          %v.sum_upd(~C, ~r, p, t, i, x) : {R.cr.add(~C, ~r, a, su) == R.cr.add(~C, ~r, a, _) : C}
          {==}

# Scalar's sum-neg: sum (map -_ f) = - sum f
def v.sum_neg(~C: Data, ~r: R.CRing<C>, +n: Nat, u: Vec(C, n)) -> {v.sum(~C, ~r, n, v.neg(~C, ~r, n, u)) == R.cr.neg(~C, ~r, v.sum(~C, ~r, n, u)) : C}:
  match n:
    case 0n:
      match u:
        case VNil{}:
          Equal.sym(C, R.cr.neg(~C, ~r, R.cr.zero(~C, ~r)), R.cr.zero(~C, ~r), R.cr.neg_zero(~C, ~r))
    case 1n+p:
      match u:
        case VCon{+a, +t}:
          +s = v.sum(~C, ~r, p, t)
          +na = R.cr.neg(~C, ~r, a)
          +ns = R.cr.neg(~C, ~r, s)
          +sn = v.sum(~C, ~r, p, v.neg(~C, ~r, p, t))
          %Equal.sym(C, R.cr.neg(~C, ~r, R.cr.add(~C, ~r, a, s)), R.cr.add(~C, ~r, ns, na), R.cr.neg_add(~C, ~r, a, s)) : {R.cr.add(~C, ~r, na, sn) == _ : C}
          %R.cr.add_comm(~C, ~r, na, ns) : {R.cr.add(~C, ~r, na, sn) == _ : C}
          %v.sum_neg(~C, ~r, p, t) : {R.cr.add(~C, ~r, na, sn) == R.cr.add(~C, ~r, na, _) : C}
          {==}

# Agda's zipWith _+_
def v.add(~C: Data, ~r: R.CRing<C>, n: Nat, u: Vec(C, n), w: Vec(C, n)) -> Vec(C, n):
  match n:
    case 0n:
      VNil{}
    case 1n+p:
      match u w:
        case VCon{a, t} VCon{b, s}:
          VCon{R.cr.add(~C, ~r, a, b), v.add(~C, ~r, p, t, s)}

# Agda's zipWith _*_
def v.mul(~C: Data, ~r: R.CRing<C>, n: Nat, u: Vec(C, n), w: Vec(C, n)) -> Vec(C, n):
  match n:
    case 0n:
      VNil{}
    case 1n+p:
      match u w:
        case VCon{a, t} VCon{b, s}:
          VCon{R.cr.mul(~C, ~r, a, b), v.mul(~C, ~r, p, t, s)}

# Agda's map (c *_)
def v.scale(~C: Data, ~r: R.CRing<C>, +c: C, n: Nat, u: Vec(C, n)) -> Vec(C, n):
  match n:
    case 0n:
      VNil{}
    case 1n+p:
      match u:
        case VCon{a, t}:
          VCon{R.cr.mul(~C, ~r, c, a), v.scale(~C, ~r, c, p, t)}

# two vectors with equal heads and equal tails are equal
def v.cons_eq(-C: Data, -p: Nat, -a: C, -b: C, -t: Vec(C, p), -s: Vec(C, p), e: {a == b : C}, k: {t == s : Vec(C, p)}) -> {VCon{a, t} == VCon{b, s} : Vec(C, 1n+p)}:
  %e : {VCon{a, t} == VCon{_, s} : Vec(C, 1n+p)}
  %k : {VCon{a, t} == VCon{a, _} : Vec(C, 1n+p)}
  {==}

# Agda's sum-replicate-zero: sum (replicate n 0#) = 0#
def v.sum_zero(~C: Data, ~r: R.CRing<C>, +n: Nat) -> {v.sum(~C, ~r, n, v.rep(~C, n, R.cr.zero(~C, ~r))) == R.cr.zero(~C, ~r) : C}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      +z = R.cr.zero(~C, ~r)
      %Equal.sym(C, v.sum(~C, ~r, p, v.rep(~C, p, z)), z, v.sum_zero(~C, ~r, p)) : {R.cr.add(~C, ~r, z, _) == z : C}
      R.cr.add_idl(~C, ~r, z)

# Agda's ∑-distrib-+: sum (f + g) = sum f + sum g
def v.sum_distrib(~C: Data, ~r: R.CRing<C>, +n: Nat, +u: Vec(C, n), +w: Vec(C, n)) -> {v.sum(~C, ~r, n, v.add(~C, ~r, n, u, w)) == R.cr.add(~C, ~r, v.sum(~C, ~r, n, u), v.sum(~C, ~r, n, w)) : C}:
  match n:
    case 0n:
      +z = R.cr.zero(~C, ~r)
      Equal.sym(C, R.cr.add(~C, ~r, z, z), z, R.cr.add_idl(~C, ~r, z))
    case 1n+p:
      match u w:
        case VCon{+a, +t} VCon{+b, +s}:
          +st = v.sum(~C, ~r, p, t)
          +ss = v.sum(~C, ~r, p, s)
          %Equal.sym(C, v.sum(~C, ~r, p, v.add(~C, ~r, p, t, s)), R.cr.add(~C, ~r, st, ss), v.sum_distrib(~C, ~r, p, t, s)) : {R.cr.add(~C, ~r, R.cr.add(~C, ~r, a, b), _) == R.cr.add(~C, ~r, R.cr.add(~C, ~r, a, st), R.cr.add(~C, ~r, b, ss)) : C}
          R.cr.add_ex(~C, ~r, a, b, st, ss)

# Agda's *-distribˡ-sum: c * sum f = sum (c * f i)
def v.mul_distrib_sum(~C: Data, ~r: R.CRing<C>, +c: C, +n: Nat, +u: Vec(C, n)) -> {R.cr.mul(~C, ~r, c, v.sum(~C, ~r, n, u)) == v.sum(~C, ~r, n, v.scale(~C, ~r, c, n, u)) : C}:
  match n:
    case 0n:
      R.cr.zero_r(~C, ~r, c)
    case 1n+p:
      match u:
        case VCon{+a, +t}:
          +st = v.sum(~C, ~r, p, t)
          %v.mul_distrib_sum(~C, ~r, c, p, t) : {R.cr.mul(~C, ~r, c, R.cr.add(~C, ~r, a, st)) == R.cr.add(~C, ~r, R.cr.mul(~C, ~r, c, a), _) : C}
          R.cr.distl(~C, ~r, c, a, st)

# The vectors of length n form a module over the ring: the laws, entrywise.

# 0 + u = u
def v.add_idl(~C: Data, ~r: R.CRing<C>, +n: Nat, +u: Vec(C, n)) -> {v.add(~C, ~r, n, v.rep(~C, n, R.cr.zero(~C, ~r)), u) == u : Vec(C, n)}:
  match n:
    case 0n:
      match u:
        case VNil{}:
          {==}
    case 1n+p:
      match u:
        case VCon{+a, +t}:
          v.cons_eq(C, p, R.cr.add(~C, ~r, R.cr.zero(~C, ~r), a), a, v.add(~C, ~r, p, v.rep(~C, p, R.cr.zero(~C, ~r)), t), t,
            R.cr.add_idl(~C, ~r, a), v.add_idl(~C, ~r, p, t))

# u + 0 = u
def v.add_idr(~C: Data, ~r: R.CRing<C>, +n: Nat, +u: Vec(C, n)) -> {v.add(~C, ~r, n, u, v.rep(~C, n, R.cr.zero(~C, ~r))) == u : Vec(C, n)}:
  match n:
    case 0n:
      match u:
        case VNil{}:
          {==}
    case 1n+p:
      match u:
        case VCon{+a, +t}:
          v.cons_eq(C, p, R.cr.add(~C, ~r, a, R.cr.zero(~C, ~r)), a, v.add(~C, ~r, p, t, v.rep(~C, p, R.cr.zero(~C, ~r))), t,
            R.cr.add_idr(~C, ~r, a), v.add_idr(~C, ~r, p, t))

# u + w = w + u
def v.add_comm(~C: Data, ~r: R.CRing<C>, +n: Nat, +u: Vec(C, n), +w: Vec(C, n)) -> {v.add(~C, ~r, n, u, w) == v.add(~C, ~r, n, w, u) : Vec(C, n)}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match u w:
        case VCon{+a, +t} VCon{+b, +s}:
          v.cons_eq(C, p, R.cr.add(~C, ~r, a, b), R.cr.add(~C, ~r, b, a), v.add(~C, ~r, p, t, s), v.add(~C, ~r, p, s, t),
            R.cr.add_comm(~C, ~r, a, b), v.add_comm(~C, ~r, p, t, s))

# (u + w) + x = u + (w + x)
def v.add_assoc(~C: Data, ~r: R.CRing<C>, +n: Nat, +u: Vec(C, n), +w: Vec(C, n), +x: Vec(C, n)) -> {v.add(~C, ~r, n, v.add(~C, ~r, n, u, w), x) == v.add(~C, ~r, n, u, v.add(~C, ~r, n, w, x)) : Vec(C, n)}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match u w x:
        case VCon{+a, +t} VCon{+b, +s} VCon{+c, +q}:
          v.cons_eq(C, p, R.cr.add(~C, ~r, R.cr.add(~C, ~r, a, b), c), R.cr.add(~C, ~r, a, R.cr.add(~C, ~r, b, c)),
            v.add(~C, ~r, p, v.add(~C, ~r, p, t, s), q), v.add(~C, ~r, p, t, v.add(~C, ~r, p, s, q)),
            R.cr.add_assoc(~C, ~r, a, b, c), v.add_assoc(~C, ~r, p, t, s, q))

# (u + x) + y = (u + y) + x
def v.add_swap_r(~C: Data, ~r: R.CRing<C>, +n: Nat, +u: Vec(C, n), +x: Vec(C, n), +y: Vec(C, n)) -> {v.add(~C, ~r, n, v.add(~C, ~r, n, u, x), y) == v.add(~C, ~r, n, v.add(~C, ~r, n, u, y), x) : Vec(C, n)}:
  Equal.trans(Vec(C, n), v.add(~C, ~r, n, v.add(~C, ~r, n, u, x), y), v.add(~C, ~r, n, u, v.add(~C, ~r, n, x, y)), v.add(~C, ~r, n, v.add(~C, ~r, n, u, y), x),
    v.add_assoc(~C, ~r, n, u, x, y),
    Equal.trans(Vec(C, n), v.add(~C, ~r, n, u, v.add(~C, ~r, n, x, y)), v.add(~C, ~r, n, u, v.add(~C, ~r, n, y, x)), v.add(~C, ~r, n, v.add(~C, ~r, n, u, y), x),
      Equal.cong(Vec(C, n), Vec(C, n), z => v.add(~C, ~r, n, u, z), v.add(~C, ~r, n, x, y), v.add(~C, ~r, n, y, x), v.add_comm(~C, ~r, n, x, y)),
      Equal.sym(Vec(C, n), v.add(~C, ~r, n, v.add(~C, ~r, n, u, y), x), v.add(~C, ~r, n, u, v.add(~C, ~r, n, y, x)), v.add_assoc(~C, ~r, n, u, y, x))))

# - u + u = 0
def v.neg_invl(~C: Data, ~r: R.CRing<C>, +n: Nat, +u: Vec(C, n)) -> {v.add(~C, ~r, n, v.neg(~C, ~r, n, u), u) == v.rep(~C, n, R.cr.zero(~C, ~r)) : Vec(C, n)}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match u:
        case VCon{+a, +t}:
          v.cons_eq(C, p, R.cr.add(~C, ~r, R.cr.neg(~C, ~r, a), a), R.cr.zero(~C, ~r), v.add(~C, ~r, p, v.neg(~C, ~r, p, t), t), v.rep(~C, p, R.cr.zero(~C, ~r)),
            R.cr.neg_invl(~C, ~r, a), v.neg_invl(~C, ~r, p, t))

# u + - u = 0
def v.neg_invr(~C: Data, ~r: R.CRing<C>, +n: Nat, +u: Vec(C, n)) -> {v.add(~C, ~r, n, u, v.neg(~C, ~r, n, u)) == v.rep(~C, n, R.cr.zero(~C, ~r)) : Vec(C, n)}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match u:
        case VCon{+a, +t}:
          v.cons_eq(C, p, R.cr.add(~C, ~r, a, R.cr.neg(~C, ~r, a)), R.cr.zero(~C, ~r), v.add(~C, ~r, p, t, v.neg(~C, ~r, p, t)), v.rep(~C, p, R.cr.zero(~C, ~r)),
            R.cr.neg_invr(~C, ~r, a), v.neg_invr(~C, ~r, p, t))

# (u + w) + (x + y) = (u + x) + (w + y)
def v.add_ex(~C: Data, ~r: R.CRing<C>, +n: Nat, +u: Vec(C, n), +w: Vec(C, n), +x: Vec(C, n), +y: Vec(C, n)) -> {v.add(~C, ~r, n, v.add(~C, ~r, n, u, w), v.add(~C, ~r, n, x, y)) == v.add(~C, ~r, n, v.add(~C, ~r, n, u, x), v.add(~C, ~r, n, w, y)) : Vec(C, n)}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match u w x y:
        case VCon{+a, +t} VCon{+b, +s} VCon{+c, +q} VCon{+d, +o}:
          v.cons_eq(C, p, R.cr.add(~C, ~r, R.cr.add(~C, ~r, a, b), R.cr.add(~C, ~r, c, d)), R.cr.add(~C, ~r, R.cr.add(~C, ~r, a, c), R.cr.add(~C, ~r, b, d)),
            v.add(~C, ~r, p, v.add(~C, ~r, p, t, s), v.add(~C, ~r, p, q, o)), v.add(~C, ~r, p, v.add(~C, ~r, p, t, q), v.add(~C, ~r, p, s, o)),
            R.cr.add_ex(~C, ~r, a, b, c, d), v.add_ex(~C, ~r, p, t, s, q, o))

# 0 u = 0
def v.scale_zero_l(~C: Data, ~r: R.CRing<C>, +n: Nat, +u: Vec(C, n)) -> {v.scale(~C, ~r, R.cr.zero(~C, ~r), n, u) == v.rep(~C, n, R.cr.zero(~C, ~r)) : Vec(C, n)}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match u:
        case VCon{+a, +t}:
          v.cons_eq(C, p, R.cr.mul(~C, ~r, R.cr.zero(~C, ~r), a), R.cr.zero(~C, ~r), v.scale(~C, ~r, R.cr.zero(~C, ~r), p, t), v.rep(~C, p, R.cr.zero(~C, ~r)),
            R.cr.zero_l(~C, ~r, a), v.scale_zero_l(~C, ~r, p, t))

# c 0 = 0
def v.scale_zero_r(~C: Data, ~r: R.CRing<C>, +c: C, +n: Nat) -> {v.scale(~C, ~r, c, n, v.rep(~C, n, R.cr.zero(~C, ~r))) == v.rep(~C, n, R.cr.zero(~C, ~r)) : Vec(C, n)}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      v.cons_eq(C, p, R.cr.mul(~C, ~r, c, R.cr.zero(~C, ~r)), R.cr.zero(~C, ~r), v.scale(~C, ~r, c, p, v.rep(~C, p, R.cr.zero(~C, ~r))), v.rep(~C, p, R.cr.zero(~C, ~r)),
        R.cr.zero_r(~C, ~r, c), v.scale_zero_r(~C, ~r, c, p))

# 1 u = u
def v.scale_one(~C: Data, ~r: R.CRing<C>, +n: Nat, +u: Vec(C, n)) -> {v.scale(~C, ~r, R.cr.one(~C, ~r), n, u) == u : Vec(C, n)}:
  match n:
    case 0n:
      match u:
        case VNil{}:
          {==}
    case 1n+p:
      match u:
        case VCon{+a, +t}:
          v.cons_eq(C, p, R.cr.mul(~C, ~r, R.cr.one(~C, ~r), a), a, v.scale(~C, ~r, R.cr.one(~C, ~r), p, t), t,
            R.cr.mul_idl(~C, ~r, a), v.scale_one(~C, ~r, p, t))

# (a + b) u = a u + b u
def v.scale_distr(~C: Data, ~r: R.CRing<C>, +a: C, +b: C, +n: Nat, +u: Vec(C, n)) -> {v.scale(~C, ~r, R.cr.add(~C, ~r, a, b), n, u) == v.add(~C, ~r, n, v.scale(~C, ~r, a, n, u), v.scale(~C, ~r, b, n, u)) : Vec(C, n)}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match u:
        case VCon{+x, +t}:
          v.cons_eq(C, p, R.cr.mul(~C, ~r, R.cr.add(~C, ~r, a, b), x), R.cr.add(~C, ~r, R.cr.mul(~C, ~r, a, x), R.cr.mul(~C, ~r, b, x)),
            v.scale(~C, ~r, R.cr.add(~C, ~r, a, b), p, t), v.add(~C, ~r, p, v.scale(~C, ~r, a, p, t), v.scale(~C, ~r, b, p, t)),
            R.cr.distr(~C, ~r, x, a, b), v.scale_distr(~C, ~r, a, b, p, t))

# c (u + w) = c u + c w
def v.scale_distl(~C: Data, ~r: R.CRing<C>, +c: C, +n: Nat, +u: Vec(C, n), +w: Vec(C, n)) -> {v.scale(~C, ~r, c, n, v.add(~C, ~r, n, u, w)) == v.add(~C, ~r, n, v.scale(~C, ~r, c, n, u), v.scale(~C, ~r, c, n, w)) : Vec(C, n)}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match u w:
        case VCon{+a, +t} VCon{+b, +s}:
          v.cons_eq(C, p, R.cr.mul(~C, ~r, c, R.cr.add(~C, ~r, a, b)), R.cr.add(~C, ~r, R.cr.mul(~C, ~r, c, a), R.cr.mul(~C, ~r, c, b)),
            v.scale(~C, ~r, c, p, v.add(~C, ~r, p, t, s)), v.add(~C, ~r, p, v.scale(~C, ~r, c, p, t), v.scale(~C, ~r, c, p, s)),
            R.cr.distl(~C, ~r, c, a, b), v.scale_distl(~C, ~r, c, p, t, s))

# (a b) u = a (b u)
def v.scale_assoc(~C: Data, ~r: R.CRing<C>, +a: C, +b: C, +n: Nat, +u: Vec(C, n)) -> {v.scale(~C, ~r, R.cr.mul(~C, ~r, a, b), n, u) == v.scale(~C, ~r, a, n, v.scale(~C, ~r, b, n, u)) : Vec(C, n)}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match u:
        case VCon{+x, +t}:
          v.cons_eq(C, p, R.cr.mul(~C, ~r, R.cr.mul(~C, ~r, a, b), x), R.cr.mul(~C, ~r, a, R.cr.mul(~C, ~r, b, x)),
            v.scale(~C, ~r, R.cr.mul(~C, ~r, a, b), p, t), v.scale(~C, ~r, a, p, v.scale(~C, ~r, b, p, t)),
            R.cr.mul_assoc(~C, ~r, a, b, x), v.scale_assoc(~C, ~r, a, b, p, t))

# (- a) u = - (a u)
def v.scale_negl(~C: Data, ~r: R.CRing<C>, +a: C, +n: Nat, +u: Vec(C, n)) -> {v.scale(~C, ~r, R.cr.neg(~C, ~r, a), n, u) == v.neg(~C, ~r, n, v.scale(~C, ~r, a, n, u)) : Vec(C, n)}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match u:
        case VCon{+x, +t}:
          v.cons_eq(C, p, R.cr.mul(~C, ~r, R.cr.neg(~C, ~r, a), x), R.cr.neg(~C, ~r, R.cr.mul(~C, ~r, a, x)),
            v.scale(~C, ~r, R.cr.neg(~C, ~r, a), p, t), v.neg(~C, ~r, p, v.scale(~C, ~r, a, p, t)),
            R.cr.neg_mul_l(~C, ~r, a, x), v.scale_negl(~C, ~r, a, p, t))

# a (- u) = - (a u)
def v.scale_negr(~C: Data, ~r: R.CRing<C>, +a: C, +n: Nat, +u: Vec(C, n)) -> {v.scale(~C, ~r, a, n, v.neg(~C, ~r, n, u)) == v.neg(~C, ~r, n, v.scale(~C, ~r, a, n, u)) : Vec(C, n)}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match u:
        case VCon{+x, +t}:
          v.cons_eq(C, p, R.cr.mul(~C, ~r, a, R.cr.neg(~C, ~r, x)), R.cr.neg(~C, ~r, R.cr.mul(~C, ~r, a, x)),
            v.scale(~C, ~r, a, p, v.neg(~C, ~r, p, t)), v.neg(~C, ~r, p, v.scale(~C, ~r, a, p, t)),
            R.cr.neg_mul_r(~C, ~r, a, x), v.scale_negr(~C, ~r, a, p, t))

# - (u + w) = - u + - w
def v.neg_addv(~C: Data, ~r: R.CRing<C>, +n: Nat, +u: Vec(C, n), +w: Vec(C, n)) -> {v.neg(~C, ~r, n, v.add(~C, ~r, n, u, w)) == v.add(~C, ~r, n, v.neg(~C, ~r, n, u), v.neg(~C, ~r, n, w)) : Vec(C, n)}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match u w:
        case VCon{+a, +t} VCon{+b, +s}:
          +na = R.cr.neg(~C, ~r, a)
          +nb = R.cr.neg(~C, ~r, b)
          v.cons_eq(C, p, R.cr.neg(~C, ~r, R.cr.add(~C, ~r, a, b)), R.cr.add(~C, ~r, na, nb),
            v.neg(~C, ~r, p, v.add(~C, ~r, p, t, s)), v.add(~C, ~r, p, v.neg(~C, ~r, p, t), v.neg(~C, ~r, p, s)),
            Equal.trans(C, R.cr.neg(~C, ~r, R.cr.add(~C, ~r, a, b)), R.cr.add(~C, ~r, nb, na), R.cr.add(~C, ~r, na, nb),
              R.cr.neg_add(~C, ~r, a, b), R.cr.add_comm(~C, ~r, nb, na)),
            v.neg_addv(~C, ~r, p, t, s))

# Entries of the entrywise operations: Agda's vectors are functions, so these
# hold there by definition.

# replicate n x i = x
def v.at_rep(~C: Data, +n: Nat, +x: C, +i: Fin(n)) -> {v.at(C, n, v.rep(~C, n, x), i) == x : C}:
  match n:
    case 0n:
      match i:
    case 1n+p:
      match i:
        case FZ{}:
          {==}
        case FS{+j}:
          v.at_rep(~C, p, x, j)

# (u + w) i = u i + w i
def v.at_add(~C: Data, ~r: R.CRing<C>, +n: Nat, +u: Vec(C, n), +w: Vec(C, n), +i: Fin(n)) -> {v.at(C, n, v.add(~C, ~r, n, u, w), i) == R.cr.add(~C, ~r, v.at(C, n, u, i), v.at(C, n, w, i)) : C}:
  match n:
    case 0n:
      match i:
    case 1n+p:
      match u w i:
        case VCon{+a, +t} VCon{+b, +s} FZ{}:
          {==}
        case VCon{+a, +t} VCon{+b, +s} FS{+j}:
          v.at_add(~C, ~r, p, t, s, j)

# (u * w) i = u i * w i
def v.at_mul(~C: Data, ~r: R.CRing<C>, +n: Nat, +u: Vec(C, n), +w: Vec(C, n), +i: Fin(n)) -> {v.at(C, n, v.mul(~C, ~r, n, u, w), i) == R.cr.mul(~C, ~r, v.at(C, n, u, i), v.at(C, n, w, i)) : C}:
  match n:
    case 0n:
      match i:
    case 1n+p:
      match u w i:
        case VCon{+a, +t} VCon{+b, +s} FZ{}:
          {==}
        case VCon{+a, +t} VCon{+b, +s} FS{+j}:
          v.at_mul(~C, ~r, p, t, s, j)

# (c u) i = c * u i
def v.at_scale(~C: Data, ~r: R.CRing<C>, +c: C, +n: Nat, +u: Vec(C, n), +i: Fin(n)) -> {v.at(C, n, v.scale(~C, ~r, c, n, u), i) == R.cr.mul(~C, ~r, c, v.at(C, n, u, i)) : C}:
  match n:
    case 0n:
      match i:
    case 1n+p:
      match u i:
        case VCon{+a, +t} FZ{}:
          {==}
        case VCon{+a, +t} FS{+j}:
          v.at_scale(~C, ~r, c, p, t, j)

# (- u) i = - u i
def v.at_neg(~C: Data, ~r: R.CRing<C>, +n: Nat, +u: Vec(C, n), +i: Fin(n)) -> {v.at(C, n, v.neg(~C, ~r, n, u), i) == R.cr.neg(~C, ~r, v.at(C, n, u, i)) : C}:
  match n:
    case 0n:
      match i:
    case 1n+p:
      match u i:
        case VCon{+a, +t} FZ{}:
          {==}
        case VCon{+a, +t} FS{+j}:
          v.at_neg(~C, ~r, p, t, j)

# Agda's map f: a template, so f may be any closed function, called once per
# entry
def v.map(~A: Data, ~B: Data, ~f: A -> B, n: Nat, u: Vec(A, n)) -> Vec(B, n):
  match n:
    case 0n:
      VNil{}
    case 1n+p:
      match u:
        case VCon{a, t}:
          VCon{f(a), v.map(~A, ~B, ~f, p, t)}

# map f (u ++ w) = map f u ++ map f w
def v.map_app(~A: Data, ~B: Data, ~f: A -> B, +m: Nat, +n: Nat, u: Vec(A, m), +w: Vec(A, n)) -> {v.map(~A, ~B, ~f, Nat.add(m, n), v.app(~A, m, n, u, w)) == v.app(~B, m, n, v.map(~A, ~B, ~f, m, u), v.map(~A, ~B, ~f, n, w)) : Vec(B, Nat.add(m, n))}:
  match m:
    case 0n:
      match u:
        case VNil{}:
          {==}
    case 1n+p:
      match u:
        case VCon{+a, +t}:
          v.cons_eq(B, Nat.add(p, n), f(a), f(a), v.map(~A, ~B, ~f, Nat.add(p, n), v.app(~A, p, n, t, w)), v.app(~B, p, n, v.map(~A, ~B, ~f, p, t), v.map(~A, ~B, ~f, n, w)),
            {==}, v.map_app(~A, ~B, ~f, p, n, t, w))

# zipWith _*_ (u ++ u2) (w ++ w2) = zipWith _*_ u w ++ zipWith _*_ u2 w2
def v.mul_app(~C: Data, ~r: R.CRing<C>, +m: Nat, +n: Nat, u: Vec(C, m), +u2: Vec(C, n), w: Vec(C, m), +w2: Vec(C, n)) -> {v.mul(~C, ~r, Nat.add(m, n), v.app(~C, m, n, u, u2), v.app(~C, m, n, w, w2)) == v.app(~C, m, n, v.mul(~C, ~r, m, u, w), v.mul(~C, ~r, n, u2, w2)) : Vec(C, Nat.add(m, n))}:
  match m:
    case 0n:
      match u w:
        case VNil{} VNil{}:
          {==}
    case 1n+p:
      match u w:
        case VCon{+a, +t} VCon{+b, +s}:
          v.cons_eq(C, Nat.add(p, n), R.cr.mul(~C, ~r, a, b), R.cr.mul(~C, ~r, a, b),
            v.mul(~C, ~r, Nat.add(p, n), v.app(~C, p, n, t, u2), v.app(~C, p, n, s, w2)), v.app(~C, p, n, v.mul(~C, ~r, p, t, s), v.mul(~C, ~r, n, u2, w2)),
            {==}, v.mul_app(~C, ~r, p, n, t, u2, s, w2))

# Permutations. Agda's Permutation n n is a bijection of Fin n; here one is
# its code: where the first entry goes, then a permutation of the rest. Every
# bijection has exactly one such code (n! of them), and rearranging by it is
# inserting each entry at its place.
type Perm.Nil is Data:
  PNil{}

type Perm.Con<-p: Nat> is Data:
  PCon{j: Fin(1n+p), rest: Perm(p)}

def Perm(n: Nat) -> Data:
  match n:
    case 0n:
      Perm.Nil
    case 1n+p:
      Perm.Con<p>

# a inserted before entry j of u
def v.ins(~C: Data, n: Nat, j: Fin(1n+n), a: C, u: Vec(C, n)) -> Vec(C, 1n+n):
  match n:
    case 0n:
      match j:
        case FZ{}:
          VCon{a, VNil{}}
        case FS{e}:
          match e:
    case 1n+q:
      match j:
        case FZ{}:
          VCon{a, u}
        case FS{k}:
          match u:
            case VCon{b, t}:
              VCon{b, v.ins(~C, q, k, a, t)}

# Agda's rearrange (π ⟨$⟩ʳ_)
def v.perm(~C: Data, +n: Nat, pi: Perm(n), u: Vec(C, n)) -> Vec(C, n):
  match n:
    case 0n:
      VNil{}
    case 1n+p:
      match pi u:
        case PCon{j, rest} VCon{a, t}:
          v.ins(~C, p, j, a, v.perm(~C, p, rest, t))

# sum (insert a at j into u) = a + sum u
def v.sum_ins(~C: Data, ~r: R.CRing<C>, +n: Nat, +j: Fin(1n+n), +a: C, +u: Vec(C, n)) -> {v.sum(~C, ~r, 1n+n, v.ins(~C, n, j, a, u)) == R.cr.add(~C, ~r, a, v.sum(~C, ~r, n, u)) : C}:
  match n:
    case 0n:
      match j:
        case FZ{}:
          {==}
        case FS{e}:
          match e:
    case 1n+q:
      match j:
        case FZ{}:
          {==}
        case FS{+k}:
          match u:
            case VCon{+b, +t}:
              +st = v.sum(~C, ~r, q, t)
              Equal.trans(C, R.cr.add(~C, ~r, b, v.sum(~C, ~r, 1n+q, v.ins(~C, q, k, a, t))), R.cr.add(~C, ~r, b, R.cr.add(~C, ~r, a, st)), R.cr.add(~C, ~r, a, R.cr.add(~C, ~r, b, st)),
                Equal.cong(C, C, y => R.cr.add(~C, ~r, b, y), v.sum(~C, ~r, 1n+q, v.ins(~C, q, k, a, t)), R.cr.add(~C, ~r, a, st), v.sum_ins(~C, ~r, q, k, a, t)),
                R.cr.add_swap(~C, ~r, b, a, st))

# Agda's ∑-permute: sum (rearrange π u) = sum u
def v.sum_perm(~C: Data, ~r: R.CRing<C>, +n: Nat, +pi: Perm(n), +u: Vec(C, n)) -> {v.sum(~C, ~r, n, v.perm(~C, n, pi, u)) == v.sum(~C, ~r, n, u) : C}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match pi u:
        case PCon{+j, +rest} VCon{+a, +t}:
          +pt = v.perm(~C, p, rest, t)
          Equal.trans(C, v.sum(~C, ~r, 1n+p, v.ins(~C, p, j, a, pt)), R.cr.add(~C, ~r, a, v.sum(~C, ~r, p, pt)), R.cr.add(~C, ~r, a, v.sum(~C, ~r, p, t)),
            v.sum_ins(~C, ~r, p, j, a, pt),
            Equal.cong(C, C, y => R.cr.add(~C, ~r, a, y), v.sum(~C, ~r, p, pt), v.sum(~C, ~r, p, t), v.sum_perm(~C, ~r, p, rest, t)))

# inserting at the same place commutes with zipWith _*_
def v.mul_ins(~C: Data, ~r: R.CRing<C>, +n: Nat, +j: Fin(1n+n), +a: C, +b: C, +u: Vec(C, n), +w: Vec(C, n)) -> {v.mul(~C, ~r, 1n+n, v.ins(~C, n, j, a, u), v.ins(~C, n, j, b, w)) == v.ins(~C, n, j, R.cr.mul(~C, ~r, a, b), v.mul(~C, ~r, n, u, w)) : Vec(C, 1n+n)}:
  match n:
    case 0n:
      match j:
        case FZ{}:
          {==}
        case FS{e}:
          match e:
    case 1n+q:
      match j:
        case FZ{}:
          {==}
        case FS{+k}:
          match u w:
            case VCon{+c, +t} VCon{+d, +s}:
              v.cons_eq(C, 1n+q, R.cr.mul(~C, ~r, c, d), R.cr.mul(~C, ~r, c, d), v.mul(~C, ~r, 1n+q, v.ins(~C, q, k, a, t), v.ins(~C, q, k, b, s)), v.ins(~C, q, k, R.cr.mul(~C, ~r, a, b), v.mul(~C, ~r, q, t, s)),
                {==}, v.mul_ins(~C, ~r, q, k, a, b, t, s))

# rearranging commutes with zipWith _*_
def v.mul_perm(~C: Data, ~r: R.CRing<C>, +n: Nat, +pi: Perm(n), +u: Vec(C, n), +w: Vec(C, n)) -> {v.mul(~C, ~r, n, v.perm(~C, n, pi, u), v.perm(~C, n, pi, w)) == v.perm(~C, n, pi, v.mul(~C, ~r, n, u, w)) : Vec(C, n)}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match pi u w:
        case PCon{+j, +rest} VCon{+a, +t} VCon{+b, +s}:
          +pt = v.perm(~C, p, rest, t)
          +ps = v.perm(~C, p, rest, s)
          Equal.trans(Vec(C, 1n+p), v.mul(~C, ~r, 1n+p, v.ins(~C, p, j, a, pt), v.ins(~C, p, j, b, ps)), v.ins(~C, p, j, R.cr.mul(~C, ~r, a, b), v.mul(~C, ~r, p, pt, ps)), v.ins(~C, p, j, R.cr.mul(~C, ~r, a, b), v.perm(~C, p, rest, v.mul(~C, ~r, p, t, s))),
            v.mul_ins(~C, ~r, p, j, a, b, pt, ps),
            Equal.cong(Vec(C, p), Vec(C, 1n+p), y => v.ins(~C, p, j, R.cr.mul(~C, ~r, a, b), y), v.mul(~C, ~r, p, pt, ps), v.perm(~C, p, rest, v.mul(~C, ~r, p, t, s)), v.mul_perm(~C, ~r, p, rest, t, s)))

# Selecting entries: sel(J, b) i = b (J i), Agda's b ∘ J.
def v.sel(-C: Data, k: Nat, +m: Nat, J: Vec(Fin(m), k), +b: Vec(C, m)) -> Vec(C, k):
  match k:
    case 0n:
      VNil{}
    case 1n+q:
      match J:
        case VCon{j, Js}:
          VCon{v.at(C, m, b, j), v.sel(C, q, m, Js, b)}

# the entry i of a selection is the entry it selects: (b ∘ J) i = b (J i)
def v.at_sel(-C: Data, +k: Nat, +m: Nat, +J: Vec(Fin(m), k), +b: Vec(C, m), +i: Fin(k)) -> {v.at(C, k, v.sel(C, k, m, J, b), i) == v.at(C, m, b, v.at(Fin(m), k, J, i)) : C}:
  match k:
    case 0n:
      match i:
    case 1n+q:
      match J i:
        case VCon{+j, +Js} FZ{}:
          {==}
        case VCon{+j, +Js} FS{+i2}:
          v.at_sel(C, q, m, Js, b, i2)

# suc ∘ J
def v.fsmap(k: Nat, -m: Nat, J: Vec(Fin(m), k)) -> Vec(Fin(1n+m), k):
  match k:
    case 0n:
      VNil{}
    case 1n+q:
      match J:
        case VCon{j, Js}:
          VCon{FS{j}, v.fsmap(q, m, Js)}

# (suc ∘ J) j = suc (J j)
def v.at_fsmap(+k: Nat, -m: Nat, +J: Vec(Fin(m), k), +j: Fin(k)) -> {v.at(Fin(1n+m), k, v.fsmap(k, m, J), j) == FS{v.at(Fin(m), k, J, j)} : Fin(1n+m)}:
  match k:
    case 0n:
      match j:
    case 1n+q:
      match J j:
        case VCon{+i, +Js} FZ{}:
          {==}
        case VCon{+i, +Js} FS{+j2}:
          v.at_fsmap(q, m, Js, j2)

# Agda's allFin m: 0, 1, .., m - 1
def v.allfin(+m: Nat) -> Vec(Fin(m), m):
  match m:
    case 0n:
      VNil{}
    case 1n+p:
      VCon{FZ{}, v.fsmap(p, p, v.allfin(p))}

def v.sel_fs(-C: Data, +k: Nat, +m: Nat, +J: Vec(Fin(m), k), +a: C, +t: Vec(C, m)) -> {v.sel(C, k, 1n+m, v.fsmap(k, m, J), VCon{a, t}) == v.sel(C, k, m, J, t) : Vec(C, k)}:
  match k:
    case 0n:
      {==}
    case 1n+q:
      match J:
        case VCon{+j, +Js}:
          v.cons_eq(C, q, v.at(C, m, t, j), v.at(C, m, t, j), v.sel(C, q, 1n+m, v.fsmap(q, m, Js), VCon{a, t}), v.sel(C, q, m, Js, t), {==}, v.sel_fs(C, q, m, Js, a, t))

# selecting every index in order is the identity
def v.sel_all(-C: Data, +m: Nat, +b: Vec(C, m)) -> {v.sel(C, m, m, v.allfin(m), b) == b : Vec(C, m)}:
  match m:
    case 0n:
      match b:
        case VNil{}:
          {==}
    case 1n+p:
      match b:
        case VCon{+a, +t}:
          v.cons_eq(C, p, a, a, v.sel(C, p, 1n+p, v.fsmap(p, p, v.allfin(p)), VCon{a, t}), t, {==},
            Equal.trans(Vec(C, p), v.sel(C, p, 1n+p, v.fsmap(p, p, v.allfin(p)), VCon{a, t}), v.sel(C, p, p, v.allfin(p), t), t,
              v.sel_fs(C, p, p, v.allfin(p), a, t), v.sel_all(C, p, t)))

# Splitting a concatenation: the first m entries (Agda's j ↑ˡ n) ...
def v.take(~C: Data, m: Nat, n: Nat, u: Vec(C, Nat.add(m, n))) -> Vec(C, m):
  match m:
    case 0n:
      VNil{}
    case 1n+p:
      match u:
        case VCon{a, t}:
          VCon{a, v.take(~C, p, n, t)}

# ... and the last n (Agda's m ↑ʳ k)
def v.drop(~C: Data, m: Nat, n: Nat, u: Vec(C, Nat.add(m, n))) -> Vec(C, n):
  match m:
    case 0n:
      u
    case 1n+p:
      match u:
        case VCon{_, t}:
          v.drop(~C, p, n, t)

# Agda's join-splitAt: the two parts make the whole
def v.take_drop(~C: Data, +m: Nat, +n: Nat, +u: Vec(C, Nat.add(m, n))) -> {v.app(~C, m, n, v.take(~C, m, n, u), v.drop(~C, m, n, u)) == u : Vec(C, Nat.add(m, n))}:
  match m:
    case 0n:
      {==}
    case 1n+p:
      match u:
        case VCon{+a, +t}:
          v.cons_eq(C, Nat.add(p, n), a, a, v.app(~C, p, n, v.take(~C, p, n, t), v.drop(~C, p, n, t)), t, {==}, v.take_drop(~C, p, n, t))

# Agda's splitAt-↑ˡ: the first m entries of u ++ w are u ...
def v.take_app(~C: Data, +m: Nat, +n: Nat, u: Vec(C, m), +w: Vec(C, n)) -> {v.take(~C, m, n, v.app(~C, m, n, u, w)) == u : Vec(C, m)}:
  match m:
    case 0n:
      match u:
        case VNil{}:
          {==}
    case 1n+p:
      match u:
        case VCon{+a, +t}:
          v.cons_eq(C, p, a, a, v.take(~C, p, n, v.app(~C, p, n, t, w)), t, {==}, v.take_app(~C, p, n, t, w))

# ... and splitAt-↑ʳ: the rest is w
def v.drop_app(~C: Data, +m: Nat, +n: Nat, u: Vec(C, m), +w: Vec(C, n)) -> {v.drop(~C, m, n, v.app(~C, m, n, u, w)) == w : Vec(C, n)}:
  match m:
    case 0n:
      match u:
        case VNil{}:
          {==}
    case 1n+p:
      match u:
        case VCon{_, +t}:
          v.drop_app(~C, p, n, t, w)

# zipWith _+_ (u ++ u2) (w ++ w2) = zipWith _+_ u w ++ zipWith _+_ u2 w2
def v.add_app(~C: Data, ~r: R.CRing<C>, +m: Nat, +n: Nat, u: Vec(C, m), +u2: Vec(C, n), w: Vec(C, m), +w2: Vec(C, n)) -> {v.add(~C, ~r, Nat.add(m, n), v.app(~C, m, n, u, u2), v.app(~C, m, n, w, w2)) == v.app(~C, m, n, v.add(~C, ~r, m, u, w), v.add(~C, ~r, n, u2, w2)) : Vec(C, Nat.add(m, n))}:
  match m:
    case 0n:
      match u w:
        case VNil{} VNil{}:
          {==}
    case 1n+p:
      match u w:
        case VCon{+a, +t} VCon{+b, +s}:
          v.cons_eq(C, Nat.add(p, n), R.cr.add(~C, ~r, a, b), R.cr.add(~C, ~r, a, b),
            v.add(~C, ~r, Nat.add(p, n), v.app(~C, p, n, t, u2), v.app(~C, p, n, s, w2)), v.app(~C, p, n, v.add(~C, ~r, p, t, s), v.add(~C, ~r, n, u2, w2)),
            {==}, v.add_app(~C, ~r, p, n, t, u2, s, w2))

# c (u ++ u2) = c u ++ c u2
def v.scale_app(~C: Data, ~r: R.CRing<C>, +c: C, +m: Nat, +n: Nat, u: Vec(C, m), +u2: Vec(C, n)) -> {v.scale(~C, ~r, c, Nat.add(m, n), v.app(~C, m, n, u, u2)) == v.app(~C, m, n, v.scale(~C, ~r, c, m, u), v.scale(~C, ~r, c, n, u2)) : Vec(C, Nat.add(m, n))}:
  match m:
    case 0n:
      match u:
        case VNil{}:
          {==}
    case 1n+p:
      match u:
        case VCon{+a, +t}:
          v.cons_eq(C, Nat.add(p, n), R.cr.mul(~C, ~r, c, a), R.cr.mul(~C, ~r, c, a),
            v.scale(~C, ~r, c, Nat.add(p, n), v.app(~C, p, n, t, u2)), v.app(~C, p, n, v.scale(~C, ~r, c, p, t), v.scale(~C, ~r, c, n, u2)),
            {==}, v.scale_app(~C, ~r, c, p, n, t, u2))

# replicate (m + n) x = replicate m x ++ replicate n x
def v.rep_app(~C: Data, +m: Nat, +n: Nat, +x: C) -> {v.rep(~C, Nat.add(m, n), x) == v.app(~C, m, n, v.rep(~C, m, x), v.rep(~C, n, x)) : Vec(C, Nat.add(m, n))}:
  match m:
    case 0n:
      {==}
    case 1n+p:
      v.cons_eq(C, Nat.add(p, n), x, x, v.rep(~C, Nat.add(p, n), x), v.app(~C, p, n, v.rep(~C, p, x), v.rep(~C, n, x)), {==}, v.rep_app(~C, p, n, x))

# u + w = 0 makes u the negative of w
def v.neg_add_unique(~C: Data, ~r: R.CRing<C>, +n: Nat, +u: Vec(C, n), +w: Vec(C, n), e: {v.add(~C, ~r, n, u, w) == v.rep(~C, n, R.cr.zero(~C, ~r)) : Vec(C, n)}) -> {u == v.neg(~C, ~r, n, w) : Vec(C, n)}:
  +z = v.rep(~C, n, R.cr.zero(~C, ~r))
  +nw = v.neg(~C, ~r, n, w)
  Equal.trans(Vec(C, n), u, v.add(~C, ~r, n, u, z), nw,
    Equal.sym(Vec(C, n), v.add(~C, ~r, n, u, z), u, v.add_idr(~C, ~r, n, u)),
    Equal.trans(Vec(C, n), v.add(~C, ~r, n, u, z), v.add(~C, ~r, n, u, v.add(~C, ~r, n, w, nw)), nw,
      Equal.cong(Vec(C, n), Vec(C, n), x => v.add(~C, ~r, n, u, x), z, v.add(~C, ~r, n, w, nw), Equal.sym(Vec(C, n), v.add(~C, ~r, n, w, nw), z, v.neg_invr(~C, ~r, n, w))),
      Equal.trans(Vec(C, n), v.add(~C, ~r, n, u, v.add(~C, ~r, n, w, nw)), v.add(~C, ~r, n, v.add(~C, ~r, n, u, w), nw), nw,
        Equal.sym(Vec(C, n), v.add(~C, ~r, n, v.add(~C, ~r, n, u, w), nw), v.add(~C, ~r, n, u, v.add(~C, ~r, n, w, nw)), v.add_assoc(~C, ~r, n, u, w, nw)),
        Equal.trans(Vec(C, n), v.add(~C, ~r, n, v.add(~C, ~r, n, u, w), nw), v.add(~C, ~r, n, z, nw), nw,
          Equal.cong(Vec(C, n), Vec(C, n), x => v.add(~C, ~r, n, x, nw), v.add(~C, ~r, n, u, w), z, e),
          v.add_idl(~C, ~r, n, nw)))))

# every template above, at the one-element ring (the kernel wants a model)
def model.vec2() -> Vec(Unit, 2n):
  VCon{Unit{}, VCon{Unit{}, VNil{}}}

def model.id(x: Unit) -> Unit:
  x

def model.ops() -> List<Unit>:
  [v.sum(~Unit, ~R.model.ring(), 2n, model.vec2()),
   v.sum(~Unit, ~R.model.ring(), 2n, v.neg(~Unit, ~R.model.ring(), 2n, model.vec2())),
   v.sum(~Unit, ~R.model.ring(), 4n, v.app(~Unit, 2n, 2n, model.vec2(), model.vec2())),
   v.sum(~Unit, ~R.model.ring(), 2n, v.upd(~Unit, ~R.model.ring(), 2n, model.vec2(), FS{FZ{}}, Unit{})),
   v.sum(~Unit, ~R.model.ring(), 2n, v.rep(~Unit, 2n, Unit{})),
   v.at(Unit, 2n, model.vec2(), FZ{}),
   v.sum(~Unit, ~R.model.ring(), 2n, v.add(~Unit, ~R.model.ring(), 2n, model.vec2(), model.vec2())),
   v.sum(~Unit, ~R.model.ring(), 2n, v.mul(~Unit, ~R.model.ring(), 2n, model.vec2(), model.vec2())),
   v.sum(~Unit, ~R.model.ring(), 2n, v.scale(~Unit, ~R.model.ring(), Unit{}, 2n, model.vec2()))]

# every lemma above, at the model: the kernel checks each once for every
# ring, and wants an instance showing the ring it assumes can exist
def model.laws() -> Unit:
  +u = model.vec2()
  +e = {Unit{} : Unit}
  a1 = v.sum_app(~Unit, ~R.model.ring(), 2n, 2n, u, u)
  a2 = v.sum_upd(~Unit, ~R.model.ring(), 2n, u, FS{FZ{}}, e)
  a3 = v.sum_neg(~Unit, ~R.model.ring(), 2n, u)
  a4 = v.swap_r(~Unit, ~R.model.ring(), e, e, e)
  a5 = v.sum_zero(~Unit, ~R.model.ring(), 2n)
  a6 = v.sum_distrib(~Unit, ~R.model.ring(), 2n, u, u)
  a7 = v.mul_distrib_sum(~Unit, ~R.model.ring(), e, 2n, u)
  b1 = v.add_idl(~Unit, ~R.model.ring(), 2n, u)
  b2 = v.add_idr(~Unit, ~R.model.ring(), 2n, u)
  b3 = v.add_comm(~Unit, ~R.model.ring(), 2n, u, u)
  b4 = v.add_assoc(~Unit, ~R.model.ring(), 2n, u, u, u)
  b5 = v.neg_invl(~Unit, ~R.model.ring(), 2n, u)
  b6 = v.neg_invr(~Unit, ~R.model.ring(), 2n, u)
  b7 = v.add_ex(~Unit, ~R.model.ring(), 2n, u, u, u, u)
  c1 = v.scale_zero_l(~Unit, ~R.model.ring(), 2n, u)
  c2 = v.scale_zero_r(~Unit, ~R.model.ring(), e, 2n)
  c3 = v.scale_one(~Unit, ~R.model.ring(), 2n, u)
  c4 = v.scale_distr(~Unit, ~R.model.ring(), e, e, 2n, u)
  c5 = v.scale_distl(~Unit, ~R.model.ring(), e, 2n, u, u)
  c6 = v.scale_assoc(~Unit, ~R.model.ring(), e, e, 2n, u)
  c7 = v.scale_negl(~Unit, ~R.model.ring(), e, 2n, u)
  c8 = v.scale_negr(~Unit, ~R.model.ring(), e, 2n, u)
  c9 = v.neg_addv(~Unit, ~R.model.ring(), 2n, u, u)
  +i = {FS{FZ{}} : Fin(2n)}
  d1 = v.at_rep(~Unit, 2n, e, i)
  d2 = v.at_add(~Unit, ~R.model.ring(), 2n, u, u, i)
  d3 = v.at_mul(~Unit, ~R.model.ring(), 2n, u, u, i)
  d4 = v.at_scale(~Unit, ~R.model.ring(), e, 2n, u, i)
  d5 = v.at_neg(~Unit, ~R.model.ring(), 2n, u, i)
  d6 = v.map(~Unit, ~Unit, ~model.id, 2n, u)
  d7 = v.map_app(~Unit, ~Unit, ~model.id, 2n, 2n, u, u)
  d8 = v.mul_app(~Unit, ~R.model.ring(), 2n, 2n, u, u, u, u)
  +pi = {PCon{FS{FZ{}}, PCon{FZ{}, PNil{}}} : Perm(2n)}
  f1 = v.ins(~Unit, 2n, FZ{}, e, u)
  f2 = v.perm(~Unit, 2n, pi, u)
  f3 = v.sum_ins(~Unit, ~R.model.ring(), 2n, FS{FZ{}}, e, u)
  f4 = v.sum_perm(~Unit, ~R.model.ring(), 2n, pi, u)
  f5 = v.mul_ins(~Unit, ~R.model.ring(), 2n, FZ{}, e, e, u, u)
  f6 = v.mul_perm(~Unit, ~R.model.ring(), 2n, pi, u, u)
  g1 = v.take(~Unit, 1n, 1n, u)
  g2 = v.drop(~Unit, 1n, 1n, u)
  g3 = v.take_drop(~Unit, 1n, 1n, u)
  g4 = v.neg_add_unique(~Unit, ~R.model.ring(), 2n, u, u, {==})
  g5 = v.take_app(~Unit, 1n, 1n, VCon{e, VNil{}}, VCon{e, VNil{}})
  g6 = v.drop_app(~Unit, 1n, 1n, VCon{e, VNil{}}, VCon{e, VNil{}})
  g7 = v.add_app(~Unit, ~R.model.ring(), 1n, 1n, VCon{e, VNil{}}, VCon{e, VNil{}}, VCon{e, VNil{}}, VCon{e, VNil{}})
  g8 = v.scale_app(~Unit, ~R.model.ring(), e, 1n, 1n, VCon{e, VNil{}}, VCon{e, VNil{}})
  g9 = v.rep_app(~Unit, 1n, 1n, e)
  h1 = v.add_swap_r(~Unit, ~R.model.ring(), 2n, u, u, u)
  h2 = v.fin_nat(2n, FS{FZ{}})
  h3 = v.fin_clamp(1n, 5n)
  h4 = v.fin_mod(2n, 7n)
  k1 = v.set(~Unit, 2n, u, i, e)
  k2 = v.at_set_same(~Unit, 2n, u, i, e)
  k3 = v.at_set_other(~Unit, 2n, u, i, e, FZ{}, Unit{})
  k4 = v.apart(2n, FZ{}, i)
  k5 = v.at_sel(Unit, 2n, 2n, VCon{i, VCon{FZ{}, VNil{}}}, u, FZ{})
  k6 = v.at_fsmap(2n, 2n, VCon{i, VCon{FZ{}, VNil{}}}, i)
  Unit{}

def main() -> List<Unit>:
  model.laws() <> model.ops()
