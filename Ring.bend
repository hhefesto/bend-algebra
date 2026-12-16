import Base

# A commutative ring over propositional equality, as a template record:
# what Agda's standard library calls IsCommutativeRing _≡_ _+_ _*_ -_ 0# 1#,
# from the fewest axioms (one side of each law; commutativity gives the
# other). A lemma takes the carrier and the record as templates (~C, ~r),
# so it is checked once with both abstract (the kernel takes them as
# opaque constants) and holds in every commutative ring; the kernel also
# wants a model of each template a file uses: model.* at the end, the
# one-element ring.
type CRing<-C: Kind(&2)> is Type:
  CRing{
    zero: C,
    one: C,
    add: C -> C -> C,
    mul: C -> C -> C,
    neg: C -> C,
    add_assoc: @+a: C -> @+b: C -> @+c: C -> {add(add(a, b), c) == add(a, add(b, c)) : C},
    add_comm: @+a: C -> @+b: C -> {add(a, b) == add(b, a) : C},
    add_idl: @+a: C -> {add(zero, a) == a : C},
    neg_invl: @+a: C -> {add(neg(a), a) == zero : C},
    mul_assoc: @+a: C -> @+b: C -> @+c: C -> {mul(mul(a, b), c) == mul(a, mul(b, c)) : C},
    mul_comm: @+a: C -> @+b: C -> {mul(a, b) == mul(b, a) : C},
    mul_idl: @+a: C -> {mul(one, a) == a : C},
    distl: @+a: C -> @+b: C -> @+c: C -> {mul(a, add(b, c)) == add(mul(a, b), mul(a, c)) : C}
  }

# the record's fields

def CRing.zero(-C: Kind(&2), r: CRing<C>) -> C:
  match r:
    case CRing{zero, _, _, _, _, _, _, _, _, _, _, _, _}:
      zero

def CRing.one(-C: Kind(&2), r: CRing<C>) -> C:
  match r:
    case CRing{_, one, _, _, _, _, _, _, _, _, _, _, _}:
      one

def CRing.add(-C: Kind(&2), r: CRing<C>) -> C -> C -> C:
  match r:
    case CRing{_, _, add, _, _, _, _, _, _, _, _, _, _}:
      add

def CRing.mul(-C: Kind(&2), r: CRing<C>) -> C -> C -> C:
  match r:
    case CRing{_, _, _, mul, _, _, _, _, _, _, _, _, _}:
      mul

def CRing.neg(-C: Kind(&2), r: CRing<C>) -> C -> C:
  match r:
    case CRing{_, _, _, _, neg, _, _, _, _, _, _, _, _}:
      neg

def CRing.add_assoc(-C: Kind(&2), r: CRing<C>) -> @+a: C -> @+b: C -> @+c: C -> {CRing.add(C, r)(CRing.add(C, r)(a, b), c) == CRing.add(C, r)(a, CRing.add(C, r)(b, c)) : C}:
  match r:
    case CRing{_, _, _, _, _, add_assoc, _, _, _, _, _, _, _}:
      add_assoc

def CRing.add_comm(-C: Kind(&2), r: CRing<C>) -> @+a: C -> @+b: C -> {CRing.add(C, r)(a, b) == CRing.add(C, r)(b, a) : C}:
  match r:
    case CRing{_, _, _, _, _, _, add_comm, _, _, _, _, _, _}:
      add_comm

def CRing.add_idl(-C: Kind(&2), r: CRing<C>) -> @+a: C -> {CRing.add(C, r)(CRing.zero(C, r), a) == a : C}:
  match r:
    case CRing{_, _, _, _, _, _, _, add_idl, _, _, _, _, _}:
      add_idl

def CRing.neg_invl(-C: Kind(&2), r: CRing<C>) -> @+a: C -> {CRing.add(C, r)(CRing.neg(C, r)(a), a) == CRing.zero(C, r) : C}:
  match r:
    case CRing{_, _, _, _, _, _, _, _, neg_invl, _, _, _, _}:
      neg_invl

def CRing.mul_assoc(-C: Kind(&2), r: CRing<C>) -> @+a: C -> @+b: C -> @+c: C -> {CRing.mul(C, r)(CRing.mul(C, r)(a, b), c) == CRing.mul(C, r)(a, CRing.mul(C, r)(b, c)) : C}:
  match r:
    case CRing{_, _, _, _, _, _, _, _, _, mul_assoc, _, _, _}:
      mul_assoc

def CRing.mul_comm(-C: Kind(&2), r: CRing<C>) -> @+a: C -> @+b: C -> {CRing.mul(C, r)(a, b) == CRing.mul(C, r)(b, a) : C}:
  match r:
    case CRing{_, _, _, _, _, _, _, _, _, _, mul_comm, _, _}:
      mul_comm

def CRing.mul_idl(-C: Kind(&2), r: CRing<C>) -> @+a: C -> {CRing.mul(C, r)(CRing.one(C, r), a) == a : C}:
  match r:
    case CRing{_, _, _, _, _, _, _, _, _, _, _, mul_idl, _}:
      mul_idl

def CRing.distl(-C: Kind(&2), r: CRing<C>) -> @+a: C -> @+b: C -> @+c: C -> {CRing.mul(C, r)(a, CRing.add(C, r)(b, c)) == CRing.add(C, r)(CRing.mul(C, r)(a, b), CRing.mul(C, r)(a, c)) : C}:
  match r:
    case CRing{_, _, _, _, _, _, _, _, _, _, _, _, distl}:
      distl

# the operations, as templates

def cr.zero(~C: Kind(&2), ~r: CRing<C>) -> C:
  CRing.zero(C, r)

def cr.one(~C: Kind(&2), ~r: CRing<C>) -> C:
  CRing.one(C, r)

def cr.add(~C: Kind(&2), ~r: CRing<C>, a: C, b: C) -> C:
  CRing.add(C, r)(a, b)

def cr.mul(~C: Kind(&2), ~r: CRing<C>, a: C, b: C) -> C:
  CRing.mul(C, r)(a, b)

def cr.neg(~C: Kind(&2), ~r: CRing<C>, a: C) -> C:
  CRing.neg(C, r)(a)

# x - y = x + (- y)
def cr.sub(~C: Kind(&2), ~r: CRing<C>, a: C, b: C) -> C:
  cr.add(~C, ~r, a, cr.neg(~C, ~r, b))

# the axioms, at the templates

def cr.add_assoc(~C: Kind(&2), ~r: CRing<C>, +a: C, +b: C, +c: C) -> {cr.add(~C, ~r, cr.add(~C, ~r, a, b), c) == cr.add(~C, ~r, a, cr.add(~C, ~r, b, c)) : C}:
  CRing.add_assoc(C, r)(a, b, c)

def cr.add_comm(~C: Kind(&2), ~r: CRing<C>, +a: C, +b: C) -> {cr.add(~C, ~r, a, b) == cr.add(~C, ~r, b, a) : C}:
  CRing.add_comm(C, r)(a, b)

def cr.add_idl(~C: Kind(&2), ~r: CRing<C>, +a: C) -> {cr.add(~C, ~r, cr.zero(~C, ~r), a) == a : C}:
  CRing.add_idl(C, r)(a)

def cr.neg_invl(~C: Kind(&2), ~r: CRing<C>, +a: C) -> {cr.add(~C, ~r, cr.neg(~C, ~r, a), a) == cr.zero(~C, ~r) : C}:
  CRing.neg_invl(C, r)(a)

def cr.mul_assoc(~C: Kind(&2), ~r: CRing<C>, +a: C, +b: C, +c: C) -> {cr.mul(~C, ~r, cr.mul(~C, ~r, a, b), c) == cr.mul(~C, ~r, a, cr.mul(~C, ~r, b, c)) : C}:
  CRing.mul_assoc(C, r)(a, b, c)

def cr.mul_comm(~C: Kind(&2), ~r: CRing<C>, +a: C, +b: C) -> {cr.mul(~C, ~r, a, b) == cr.mul(~C, ~r, b, a) : C}:
  CRing.mul_comm(C, r)(a, b)

def cr.mul_idl(~C: Kind(&2), ~r: CRing<C>, +a: C) -> {cr.mul(~C, ~r, cr.one(~C, ~r), a) == a : C}:
  CRing.mul_idl(C, r)(a)

def cr.distl(~C: Kind(&2), ~r: CRing<C>, +a: C, +b: C, +c: C) -> {cr.mul(~C, ~r, a, cr.add(~C, ~r, b, c)) == cr.add(~C, ~r, cr.mul(~C, ~r, a, b), cr.mul(~C, ~r, a, c)) : C}:
  CRing.distl(C, r)(a, b, c)

# the other sides (Agda's +-identityʳ, -‿inverseʳ, *-identityʳ, distribʳ)

def cr.add_idr(~C: Kind(&2), ~r: CRing<C>, +a: C) -> {cr.add(~C, ~r, a, cr.zero(~C, ~r)) == a : C}:
  Equal.trans(C, cr.add(~C, ~r, a, cr.zero(~C, ~r)), cr.add(~C, ~r, cr.zero(~C, ~r), a), a,
    cr.add_comm(~C, ~r, a, cr.zero(~C, ~r)), cr.add_idl(~C, ~r, a))

def cr.neg_invr(~C: Kind(&2), ~r: CRing<C>, +a: C) -> {cr.add(~C, ~r, a, cr.neg(~C, ~r, a)) == cr.zero(~C, ~r) : C}:
  Equal.trans(C, cr.add(~C, ~r, a, cr.neg(~C, ~r, a)), cr.add(~C, ~r, cr.neg(~C, ~r, a), a), cr.zero(~C, ~r),
    cr.add_comm(~C, ~r, a, cr.neg(~C, ~r, a)), cr.neg_invl(~C, ~r, a))

def cr.mul_idr(~C: Kind(&2), ~r: CRing<C>, +a: C) -> {cr.mul(~C, ~r, a, cr.one(~C, ~r)) == a : C}:
  Equal.trans(C, cr.mul(~C, ~r, a, cr.one(~C, ~r)), cr.mul(~C, ~r, cr.one(~C, ~r), a), a,
    cr.mul_comm(~C, ~r, a, cr.one(~C, ~r)), cr.mul_idl(~C, ~r, a))

# (b + c) a = b a + c a
def cr.distr(~C: Kind(&2), ~r: CRing<C>, +a: C, +b: C, +c: C) -> {cr.mul(~C, ~r, cr.add(~C, ~r, b, c), a) == cr.add(~C, ~r, cr.mul(~C, ~r, b, a), cr.mul(~C, ~r, c, a)) : C}:
  %cr.mul_comm(~C, ~r, a, c) : {cr.mul(~C, ~r, cr.add(~C, ~r, b, c), a) == cr.add(~C, ~r, cr.mul(~C, ~r, b, a), _) : C}
  %cr.mul_comm(~C, ~r, a, b) : {cr.mul(~C, ~r, cr.add(~C, ~r, b, c), a) == cr.add(~C, ~r, _, cr.mul(~C, ~r, a, c)) : C}
  %cr.distl(~C, ~r, a, b, c) : {cr.mul(~C, ~r, cr.add(~C, ~r, b, c), a) == _ : C}
  cr.mul_comm(~C, ~r, cr.add(~C, ~r, b, c), a)

# a + b = a + c gives b = c
def cr.add_cancel_l(~C: Kind(&2), ~r: CRing<C>, +a: C, +b: C, +c: C, e: {cr.add(~C, ~r, a, b) == cr.add(~C, ~r, a, c) : C}) -> {b == c : C}:
  +na = cr.neg(~C, ~r, a)
  %cr.add_idl(~C, ~r, c) : {b == _ : C}
  %cr.add_idl(~C, ~r, b) : {_ == cr.add(~C, ~r, cr.zero(~C, ~r), c) : C}
  %cr.neg_invl(~C, ~r, a) : {cr.add(~C, ~r, _, b) == cr.add(~C, ~r, _, c) : C}
  %Equal.sym(C, cr.add(~C, ~r, cr.add(~C, ~r, na, a), b), cr.add(~C, ~r, na, cr.add(~C, ~r, a, b)), cr.add_assoc(~C, ~r, na, a, b)) : {_ == cr.add(~C, ~r, cr.add(~C, ~r, na, a), c) : C}
  %Equal.sym(C, cr.add(~C, ~r, cr.add(~C, ~r, na, a), c), cr.add(~C, ~r, na, cr.add(~C, ~r, a, c)), cr.add_assoc(~C, ~r, na, a, c)) : {cr.add(~C, ~r, na, cr.add(~C, ~r, a, b)) == _ : C}
  %e : {cr.add(~C, ~r, na, cr.add(~C, ~r, a, b)) == cr.add(~C, ~r, na, _) : C}
  {==}

# Agda's zeroˡ: 0 a = 0, from 0 a + 0 a = (0 + 0) a = 0 a = 0 a + 0
def cr.zero_l(~C: Kind(&2), ~r: CRing<C>, +a: C) -> {cr.mul(~C, ~r, cr.zero(~C, ~r), a) == cr.zero(~C, ~r) : C}:
  +z = cr.zero(~C, ~r)
  +za = cr.mul(~C, ~r, z, a)
  cr.add_cancel_l(~C, ~r, za, za, z,
    Equal.trans(C, cr.add(~C, ~r, za, za), cr.mul(~C, ~r, cr.add(~C, ~r, z, z), a), cr.add(~C, ~r, za, z),
      Equal.sym(C, cr.mul(~C, ~r, cr.add(~C, ~r, z, z), a), cr.add(~C, ~r, za, za), cr.distr(~C, ~r, a, z, z)),
      Equal.trans(C, cr.mul(~C, ~r, cr.add(~C, ~r, z, z), a), za, cr.add(~C, ~r, za, z),
        Equal.cong(C, C, x => cr.mul(~C, ~r, x, a), cr.add(~C, ~r, z, z), z, cr.add_idl(~C, ~r, z)),
        Equal.sym(C, cr.add(~C, ~r, za, z), za, cr.add_idr(~C, ~r, za)))))

# Agda's zeroʳ: a 0 = 0
def cr.zero_r(~C: Kind(&2), ~r: CRing<C>, +a: C) -> {cr.mul(~C, ~r, a, cr.zero(~C, ~r)) == cr.zero(~C, ~r) : C}:
  Equal.trans(C, cr.mul(~C, ~r, a, cr.zero(~C, ~r)), cr.mul(~C, ~r, cr.zero(~C, ~r), a), cr.zero(~C, ~r),
    cr.mul_comm(~C, ~r, a, cr.zero(~C, ~r)), cr.zero_l(~C, ~r, a))

# an inverse is the inverse: a + b = 0 gives b = - a
def cr.neg_unique(~C: Kind(&2), ~r: CRing<C>, +a: C, +b: C, e: {cr.add(~C, ~r, a, b) == cr.zero(~C, ~r) : C}) -> {b == cr.neg(~C, ~r, a) : C}:
  cr.add_cancel_l(~C, ~r, a, b, cr.neg(~C, ~r, a),
    Equal.trans(C, cr.add(~C, ~r, a, b), cr.zero(~C, ~r), cr.add(~C, ~r, a, cr.neg(~C, ~r, a)),
      e, Equal.sym(C, cr.add(~C, ~r, a, cr.neg(~C, ~r, a)), cr.zero(~C, ~r), cr.neg_invr(~C, ~r, a))))

# Agda's -‿involutive: - - a = a
def cr.neg_invol(~C: Kind(&2), ~r: CRing<C>, +a: C) -> {cr.neg(~C, ~r, cr.neg(~C, ~r, a)) == a : C}:
  Equal.sym(C, a, cr.neg(~C, ~r, cr.neg(~C, ~r, a)), cr.neg_unique(~C, ~r, cr.neg(~C, ~r, a), a, cr.neg_invl(~C, ~r, a)))

# Agda's -0#≈0#: - 0 = 0
def cr.neg_zero(~C: Kind(&2), ~r: CRing<C>) -> {cr.neg(~C, ~r, cr.zero(~C, ~r)) == cr.zero(~C, ~r) : C}:
  Equal.sym(C, cr.zero(~C, ~r), cr.neg(~C, ~r, cr.zero(~C, ~r)), cr.neg_unique(~C, ~r, cr.zero(~C, ~r), cr.zero(~C, ~r), cr.add_idl(~C, ~r, cr.zero(~C, ~r))))

# Agda's -‿distribˡ-*: (- a) b = - (a b), as a b + (- a) b = (a + - a) b = 0 b = 0
def cr.neg_mul_l(~C: Kind(&2), ~r: CRing<C>, +a: C, +b: C) -> {cr.mul(~C, ~r, cr.neg(~C, ~r, a), b) == cr.neg(~C, ~r, cr.mul(~C, ~r, a, b)) : C}:
  +na = cr.neg(~C, ~r, a)
  cr.neg_unique(~C, ~r, cr.mul(~C, ~r, a, b), cr.mul(~C, ~r, na, b),
    Equal.trans(C, cr.add(~C, ~r, cr.mul(~C, ~r, a, b), cr.mul(~C, ~r, na, b)), cr.mul(~C, ~r, cr.add(~C, ~r, a, na), b), cr.zero(~C, ~r),
      Equal.sym(C, cr.mul(~C, ~r, cr.add(~C, ~r, a, na), b), cr.add(~C, ~r, cr.mul(~C, ~r, a, b), cr.mul(~C, ~r, na, b)), cr.distr(~C, ~r, b, a, na)),
      Equal.trans(C, cr.mul(~C, ~r, cr.add(~C, ~r, a, na), b), cr.mul(~C, ~r, cr.zero(~C, ~r), b), cr.zero(~C, ~r),
        Equal.cong(C, C, x => cr.mul(~C, ~r, x, b), cr.add(~C, ~r, a, na), cr.zero(~C, ~r), cr.neg_invr(~C, ~r, a)),
        cr.zero_l(~C, ~r, b))))

# Agda's -‿distribʳ-*: a (- b) = - (a b)
def cr.neg_mul_r(~C: Kind(&2), ~r: CRing<C>, +a: C, +b: C) -> {cr.mul(~C, ~r, a, cr.neg(~C, ~r, b)) == cr.neg(~C, ~r, cr.mul(~C, ~r, a, b)) : C}:
  %cr.mul_comm(~C, ~r, b, a) : {cr.mul(~C, ~r, a, cr.neg(~C, ~r, b)) == cr.neg(~C, ~r, _) : C}
  %cr.mul_comm(~C, ~r, cr.neg(~C, ~r, b), a) : {_ == cr.neg(~C, ~r, cr.mul(~C, ~r, b, a)) : C}
  cr.neg_mul_l(~C, ~r, b, a)

# Agda's -‿anti-homo-+: - (a + b) = - b + - a
def cr.neg_add(~C: Kind(&2), ~r: CRing<C>, +a: C, +b: C) -> {cr.neg(~C, ~r, cr.add(~C, ~r, a, b)) == cr.add(~C, ~r, cr.neg(~C, ~r, b), cr.neg(~C, ~r, a)) : C}:
  +na = cr.neg(~C, ~r, a)
  +nb = cr.neg(~C, ~r, b)
  Equal.sym(C, cr.add(~C, ~r, nb, na), cr.neg(~C, ~r, cr.add(~C, ~r, a, b)), cr.neg_unique(~C, ~r, cr.add(~C, ~r, a, b), cr.add(~C, ~r, nb, na),
    Equal.trans(C, cr.add(~C, ~r, cr.add(~C, ~r, a, b), cr.add(~C, ~r, nb, na)), cr.add(~C, ~r, a, cr.add(~C, ~r, b, cr.add(~C, ~r, nb, na))), cr.zero(~C, ~r),
      cr.add_assoc(~C, ~r, a, b, cr.add(~C, ~r, nb, na)),
      Equal.trans(C, cr.add(~C, ~r, a, cr.add(~C, ~r, b, cr.add(~C, ~r, nb, na))), cr.add(~C, ~r, a, na), cr.zero(~C, ~r),
        Equal.cong(C, C, x => cr.add(~C, ~r, a, x), cr.add(~C, ~r, b, cr.add(~C, ~r, nb, na)), na,
          Equal.trans(C, cr.add(~C, ~r, b, cr.add(~C, ~r, nb, na)), cr.add(~C, ~r, cr.add(~C, ~r, b, nb), na), na,
            Equal.sym(C, cr.add(~C, ~r, cr.add(~C, ~r, b, nb), na), cr.add(~C, ~r, b, cr.add(~C, ~r, nb, na)), cr.add_assoc(~C, ~r, b, nb, na)),
            Equal.trans(C, cr.add(~C, ~r, cr.add(~C, ~r, b, nb), na), cr.add(~C, ~r, cr.zero(~C, ~r), na), na,
              Equal.cong(C, C, x => cr.add(~C, ~r, x, na), cr.add(~C, ~r, b, nb), cr.zero(~C, ~r), cr.neg_invr(~C, ~r, b)),
              cr.add_idl(~C, ~r, na)))),
        cr.neg_invr(~C, ~r, a)))))

# - a + (a + b) = b
def cr.neg_cancel_l(~C: Kind(&2), ~r: CRing<C>, +a: C, +b: C) -> {cr.add(~C, ~r, cr.neg(~C, ~r, a), cr.add(~C, ~r, a, b)) == b : C}:
  +na = cr.neg(~C, ~r, a)
  %cr.add_idl(~C, ~r, b) : {cr.add(~C, ~r, na, cr.add(~C, ~r, a, b)) == _ : C}
  %cr.neg_invl(~C, ~r, a) : {cr.add(~C, ~r, na, cr.add(~C, ~r, a, b)) == cr.add(~C, ~r, _, b) : C}
  Equal.sym(C, cr.add(~C, ~r, cr.add(~C, ~r, na, a), b), cr.add(~C, ~r, na, cr.add(~C, ~r, a, b)), cr.add_assoc(~C, ~r, na, a, b))

# (- a) (- a) = a a
def cr.neg_sq(~C: Kind(&2), ~r: CRing<C>, +a: C) -> {cr.mul(~C, ~r, cr.neg(~C, ~r, a), cr.neg(~C, ~r, a)) == cr.mul(~C, ~r, a, a) : C}:
  +na = cr.neg(~C, ~r, a)
  %cr.neg_invol(~C, ~r, cr.mul(~C, ~r, a, a)) : {cr.mul(~C, ~r, na, na) == _ : C}
  %cr.neg_mul_r(~C, ~r, a, a) : {cr.mul(~C, ~r, na, na) == cr.neg(~C, ~r, _) : C}
  cr.neg_mul_l(~C, ~r, a, na)

# congruence of + in both arguments
def cr.add_cong(~C: Kind(&2), ~r: CRing<C>, -a: C, -b: C, -c: C, -d: C, e: {a == b : C}, k: {c == d : C}) -> {cr.add(~C, ~r, a, c) == cr.add(~C, ~r, b, d) : C}:
  %e : {cr.add(~C, ~r, a, c) == cr.add(~C, ~r, _, d) : C}
  %k : {cr.add(~C, ~r, a, c) == cr.add(~C, ~r, a, _) : C}
  {==}

# congruence of * in both arguments
def cr.mul_cong(~C: Kind(&2), ~r: CRing<C>, -a: C, -b: C, -c: C, -d: C, e: {a == b : C}, k: {c == d : C}) -> {cr.mul(~C, ~r, a, c) == cr.mul(~C, ~r, b, d) : C}:
  %e : {cr.mul(~C, ~r, a, c) == cr.mul(~C, ~r, _, d) : C}
  %k : {cr.mul(~C, ~r, a, c) == cr.mul(~C, ~r, a, _) : C}
  {==}

# (a + b) + (c + d) = (a + c) + (b + d)
def cr.add_ex(~C: Kind(&2), ~r: CRing<C>, +a: C, +b: C, +c: C, +d: C) -> {cr.add(~C, ~r, cr.add(~C, ~r, a, b), cr.add(~C, ~r, c, d)) == cr.add(~C, ~r, cr.add(~C, ~r, a, c), cr.add(~C, ~r, b, d)) : C}:
  +bd = cr.add(~C, ~r, b, d)
  +cd = cr.add(~C, ~r, c, d)
  %Equal.sym(C, cr.add(~C, ~r, cr.add(~C, ~r, a, c), bd), cr.add(~C, ~r, a, cr.add(~C, ~r, c, bd)), cr.add_assoc(~C, ~r, a, c, bd)) : {cr.add(~C, ~r, cr.add(~C, ~r, a, b), cd) == _ : C}
  %Equal.sym(C, cr.add(~C, ~r, cr.add(~C, ~r, a, b), cd), cr.add(~C, ~r, a, cr.add(~C, ~r, b, cd)), cr.add_assoc(~C, ~r, a, b, cd)) : {_ == cr.add(~C, ~r, a, cr.add(~C, ~r, c, bd)) : C}
  %cr.add_assoc(~C, ~r, c, b, d) : {cr.add(~C, ~r, a, cr.add(~C, ~r, b, cd)) == cr.add(~C, ~r, a, _) : C}
  %cr.add_comm(~C, ~r, b, c) : {cr.add(~C, ~r, a, cr.add(~C, ~r, b, cd)) == cr.add(~C, ~r, a, cr.add(~C, ~r, _, d)) : C}
  %cr.add_assoc(~C, ~r, b, c, d) : {cr.add(~C, ~r, a, _) == cr.add(~C, ~r, a, cr.add(~C, ~r, cr.add(~C, ~r, b, c), d)) : C}
  {==}

# a ((c b) e) = c (a (b e)): Matrix's shuffle
def cr.mul_shuffle(~C: Kind(&2), ~r: CRing<C>, +c: C, +a: C, +b: C, +e: C) -> {cr.mul(~C, ~r, a, cr.mul(~C, ~r, cr.mul(~C, ~r, c, b), e)) == cr.mul(~C, ~r, c, cr.mul(~C, ~r, a, cr.mul(~C, ~r, b, e))) : C}:
  +be = cr.mul(~C, ~r, b, e)
  %cr.mul_assoc(~C, ~r, c, a, be) : {cr.mul(~C, ~r, a, cr.mul(~C, ~r, cr.mul(~C, ~r, c, b), e)) == _ : C}
  %cr.mul_comm(~C, ~r, a, c) : {cr.mul(~C, ~r, a, cr.mul(~C, ~r, cr.mul(~C, ~r, c, b), e)) == cr.mul(~C, ~r, _, be) : C}
  %Equal.sym(C, cr.mul(~C, ~r, cr.mul(~C, ~r, a, c), be), cr.mul(~C, ~r, a, cr.mul(~C, ~r, c, be)), cr.mul_assoc(~C, ~r, a, c, be)) : {cr.mul(~C, ~r, a, cr.mul(~C, ~r, cr.mul(~C, ~r, c, b), e)) == _ : C}
  %cr.mul_assoc(~C, ~r, c, b, e) : {cr.mul(~C, ~r, a, cr.mul(~C, ~r, cr.mul(~C, ~r, c, b), e)) == cr.mul(~C, ~r, a, _) : C}
  {==}

# a (b c) = b (a c)
def cr.mul_swap(~C: Kind(&2), ~r: CRing<C>, +a: C, +b: C, +c: C) -> {cr.mul(~C, ~r, a, cr.mul(~C, ~r, b, c)) == cr.mul(~C, ~r, b, cr.mul(~C, ~r, a, c)) : C}:
  %cr.mul_assoc(~C, ~r, b, a, c) : {cr.mul(~C, ~r, a, cr.mul(~C, ~r, b, c)) == _ : C}
  %cr.mul_comm(~C, ~r, a, b) : {cr.mul(~C, ~r, a, cr.mul(~C, ~r, b, c)) == cr.mul(~C, ~r, _, c) : C}
  Equal.sym(C, cr.mul(~C, ~r, cr.mul(~C, ~r, a, b), c), cr.mul(~C, ~r, a, cr.mul(~C, ~r, b, c)), cr.mul_assoc(~C, ~r, a, b, c))

# a + (b + c) = b + (a + c)
def cr.add_swap(~C: Kind(&2), ~r: CRing<C>, +a: C, +b: C, +c: C) -> {cr.add(~C, ~r, a, cr.add(~C, ~r, b, c)) == cr.add(~C, ~r, b, cr.add(~C, ~r, a, c)) : C}:
  %cr.add_assoc(~C, ~r, b, a, c) : {cr.add(~C, ~r, a, cr.add(~C, ~r, b, c)) == _ : C}
  %cr.add_comm(~C, ~r, a, b) : {cr.add(~C, ~r, a, cr.add(~C, ~r, b, c)) == cr.add(~C, ~r, _, c) : C}
  Equal.sym(C, cr.add(~C, ~r, cr.add(~C, ~r, a, b), c), cr.add(~C, ~r, a, cr.add(~C, ~r, b, c)), cr.add_assoc(~C, ~r, a, b, c))

# the one element is every element
def model.unit(+a: Unit) -> {Unit{} == a : Unit}:
  match a:
    case Unit{}:
      {==}

# the one-element ring, a model of every lemma here
def model.ring() -> CRing<Unit>:
  CRing{Unit{}, Unit{}, a => b => Unit{}, a => b => Unit{}, a => Unit{},
    +a => +b => +c => {==}, +a => +b => {==}, +a => model.unit(a), +a => {==},
    +a => +b => +c => {==}, +a => +b => {==}, +a => model.unit(a),
    +a => +b => +c => {==}}

# each template at the model, so that the kernel has a model of each (an
# instance it can see is applied: examples, not laws)
def model.ops() -> List<Unit>:
  [cr.zero(~Unit, ~model.ring()), cr.one(~Unit, ~model.ring()), cr.add(~Unit, ~model.ring(), Unit{}, Unit{}),
   cr.mul(~Unit, ~model.ring(), Unit{}, Unit{}), cr.neg(~Unit, ~model.ring(), Unit{}), cr.sub(~Unit, ~model.ring(), Unit{}, Unit{})]

def model.add_assoc(+a: Unit, +b: Unit, +c: Unit) -> {cr.add(~Unit, ~model.ring(), cr.add(~Unit, ~model.ring(), a, b), c) == cr.add(~Unit, ~model.ring(), a, cr.add(~Unit, ~model.ring(), b, c)) : Unit}:
  cr.add_assoc(~Unit, ~model.ring(), a, b, c)

def model.add_comm(+a: Unit, +b: Unit) -> {cr.add(~Unit, ~model.ring(), a, b) == cr.add(~Unit, ~model.ring(), b, a) : Unit}:
  cr.add_comm(~Unit, ~model.ring(), a, b)

def model.add_idl(+a: Unit) -> {cr.add(~Unit, ~model.ring(), cr.zero(~Unit, ~model.ring()), a) == a : Unit}:
  cr.add_idl(~Unit, ~model.ring(), a)

def model.neg_invl(+a: Unit) -> {cr.add(~Unit, ~model.ring(), cr.neg(~Unit, ~model.ring(), a), a) == cr.zero(~Unit, ~model.ring()) : Unit}:
  cr.neg_invl(~Unit, ~model.ring(), a)

def model.mul_assoc(+a: Unit, +b: Unit, +c: Unit) -> {cr.mul(~Unit, ~model.ring(), cr.mul(~Unit, ~model.ring(), a, b), c) == cr.mul(~Unit, ~model.ring(), a, cr.mul(~Unit, ~model.ring(), b, c)) : Unit}:
  cr.mul_assoc(~Unit, ~model.ring(), a, b, c)

def model.mul_comm(+a: Unit, +b: Unit) -> {cr.mul(~Unit, ~model.ring(), a, b) == cr.mul(~Unit, ~model.ring(), b, a) : Unit}:
  cr.mul_comm(~Unit, ~model.ring(), a, b)

def model.mul_idl(+a: Unit) -> {cr.mul(~Unit, ~model.ring(), cr.one(~Unit, ~model.ring()), a) == a : Unit}:
  cr.mul_idl(~Unit, ~model.ring(), a)

def model.distl(+a: Unit, +b: Unit, +c: Unit) -> {cr.mul(~Unit, ~model.ring(), a, cr.add(~Unit, ~model.ring(), b, c)) == cr.add(~Unit, ~model.ring(), cr.mul(~Unit, ~model.ring(), a, b), cr.mul(~Unit, ~model.ring(), a, c)) : Unit}:
  cr.distl(~Unit, ~model.ring(), a, b, c)

def model.add_idr(+a: Unit) -> {cr.add(~Unit, ~model.ring(), a, cr.zero(~Unit, ~model.ring())) == a : Unit}:
  cr.add_idr(~Unit, ~model.ring(), a)

def model.neg_invr(+a: Unit) -> {cr.add(~Unit, ~model.ring(), a, cr.neg(~Unit, ~model.ring(), a)) == cr.zero(~Unit, ~model.ring()) : Unit}:
  cr.neg_invr(~Unit, ~model.ring(), a)

def model.mul_idr(+a: Unit) -> {cr.mul(~Unit, ~model.ring(), a, cr.one(~Unit, ~model.ring())) == a : Unit}:
  cr.mul_idr(~Unit, ~model.ring(), a)

def model.distr(+a: Unit, +b: Unit, +c: Unit) -> {cr.mul(~Unit, ~model.ring(), cr.add(~Unit, ~model.ring(), b, c), a) == cr.add(~Unit, ~model.ring(), cr.mul(~Unit, ~model.ring(), b, a), cr.mul(~Unit, ~model.ring(), c, a)) : Unit}:
  cr.distr(~Unit, ~model.ring(), a, b, c)

def model.add_cancel_l(+a: Unit, +b: Unit, +c: Unit, e: {cr.add(~Unit, ~model.ring(), a, b) == cr.add(~Unit, ~model.ring(), a, c) : Unit}) -> {b == c : Unit}:
  cr.add_cancel_l(~Unit, ~model.ring(), a, b, c, e)

def model.zero_l(+a: Unit) -> {cr.mul(~Unit, ~model.ring(), cr.zero(~Unit, ~model.ring()), a) == cr.zero(~Unit, ~model.ring()) : Unit}:
  cr.zero_l(~Unit, ~model.ring(), a)

def model.zero_r(+a: Unit) -> {cr.mul(~Unit, ~model.ring(), a, cr.zero(~Unit, ~model.ring())) == cr.zero(~Unit, ~model.ring()) : Unit}:
  cr.zero_r(~Unit, ~model.ring(), a)

def model.neg_unique(+a: Unit, +b: Unit, e: {cr.add(~Unit, ~model.ring(), a, b) == cr.zero(~Unit, ~model.ring()) : Unit}) -> {b == cr.neg(~Unit, ~model.ring(), a) : Unit}:
  cr.neg_unique(~Unit, ~model.ring(), a, b, e)

def model.neg_invol(+a: Unit) -> {cr.neg(~Unit, ~model.ring(), cr.neg(~Unit, ~model.ring(), a)) == a : Unit}:
  cr.neg_invol(~Unit, ~model.ring(), a)

def model.neg_zero() -> {cr.neg(~Unit, ~model.ring(), cr.zero(~Unit, ~model.ring())) == cr.zero(~Unit, ~model.ring()) : Unit}:
  cr.neg_zero(~Unit, ~model.ring())

def model.neg_mul_l(+a: Unit, +b: Unit) -> {cr.mul(~Unit, ~model.ring(), cr.neg(~Unit, ~model.ring(), a), b) == cr.neg(~Unit, ~model.ring(), cr.mul(~Unit, ~model.ring(), a, b)) : Unit}:
  cr.neg_mul_l(~Unit, ~model.ring(), a, b)

def model.neg_mul_r(+a: Unit, +b: Unit) -> {cr.mul(~Unit, ~model.ring(), a, cr.neg(~Unit, ~model.ring(), b)) == cr.neg(~Unit, ~model.ring(), cr.mul(~Unit, ~model.ring(), a, b)) : Unit}:
  cr.neg_mul_r(~Unit, ~model.ring(), a, b)

def model.neg_add(+a: Unit, +b: Unit) -> {cr.neg(~Unit, ~model.ring(), cr.add(~Unit, ~model.ring(), a, b)) == cr.add(~Unit, ~model.ring(), cr.neg(~Unit, ~model.ring(), b), cr.neg(~Unit, ~model.ring(), a)) : Unit}:
  cr.neg_add(~Unit, ~model.ring(), a, b)

def model.neg_cancel_l(+a: Unit, +b: Unit) -> {cr.add(~Unit, ~model.ring(), cr.neg(~Unit, ~model.ring(), a), cr.add(~Unit, ~model.ring(), a, b)) == b : Unit}:
  cr.neg_cancel_l(~Unit, ~model.ring(), a, b)

def model.neg_sq(+a: Unit) -> {cr.mul(~Unit, ~model.ring(), cr.neg(~Unit, ~model.ring(), a), cr.neg(~Unit, ~model.ring(), a)) == cr.mul(~Unit, ~model.ring(), a, a) : Unit}:
  cr.neg_sq(~Unit, ~model.ring(), a)

def model.add_ex(+a: Unit, +b: Unit, +c: Unit, +d: Unit) -> {cr.add(~Unit, ~model.ring(), cr.add(~Unit, ~model.ring(), a, b), cr.add(~Unit, ~model.ring(), c, d)) == cr.add(~Unit, ~model.ring(), cr.add(~Unit, ~model.ring(), a, c), cr.add(~Unit, ~model.ring(), b, d)) : Unit}:
  cr.add_ex(~Unit, ~model.ring(), a, b, c, d)

def model.mul_shuffle(+c: Unit, +a: Unit, +b: Unit, +e: Unit) -> {cr.mul(~Unit, ~model.ring(), a, cr.mul(~Unit, ~model.ring(), cr.mul(~Unit, ~model.ring(), c, b), e)) == cr.mul(~Unit, ~model.ring(), c, cr.mul(~Unit, ~model.ring(), a, cr.mul(~Unit, ~model.ring(), b, e))) : Unit}:
  cr.mul_shuffle(~Unit, ~model.ring(), c, a, b, e)

def model.add_cong(-a: Unit, -b: Unit, -c: Unit, -d: Unit, e: {a == b : Unit}, k: {c == d : Unit}) -> {cr.add(~Unit, ~model.ring(), a, c) == cr.add(~Unit, ~model.ring(), b, d) : Unit}:
  cr.add_cong(~Unit, ~model.ring(), a, b, c, d, e, k)

def model.mul_cong(-a: Unit, -b: Unit, -c: Unit, -d: Unit, e: {a == b : Unit}, k: {c == d : Unit}) -> {cr.mul(~Unit, ~model.ring(), a, c) == cr.mul(~Unit, ~model.ring(), b, d) : Unit}:
  cr.mul_cong(~Unit, ~model.ring(), a, b, c, d, e, k)

def model.mul_swap(+a: Unit, +b: Unit, +c: Unit) -> {cr.mul(~Unit, ~model.ring(), a, cr.mul(~Unit, ~model.ring(), b, c)) == cr.mul(~Unit, ~model.ring(), b, cr.mul(~Unit, ~model.ring(), a, c)) : Unit}:
  cr.mul_swap(~Unit, ~model.ring(), a, b, c)

def model.add_swap(+a: Unit, +b: Unit, +c: Unit) -> {cr.add(~Unit, ~model.ring(), a, cr.add(~Unit, ~model.ring(), b, c)) == cr.add(~Unit, ~model.ring(), b, cr.add(~Unit, ~model.ring(), a, c)) : Unit}:
  cr.add_swap(~Unit, ~model.ring(), a, b, c)

def main() -> List<Unit>:
  model.ops()
