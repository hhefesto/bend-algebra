import Base
import ./Ring.bend as R
import ./Vec.bend as V

# Vectors and matrices over a commutative ring: Spectra2's Matrix module
# (inner products, the matrix ring, transposes, the identity, inverses as
# witnesses). A matrix is its m rows of n entries, and equality is
# propositional equality, which for these Data values is Agda's pointwise
# equality (_≗_, _≈ᴹ_): so the Agda's congruence lemmas are Equal.cong here.

# Agda's 0ᵛ
def mx.zv(~C: Data, ~r: R.CRing<C>, n: Nat) -> V.Vec(C, n):
  V.v.rep(~C, n, R.cr.zero(~C, ~r))

# Agda's _-ᵛ_ (zipWith _-_)
def mx.sub(~C: Data, ~r: R.CRing<C>, n: Nat, u: V.Vec(C, n), w: V.Vec(C, n)) -> V.Vec(C, n):
  match n:
    case 0n:
      V.VNil{}
    case 1n+p:
      match u w:
        case V.VCon{a, t} V.VCon{b, s}:
          V.VCon{R.cr.sub(~C, ~r, a, b), mx.sub(~C, ~r, p, t, s)}

# Agda's ⟨ u , v ⟩ = sum (λ i → u i * v i)
def mx.dot(~C: Data, ~r: R.CRing<C>, +n: Nat, u: V.Vec(C, n), w: V.Vec(C, n)) -> C:
  V.v.sum(~C, ~r, n, V.v.mul(~C, ~r, n, u, w))

# Agda's ⟨ u , v ⟩[ w ] = sum (λ i → w i * (u i * v i))
def mx.dotw(~C: Data, ~r: R.CRing<C>, +n: Nat, u: V.Vec(C, n), w: V.Vec(C, n), z: V.Vec(C, n)) -> C:
  V.v.sum(~C, ~r, n, V.v.mul(~C, ~r, n, z, V.v.mul(~C, ~r, n, u, w)))

# pointwise facts, one induction each

# zipWith _*_ commutes
def mx.mul_comm(~C: Data, ~r: R.CRing<C>, +n: Nat, +u: V.Vec(C, n), +w: V.Vec(C, n)) -> {V.v.mul(~C, ~r, n, u, w) == V.v.mul(~C, ~r, n, w, u) : V.Vec(C, n)}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match u w:
        case V.VCon{+a, +t} V.VCon{+b, +s}:
          V.v.cons_eq(C, p, R.cr.mul(~C, ~r, a, b), R.cr.mul(~C, ~r, b, a), V.v.mul(~C, ~r, p, t, s), V.v.mul(~C, ~r, p, s, t),
            R.cr.mul_comm(~C, ~r, a, b), mx.mul_comm(~C, ~r, p, t, s))

# u * 0 = 0, entrywise
def mx.mul_zero(~C: Data, ~r: R.CRing<C>, +n: Nat, +u: V.Vec(C, n)) -> {V.v.mul(~C, ~r, n, u, mx.zv(~C, ~r, n)) == mx.zv(~C, ~r, n) : V.Vec(C, n)}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match u:
        case V.VCon{+a, +t}:
          +z = R.cr.zero(~C, ~r)
          V.v.cons_eq(C, p, R.cr.mul(~C, ~r, a, z), z, V.v.mul(~C, ~r, p, t, mx.zv(~C, ~r, p)), mx.zv(~C, ~r, p),
            R.cr.zero_r(~C, ~r, a), mx.mul_zero(~C, ~r, p, t))

# w (u + u') v = w u v + w u' v, entrywise
def mx.mul_addl(~C: Data, ~r: R.CRing<C>, +n: Nat, +u: V.Vec(C, n), +u2: V.Vec(C, n), +w: V.Vec(C, n), +z: V.Vec(C, n)) -> {V.v.mul(~C, ~r, n, z, V.v.mul(~C, ~r, n, V.v.add(~C, ~r, n, u, u2), w)) == V.v.add(~C, ~r, n, V.v.mul(~C, ~r, n, z, V.v.mul(~C, ~r, n, u, w)), V.v.mul(~C, ~r, n, z, V.v.mul(~C, ~r, n, u2, w))) : V.Vec(C, n)}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match u u2 w z:
        case V.VCon{+a, +t} V.VCon{+a2, +t2} V.VCon{+b, +s} V.VCon{+c, +q}:
          +ab = R.cr.mul(~C, ~r, a, b)
          +a2b = R.cr.mul(~C, ~r, a2, b)
          V.v.cons_eq(C, p,
            R.cr.mul(~C, ~r, c, R.cr.mul(~C, ~r, R.cr.add(~C, ~r, a, a2), b)),
            R.cr.add(~C, ~r, R.cr.mul(~C, ~r, c, ab), R.cr.mul(~C, ~r, c, a2b)),
            V.v.mul(~C, ~r, p, q, V.v.mul(~C, ~r, p, V.v.add(~C, ~r, p, t, t2), s)),
            V.v.add(~C, ~r, p, V.v.mul(~C, ~r, p, q, V.v.mul(~C, ~r, p, t, s)), V.v.mul(~C, ~r, p, q, V.v.mul(~C, ~r, p, t2, s))),
            Equal.trans(C, R.cr.mul(~C, ~r, c, R.cr.mul(~C, ~r, R.cr.add(~C, ~r, a, a2), b)), R.cr.mul(~C, ~r, c, R.cr.add(~C, ~r, ab, a2b)), R.cr.add(~C, ~r, R.cr.mul(~C, ~r, c, ab), R.cr.mul(~C, ~r, c, a2b)),
              Equal.cong(C, C, x => R.cr.mul(~C, ~r, c, x), R.cr.mul(~C, ~r, R.cr.add(~C, ~r, a, a2), b), R.cr.add(~C, ~r, ab, a2b), R.cr.distr(~C, ~r, b, a, a2)),
              R.cr.distl(~C, ~r, c, ab, a2b)),
            mx.mul_addl(~C, ~r, p, t, t2, s, q))

# w ((c u) v) = c (w (u v)), entrywise
def mx.mul_scalel(~C: Data, ~r: R.CRing<C>, +c: C, +n: Nat, +u: V.Vec(C, n), +w: V.Vec(C, n), +z: V.Vec(C, n)) -> {V.v.mul(~C, ~r, n, z, V.v.mul(~C, ~r, n, V.v.scale(~C, ~r, c, n, u), w)) == V.v.scale(~C, ~r, c, n, V.v.mul(~C, ~r, n, z, V.v.mul(~C, ~r, n, u, w))) : V.Vec(C, n)}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match u w z:
        case V.VCon{+a, +t} V.VCon{+b, +s} V.VCon{+e, +q}:
          V.v.cons_eq(C, p,
            R.cr.mul(~C, ~r, e, R.cr.mul(~C, ~r, R.cr.mul(~C, ~r, c, a), b)),
            R.cr.mul(~C, ~r, c, R.cr.mul(~C, ~r, e, R.cr.mul(~C, ~r, a, b))),
            V.v.mul(~C, ~r, p, q, V.v.mul(~C, ~r, p, V.v.scale(~C, ~r, c, p, t), s)),
            V.v.scale(~C, ~r, c, p, V.v.mul(~C, ~r, p, q, V.v.mul(~C, ~r, p, t, s))),
            R.cr.mul_shuffle(~C, ~r, c, e, a, b),
            mx.mul_scalel(~C, ~r, c, p, t, s, q))

# w ((- u) v) = - (w (u v)), entrywise
def mx.mul_negl(~C: Data, ~r: R.CRing<C>, +n: Nat, +u: V.Vec(C, n), +w: V.Vec(C, n), +z: V.Vec(C, n)) -> {V.v.mul(~C, ~r, n, z, V.v.mul(~C, ~r, n, V.v.neg(~C, ~r, n, u), w)) == V.v.neg(~C, ~r, n, V.v.mul(~C, ~r, n, z, V.v.mul(~C, ~r, n, u, w))) : V.Vec(C, n)}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match u w z:
        case V.VCon{+a, +t} V.VCon{+b, +s} V.VCon{+e, +q}:
          +ab = R.cr.mul(~C, ~r, a, b)
          V.v.cons_eq(C, p,
            R.cr.mul(~C, ~r, e, R.cr.mul(~C, ~r, R.cr.neg(~C, ~r, a), b)),
            R.cr.neg(~C, ~r, R.cr.mul(~C, ~r, e, ab)),
            V.v.mul(~C, ~r, p, q, V.v.mul(~C, ~r, p, V.v.neg(~C, ~r, p, t), s)),
            V.v.neg(~C, ~r, p, V.v.mul(~C, ~r, p, q, V.v.mul(~C, ~r, p, t, s))),
            Equal.trans(C, R.cr.mul(~C, ~r, e, R.cr.mul(~C, ~r, R.cr.neg(~C, ~r, a), b)), R.cr.mul(~C, ~r, e, R.cr.neg(~C, ~r, ab)), R.cr.neg(~C, ~r, R.cr.mul(~C, ~r, e, ab)),
              Equal.cong(C, C, x => R.cr.mul(~C, ~r, e, x), R.cr.mul(~C, ~r, R.cr.neg(~C, ~r, a), b), R.cr.neg(~C, ~r, ab), R.cr.neg_mul_l(~C, ~r, a, b)),
              R.cr.neg_mul_r(~C, ~r, e, ab)),
            mx.mul_negl(~C, ~r, p, t, s, q))

# 1 x = x, entrywise
def mx.mul_onel(~C: Data, ~r: R.CRing<C>, +n: Nat, +u: V.Vec(C, n)) -> {V.v.mul(~C, ~r, n, V.v.rep(~C, n, R.cr.one(~C, ~r)), u) == u : V.Vec(C, n)}:
  match n:
    case 0n:
      match u:
        case V.VNil{}:
          {==}
    case 1n+p:
      match u:
        case V.VCon{+a, +t}:
          V.v.cons_eq(C, p, R.cr.mul(~C, ~r, R.cr.one(~C, ~r), a), a, V.v.mul(~C, ~r, p, V.v.rep(~C, p, R.cr.one(~C, ~r)), t), t,
            R.cr.mul_idl(~C, ~r, a), mx.mul_onel(~C, ~r, p, t))

# The weighted inner product is symmetric and bilinear.

# ⟨⟩-comm
def mx.dotw_comm(~C: Data, ~r: R.CRing<C>, +n: Nat, +u: V.Vec(C, n), +w: V.Vec(C, n), +z: V.Vec(C, n)) -> {mx.dotw(~C, ~r, n, u, w, z) == mx.dotw(~C, ~r, n, w, u, z) : C}:
  %mx.mul_comm(~C, ~r, n, u, w) : {mx.dotw(~C, ~r, n, u, w, z) == V.v.sum(~C, ~r, n, V.v.mul(~C, ~r, n, z, _)) : C}
  {==}

# ⟨⟩-cong
def mx.dotw_cong(~C: Data, ~r: R.CRing<C>, +n: Nat, -u: V.Vec(C, n), -u2: V.Vec(C, n), -w: V.Vec(C, n), -w2: V.Vec(C, n), -z: V.Vec(C, n), eu: {u == u2 : V.Vec(C, n)}, ew: {w == w2 : V.Vec(C, n)}) -> {mx.dotw(~C, ~r, n, u, w, z) == mx.dotw(~C, ~r, n, u2, w2, z) : C}:
  %eu : {mx.dotw(~C, ~r, n, u, w, z) == mx.dotw(~C, ~r, n, _, w2, z) : C}
  %ew : {mx.dotw(~C, ~r, n, u, w, z) == mx.dotw(~C, ~r, n, u, _, z) : C}
  {==}

# ⟨⟩-zero: ⟨ u , 0ᵛ ⟩ = 0
def mx.dot_zero(~C: Data, ~r: R.CRing<C>, +n: Nat, +u: V.Vec(C, n)) -> {mx.dot(~C, ~r, n, u, mx.zv(~C, ~r, n)) == R.cr.zero(~C, ~r) : C}:
  %V.v.sum_zero(~C, ~r, n) : {mx.dot(~C, ~r, n, u, mx.zv(~C, ~r, n)) == _ : C}
  %mx.mul_zero(~C, ~r, n, u) : {mx.dot(~C, ~r, n, u, mx.zv(~C, ~r, n)) == V.v.sum(~C, ~r, n, _) : C}
  {==}

# ⟨⟩-+ˡ
def mx.dotw_addl(~C: Data, ~r: R.CRing<C>, +n: Nat, +u: V.Vec(C, n), +u2: V.Vec(C, n), +w: V.Vec(C, n), +z: V.Vec(C, n)) -> {mx.dotw(~C, ~r, n, V.v.add(~C, ~r, n, u, u2), w, z) == R.cr.add(~C, ~r, mx.dotw(~C, ~r, n, u, w, z), mx.dotw(~C, ~r, n, u2, w, z)) : C}:
  +x = V.v.mul(~C, ~r, n, z, V.v.mul(~C, ~r, n, u, w))
  +y = V.v.mul(~C, ~r, n, z, V.v.mul(~C, ~r, n, u2, w))
  %V.v.sum_distrib(~C, ~r, n, x, y) : {mx.dotw(~C, ~r, n, V.v.add(~C, ~r, n, u, u2), w, z) == _ : C}
  %mx.mul_addl(~C, ~r, n, u, u2, w, z) : {mx.dotw(~C, ~r, n, V.v.add(~C, ~r, n, u, u2), w, z) == V.v.sum(~C, ~r, n, _) : C}
  {==}

# ⟨⟩-+ʳ
def mx.dotw_addr(~C: Data, ~r: R.CRing<C>, +n: Nat, +u: V.Vec(C, n), +w: V.Vec(C, n), +w2: V.Vec(C, n), +z: V.Vec(C, n)) -> {mx.dotw(~C, ~r, n, u, V.v.add(~C, ~r, n, w, w2), z) == R.cr.add(~C, ~r, mx.dotw(~C, ~r, n, u, w, z), mx.dotw(~C, ~r, n, u, w2, z)) : C}:
  %mx.dotw_comm(~C, ~r, n, w, u, z) : {mx.dotw(~C, ~r, n, u, V.v.add(~C, ~r, n, w, w2), z) == R.cr.add(~C, ~r, _, mx.dotw(~C, ~r, n, u, w2, z)) : C}
  %mx.dotw_comm(~C, ~r, n, w2, u, z) : {mx.dotw(~C, ~r, n, u, V.v.add(~C, ~r, n, w, w2), z) == R.cr.add(~C, ~r, mx.dotw(~C, ~r, n, w, u, z), _) : C}
  %mx.dotw_addl(~C, ~r, n, w, w2, u, z) : {mx.dotw(~C, ~r, n, u, V.v.add(~C, ~r, n, w, w2), z) == _ : C}
  mx.dotw_comm(~C, ~r, n, u, V.v.add(~C, ~r, n, w, w2), z)

# ⟨⟩-·ˡ: ⟨ c ·ᵛ u , v ⟩[ w ] = c * ⟨ u , v ⟩[ w ]
def mx.dotw_scalel(~C: Data, ~r: R.CRing<C>, +c: C, +n: Nat, +u: V.Vec(C, n), +w: V.Vec(C, n), +z: V.Vec(C, n)) -> {mx.dotw(~C, ~r, n, V.v.scale(~C, ~r, c, n, u), w, z) == R.cr.mul(~C, ~r, c, mx.dotw(~C, ~r, n, u, w, z)) : C}:
  +x = V.v.mul(~C, ~r, n, z, V.v.mul(~C, ~r, n, u, w))
  %Equal.sym(C, R.cr.mul(~C, ~r, c, V.v.sum(~C, ~r, n, x)), V.v.sum(~C, ~r, n, V.v.scale(~C, ~r, c, n, x)), V.v.mul_distrib_sum(~C, ~r, c, n, x)) : {mx.dotw(~C, ~r, n, V.v.scale(~C, ~r, c, n, u), w, z) == _ : C}
  %mx.mul_scalel(~C, ~r, c, n, u, w, z) : {mx.dotw(~C, ~r, n, V.v.scale(~C, ~r, c, n, u), w, z) == V.v.sum(~C, ~r, n, _) : C}
  {==}

# ⟨⟩-negˡ: ⟨ -ᵛ u , v ⟩[ w ] = - ⟨ u , v ⟩[ w ]
def mx.dotw_negl(~C: Data, ~r: R.CRing<C>, +n: Nat, +u: V.Vec(C, n), +w: V.Vec(C, n), +z: V.Vec(C, n)) -> {mx.dotw(~C, ~r, n, V.v.neg(~C, ~r, n, u), w, z) == R.cr.neg(~C, ~r, mx.dotw(~C, ~r, n, u, w, z)) : C}:
  %V.v.sum_neg(~C, ~r, n, V.v.mul(~C, ~r, n, z, V.v.mul(~C, ~r, n, u, w))) : {mx.dotw(~C, ~r, n, V.v.neg(~C, ~r, n, u), w, z) == _ : C}
  %mx.mul_negl(~C, ~r, n, u, w, z) : {mx.dotw(~C, ~r, n, V.v.neg(~C, ~r, n, u), w, z) == V.v.sum(~C, ~r, n, _) : C}
  {==}

# ⟨⟩-unweighted: ⟨ u , v ⟩[ replicate n 1# ] = ⟨ u , v ⟩
def mx.dotw_unweighted(~C: Data, ~r: R.CRing<C>, +n: Nat, +u: V.Vec(C, n), +w: V.Vec(C, n)) -> {mx.dotw(~C, ~r, n, u, w, V.v.rep(~C, n, R.cr.one(~C, ~r))) == mx.dot(~C, ~r, n, u, w) : C}:
  %mx.mul_onel(~C, ~r, n, V.v.mul(~C, ~r, n, u, w)) : {mx.dotw(~C, ~r, n, u, w, V.v.rep(~C, n, R.cr.one(~C, ~r))) == V.v.sum(~C, ~r, n, _) : C}
  {==}

# Matrices: m rows of n entries. Agda's Matrix m n = Fin m → Fin n → Carrier.

def mx.Mat(C: Data, m: Nat, n: Nat) -> Data:
  V.Vec(V.Vec(C, n), m)

# Agda's 0ᴹ
def mx.mz(~C: Data, ~r: R.CRing<C>, m: Nat, +n: Nat) -> mx.Mat(C, m, n):
  match m:
    case 0n:
      V.VNil{}
    case 1n+p:
      V.VCon{mx.zv(~C, ~r, n), mx.mz(~C, ~r, p, n)}

# Agda's _+ᴹ_
def mx.madd(~C: Data, ~r: R.CRing<C>, m: Nat, +n: Nat, A: mx.Mat(C, m, n), B: mx.Mat(C, m, n)) -> mx.Mat(C, m, n):
  match m:
    case 0n:
      V.VNil{}
    case 1n+p:
      match A B:
        case V.VCon{a, As} V.VCon{b, Bs}:
          V.VCon{V.v.add(~C, ~r, n, a, b), mx.madd(~C, ~r, p, n, As, Bs)}

# Agda's -ᴹ_
def mx.mneg(~C: Data, ~r: R.CRing<C>, m: Nat, +n: Nat, A: mx.Mat(C, m, n)) -> mx.Mat(C, m, n):
  match m:
    case 0n:
      V.VNil{}
    case 1n+p:
      match A:
        case V.VCon{a, As}:
          V.VCon{V.v.neg(~C, ~r, n, a), mx.mneg(~C, ~r, p, n, As)}

# Agda's _-ᴹ_
def mx.msub(~C: Data, ~r: R.CRing<C>, m: Nat, +n: Nat, A: mx.Mat(C, m, n), B: mx.Mat(C, m, n)) -> mx.Mat(C, m, n):
  match m:
    case 0n:
      V.VNil{}
    case 1n+p:
      match A B:
        case V.VCon{a, As} V.VCon{b, Bs}:
          V.VCon{mx.sub(~C, ~r, n, a, b), mx.msub(~C, ~r, p, n, As, Bs)}

# x B = sum over j of x_j (row j of B): a row vector times a matrix
def mx.vm(~C: Data, ~r: R.CRing<C>, n: Nat, +o: Nat, x: V.Vec(C, n), B: mx.Mat(C, n, o)) -> V.Vec(C, o):
  match n:
    case 0n:
      mx.zv(~C, ~r, o)
    case 1n+p:
      match x B:
        case V.VCon{a, xs} V.VCon{b, Bs}:
          V.v.add(~C, ~r, o, V.v.scale(~C, ~r, a, o, b), mx.vm(~C, ~r, p, o, xs, Bs))

# Agda's _·ᴹ_: (A ·ᴹ B) i k = sum (λ j → A i j * B j k), a row at a time
def mx.mmul(~C: Data, ~r: R.CRing<C>, m: Nat, +n: Nat, +o: Nat, A: mx.Mat(C, m, n), +B: mx.Mat(C, n, o)) -> mx.Mat(C, m, o):
  match m:
    case 0n:
      V.VNil{}
    case 1n+p:
      match A:
        case V.VCon{a, As}:
          V.VCon{mx.vm(~C, ~r, n, o, a, B), mx.mmul(~C, ~r, p, n, o, As, B)}

# Agda's _·ᵥ_: (A ·ᵥ v) i = sum (λ j → A i j * v j)
def mx.mv(~C: Data, ~r: R.CRing<C>, m: Nat, +n: Nat, A: mx.Mat(C, m, n), +x: V.Vec(C, n)) -> V.Vec(C, m):
  match m:
    case 0n:
      V.VNil{}
    case 1n+p:
      match A:
        case V.VCon{a, As}:
          V.VCon{mx.dot(~C, ~r, n, a, x), mx.mv(~C, ~r, p, n, As, x)}

# vector congruences
def mx.vadd_cong(~C: Data, ~r: R.CRing<C>, +n: Nat, -u: V.Vec(C, n), -u2: V.Vec(C, n), -w: V.Vec(C, n), -w2: V.Vec(C, n), e: {u == u2 : V.Vec(C, n)}, k: {w == w2 : V.Vec(C, n)}) -> {V.v.add(~C, ~r, n, u, w) == V.v.add(~C, ~r, n, u2, w2) : V.Vec(C, n)}:
  %e : {V.v.add(~C, ~r, n, u, w) == V.v.add(~C, ~r, n, _, w2) : V.Vec(C, n)}
  %k : {V.v.add(~C, ~r, n, u, w) == V.v.add(~C, ~r, n, u, _) : V.Vec(C, n)}
  {==}

# - 0 = 0, entrywise
def mx.neg_zv(~C: Data, ~r: R.CRing<C>, +n: Nat) -> {V.v.neg(~C, ~r, n, mx.zv(~C, ~r, n)) == mx.zv(~C, ~r, n) : V.Vec(C, n)}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      V.v.cons_eq(C, p, R.cr.neg(~C, ~r, R.cr.zero(~C, ~r)), R.cr.zero(~C, ~r), V.v.neg(~C, ~r, p, mx.zv(~C, ~r, p)), mx.zv(~C, ~r, p),
        R.cr.neg_zero(~C, ~r), mx.neg_zv(~C, ~r, p))

# u -ᵛ w = u +ᵛ (-ᵛ w), entrywise by definition
def mx.sub_def(~C: Data, ~r: R.CRing<C>, +n: Nat, +u: V.Vec(C, n), +w: V.Vec(C, n)) -> {mx.sub(~C, ~r, n, u, w) == V.v.add(~C, ~r, n, u, V.v.neg(~C, ~r, n, w)) : V.Vec(C, n)}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match u w:
        case V.VCon{+a, +t} V.VCon{+b, +s}:
          V.v.cons_eq(C, p, R.cr.sub(~C, ~r, a, b), R.cr.sub(~C, ~r, a, b), mx.sub(~C, ~r, p, t, s), V.v.add(~C, ~r, p, t, V.v.neg(~C, ~r, p, s)),
            {==}, mx.sub_def(~C, ~r, p, t, s))

# Agda's A -ᴹ B is A +ᴹ -ᴹ B, row by row
def mx.msub_def(~C: Data, ~r: R.CRing<C>, +m: Nat, +n: Nat, +A: mx.Mat(C, m, n), +B: mx.Mat(C, m, n)) -> {mx.msub(~C, ~r, m, n, A, B) == mx.madd(~C, ~r, m, n, A, mx.mneg(~C, ~r, m, n, B)) : mx.Mat(C, m, n)}:
  match m:
    case 0n:
      {==}
    case 1n+p:
      match A B:
        case V.VCon{+a, +As} V.VCon{+b, +Bs}:
          V.v.cons_eq(V.Vec(C, n), p, mx.sub(~C, ~r, n, a, b), V.v.add(~C, ~r, n, a, V.v.neg(~C, ~r, n, b)), mx.msub(~C, ~r, p, n, As, Bs), mx.madd(~C, ~r, p, n, As, mx.mneg(~C, ~r, p, n, Bs)),
            mx.sub_def(~C, ~r, n, a, b), mx.msub_def(~C, ~r, p, n, As, Bs))

# The matrices m by n form an additive group (Agda's +ᴹ-assoc, +ᴹ-comm,
# +ᴹ-identityˡ, +ᴹ-identityʳ, -ᴹ‿inverseˡ, -ᴹ‿inverseʳ), row by row.

def mx.madd_assoc(~C: Data, ~r: R.CRing<C>, +m: Nat, +n: Nat, +A: mx.Mat(C, m, n), +B: mx.Mat(C, m, n), +D: mx.Mat(C, m, n)) -> {mx.madd(~C, ~r, m, n, mx.madd(~C, ~r, m, n, A, B), D) == mx.madd(~C, ~r, m, n, A, mx.madd(~C, ~r, m, n, B, D)) : mx.Mat(C, m, n)}:
  match m:
    case 0n:
      {==}
    case 1n+p:
      match A B D:
        case V.VCon{+a, +As} V.VCon{+b, +Bs} V.VCon{+d, +Ds}:
          V.v.cons_eq(V.Vec(C, n), p, V.v.add(~C, ~r, n, V.v.add(~C, ~r, n, a, b), d), V.v.add(~C, ~r, n, a, V.v.add(~C, ~r, n, b, d)),
            mx.madd(~C, ~r, p, n, mx.madd(~C, ~r, p, n, As, Bs), Ds), mx.madd(~C, ~r, p, n, As, mx.madd(~C, ~r, p, n, Bs, Ds)),
            V.v.add_assoc(~C, ~r, n, a, b, d), mx.madd_assoc(~C, ~r, p, n, As, Bs, Ds))

def mx.madd_comm(~C: Data, ~r: R.CRing<C>, +m: Nat, +n: Nat, +A: mx.Mat(C, m, n), +B: mx.Mat(C, m, n)) -> {mx.madd(~C, ~r, m, n, A, B) == mx.madd(~C, ~r, m, n, B, A) : mx.Mat(C, m, n)}:
  match m:
    case 0n:
      {==}
    case 1n+p:
      match A B:
        case V.VCon{+a, +As} V.VCon{+b, +Bs}:
          V.v.cons_eq(V.Vec(C, n), p, V.v.add(~C, ~r, n, a, b), V.v.add(~C, ~r, n, b, a), mx.madd(~C, ~r, p, n, As, Bs), mx.madd(~C, ~r, p, n, Bs, As),
            V.v.add_comm(~C, ~r, n, a, b), mx.madd_comm(~C, ~r, p, n, As, Bs))

def mx.madd_idl(~C: Data, ~r: R.CRing<C>, +m: Nat, +n: Nat, +A: mx.Mat(C, m, n)) -> {mx.madd(~C, ~r, m, n, mx.mz(~C, ~r, m, n), A) == A : mx.Mat(C, m, n)}:
  match m:
    case 0n:
      match A:
        case V.VNil{}:
          {==}
    case 1n+p:
      match A:
        case V.VCon{+a, +As}:
          V.v.cons_eq(V.Vec(C, n), p, V.v.add(~C, ~r, n, mx.zv(~C, ~r, n), a), a, mx.madd(~C, ~r, p, n, mx.mz(~C, ~r, p, n), As), As,
            V.v.add_idl(~C, ~r, n, a), mx.madd_idl(~C, ~r, p, n, As))

def mx.madd_idr(~C: Data, ~r: R.CRing<C>, +m: Nat, +n: Nat, +A: mx.Mat(C, m, n)) -> {mx.madd(~C, ~r, m, n, A, mx.mz(~C, ~r, m, n)) == A : mx.Mat(C, m, n)}:
  match m:
    case 0n:
      match A:
        case V.VNil{}:
          {==}
    case 1n+p:
      match A:
        case V.VCon{+a, +As}:
          V.v.cons_eq(V.Vec(C, n), p, V.v.add(~C, ~r, n, a, mx.zv(~C, ~r, n)), a, mx.madd(~C, ~r, p, n, As, mx.mz(~C, ~r, p, n)), As,
            V.v.add_idr(~C, ~r, n, a), mx.madd_idr(~C, ~r, p, n, As))

def mx.mneg_invl(~C: Data, ~r: R.CRing<C>, +m: Nat, +n: Nat, +A: mx.Mat(C, m, n)) -> {mx.madd(~C, ~r, m, n, mx.mneg(~C, ~r, m, n, A), A) == mx.mz(~C, ~r, m, n) : mx.Mat(C, m, n)}:
  match m:
    case 0n:
      {==}
    case 1n+p:
      match A:
        case V.VCon{+a, +As}:
          V.v.cons_eq(V.Vec(C, n), p, V.v.add(~C, ~r, n, V.v.neg(~C, ~r, n, a), a), mx.zv(~C, ~r, n), mx.madd(~C, ~r, p, n, mx.mneg(~C, ~r, p, n, As), As), mx.mz(~C, ~r, p, n),
            V.v.neg_invl(~C, ~r, n, a), mx.mneg_invl(~C, ~r, p, n, As))

def mx.mneg_invr(~C: Data, ~r: R.CRing<C>, +m: Nat, +n: Nat, +A: mx.Mat(C, m, n)) -> {mx.madd(~C, ~r, m, n, A, mx.mneg(~C, ~r, m, n, A)) == mx.mz(~C, ~r, m, n) : mx.Mat(C, m, n)}:
  match m:
    case 0n:
      {==}
    case 1n+p:
      match A:
        case V.VCon{+a, +As}:
          V.v.cons_eq(V.Vec(C, n), p, V.v.add(~C, ~r, n, a, V.v.neg(~C, ~r, n, a)), mx.zv(~C, ~r, n), mx.madd(~C, ~r, p, n, As, mx.mneg(~C, ~r, p, n, As)), mx.mz(~C, ~r, p, n),
            V.v.neg_invr(~C, ~r, n, a), mx.mneg_invr(~C, ~r, p, n, As))

# -ᴹ 0ᴹ = 0ᴹ
def mx.mneg_mz(~C: Data, ~r: R.CRing<C>, +m: Nat, +n: Nat) -> {mx.mneg(~C, ~r, m, n, mx.mz(~C, ~r, m, n)) == mx.mz(~C, ~r, m, n) : mx.Mat(C, m, n)}:
  match m:
    case 0n:
      {==}
    case 1n+p:
      V.v.cons_eq(V.Vec(C, n), p, V.v.neg(~C, ~r, n, mx.zv(~C, ~r, n)), mx.zv(~C, ~r, n), mx.mneg(~C, ~r, p, n, mx.mz(~C, ~r, p, n)), mx.mz(~C, ~r, p, n),
        mx.neg_zv(~C, ~r, n), mx.mneg_mz(~C, ~r, p, n))

# A row vector times a matrix is linear in each argument.

# 0 B = 0
def mx.vm_zero_x(~C: Data, ~r: R.CRing<C>, +n: Nat, +o: Nat, +B: mx.Mat(C, n, o)) -> {mx.vm(~C, ~r, n, o, mx.zv(~C, ~r, n), B) == mx.zv(~C, ~r, o) : V.Vec(C, o)}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match B:
        case V.VCon{+b, +Bs}:
          +z = mx.zv(~C, ~r, o)
          Equal.trans(V.Vec(C, o), V.v.add(~C, ~r, o, V.v.scale(~C, ~r, R.cr.zero(~C, ~r), o, b), mx.vm(~C, ~r, p, o, mx.zv(~C, ~r, p), Bs)), V.v.add(~C, ~r, o, z, z), z,
            mx.vadd_cong(~C, ~r, o, V.v.scale(~C, ~r, R.cr.zero(~C, ~r), o, b), z, mx.vm(~C, ~r, p, o, mx.zv(~C, ~r, p), Bs), z,
              V.v.scale_zero_l(~C, ~r, o, b), mx.vm_zero_x(~C, ~r, p, o, Bs)),
            V.v.add_idl(~C, ~r, o, z))

# (x + y) B = x B + y B
def mx.vm_add_x(~C: Data, ~r: R.CRing<C>, +n: Nat, +o: Nat, +x: V.Vec(C, n), +y: V.Vec(C, n), +B: mx.Mat(C, n, o)) -> {mx.vm(~C, ~r, n, o, V.v.add(~C, ~r, n, x, y), B) == V.v.add(~C, ~r, o, mx.vm(~C, ~r, n, o, x, B), mx.vm(~C, ~r, n, o, y, B)) : V.Vec(C, o)}:
  match n:
    case 0n:
      +z = mx.zv(~C, ~r, o)
      Equal.sym(V.Vec(C, o), V.v.add(~C, ~r, o, z, z), z, V.v.add_idl(~C, ~r, o, z))
    case 1n+p:
      match x y B:
        case V.VCon{+a, +xs} V.VCon{+c, +ys} V.VCon{+b, +Bs}:
          +sa = V.v.scale(~C, ~r, a, o, b)
          +sc = V.v.scale(~C, ~r, c, o, b)
          +vx = mx.vm(~C, ~r, p, o, xs, Bs)
          +vy = mx.vm(~C, ~r, p, o, ys, Bs)
          Equal.trans(V.Vec(C, o), V.v.add(~C, ~r, o, V.v.scale(~C, ~r, R.cr.add(~C, ~r, a, c), o, b), mx.vm(~C, ~r, p, o, V.v.add(~C, ~r, p, xs, ys), Bs)), V.v.add(~C, ~r, o, V.v.add(~C, ~r, o, sa, sc), V.v.add(~C, ~r, o, vx, vy)), V.v.add(~C, ~r, o, V.v.add(~C, ~r, o, sa, vx), V.v.add(~C, ~r, o, sc, vy)),
            mx.vadd_cong(~C, ~r, o, V.v.scale(~C, ~r, R.cr.add(~C, ~r, a, c), o, b), V.v.add(~C, ~r, o, sa, sc), mx.vm(~C, ~r, p, o, V.v.add(~C, ~r, p, xs, ys), Bs), V.v.add(~C, ~r, o, vx, vy),
              V.v.scale_distr(~C, ~r, a, c, o, b), mx.vm_add_x(~C, ~r, p, o, xs, ys, Bs)),
            V.v.add_ex(~C, ~r, o, sa, sc, vx, vy))

# (c x) B = c (x B)
def mx.vm_scale_x(~C: Data, ~r: R.CRing<C>, +c: C, +n: Nat, +o: Nat, +x: V.Vec(C, n), +B: mx.Mat(C, n, o)) -> {mx.vm(~C, ~r, n, o, V.v.scale(~C, ~r, c, n, x), B) == V.v.scale(~C, ~r, c, o, mx.vm(~C, ~r, n, o, x, B)) : V.Vec(C, o)}:
  match n:
    case 0n:
      Equal.sym(V.Vec(C, o), V.v.scale(~C, ~r, c, o, mx.zv(~C, ~r, o)), mx.zv(~C, ~r, o), V.v.scale_zero_r(~C, ~r, c, o))
    case 1n+p:
      match x B:
        case V.VCon{+a, +xs} V.VCon{+b, +Bs}:
          +sab = V.v.scale(~C, ~r, a, o, b)
          +vx = mx.vm(~C, ~r, p, o, xs, Bs)
          Equal.trans(V.Vec(C, o), V.v.add(~C, ~r, o, V.v.scale(~C, ~r, R.cr.mul(~C, ~r, c, a), o, b), mx.vm(~C, ~r, p, o, V.v.scale(~C, ~r, c, p, xs), Bs)), V.v.add(~C, ~r, o, V.v.scale(~C, ~r, c, o, sab), V.v.scale(~C, ~r, c, o, vx)), V.v.scale(~C, ~r, c, o, V.v.add(~C, ~r, o, sab, vx)),
            mx.vadd_cong(~C, ~r, o, V.v.scale(~C, ~r, R.cr.mul(~C, ~r, c, a), o, b), V.v.scale(~C, ~r, c, o, sab), mx.vm(~C, ~r, p, o, V.v.scale(~C, ~r, c, p, xs), Bs), V.v.scale(~C, ~r, c, o, vx),
              V.v.scale_assoc(~C, ~r, c, a, o, b), mx.vm_scale_x(~C, ~r, c, p, o, xs, Bs)),
            Equal.sym(V.Vec(C, o), V.v.scale(~C, ~r, c, o, V.v.add(~C, ~r, o, sab, vx)), V.v.add(~C, ~r, o, V.v.scale(~C, ~r, c, o, sab), V.v.scale(~C, ~r, c, o, vx)), V.v.scale_distl(~C, ~r, c, o, sab, vx)))

# (- x) B = - (x B)
def mx.vm_neg_x(~C: Data, ~r: R.CRing<C>, +n: Nat, +o: Nat, +x: V.Vec(C, n), +B: mx.Mat(C, n, o)) -> {mx.vm(~C, ~r, n, o, V.v.neg(~C, ~r, n, x), B) == V.v.neg(~C, ~r, o, mx.vm(~C, ~r, n, o, x, B)) : V.Vec(C, o)}:
  match n:
    case 0n:
      Equal.sym(V.Vec(C, o), V.v.neg(~C, ~r, o, mx.zv(~C, ~r, o)), mx.zv(~C, ~r, o), mx.neg_zv(~C, ~r, o))
    case 1n+p:
      match x B:
        case V.VCon{+a, +xs} V.VCon{+b, +Bs}:
          +sab = V.v.scale(~C, ~r, a, o, b)
          +vx = mx.vm(~C, ~r, p, o, xs, Bs)
          Equal.trans(V.Vec(C, o), V.v.add(~C, ~r, o, V.v.scale(~C, ~r, R.cr.neg(~C, ~r, a), o, b), mx.vm(~C, ~r, p, o, V.v.neg(~C, ~r, p, xs), Bs)), V.v.add(~C, ~r, o, V.v.neg(~C, ~r, o, sab), V.v.neg(~C, ~r, o, vx)), V.v.neg(~C, ~r, o, V.v.add(~C, ~r, o, sab, vx)),
            mx.vadd_cong(~C, ~r, o, V.v.scale(~C, ~r, R.cr.neg(~C, ~r, a), o, b), V.v.neg(~C, ~r, o, sab), mx.vm(~C, ~r, p, o, V.v.neg(~C, ~r, p, xs), Bs), V.v.neg(~C, ~r, o, vx),
              V.v.scale_negl(~C, ~r, a, o, b), mx.vm_neg_x(~C, ~r, p, o, xs, Bs)),
            Equal.sym(V.Vec(C, o), V.v.neg(~C, ~r, o, V.v.add(~C, ~r, o, sab, vx)), V.v.add(~C, ~r, o, V.v.neg(~C, ~r, o, sab), V.v.neg(~C, ~r, o, vx)), V.v.neg_addv(~C, ~r, o, sab, vx)))

# x (B + B') = x B + x B'
def mx.vm_x_add(~C: Data, ~r: R.CRing<C>, +n: Nat, +o: Nat, +x: V.Vec(C, n), +B: mx.Mat(C, n, o), +B2: mx.Mat(C, n, o)) -> {mx.vm(~C, ~r, n, o, x, mx.madd(~C, ~r, n, o, B, B2)) == V.v.add(~C, ~r, o, mx.vm(~C, ~r, n, o, x, B), mx.vm(~C, ~r, n, o, x, B2)) : V.Vec(C, o)}:
  match n:
    case 0n:
      +z = mx.zv(~C, ~r, o)
      Equal.sym(V.Vec(C, o), V.v.add(~C, ~r, o, z, z), z, V.v.add_idl(~C, ~r, o, z))
    case 1n+p:
      match x B B2:
        case V.VCon{+a, +xs} V.VCon{+b, +Bs} V.VCon{+b2, +B2s}:
          +sb = V.v.scale(~C, ~r, a, o, b)
          +sb2 = V.v.scale(~C, ~r, a, o, b2)
          +vb = mx.vm(~C, ~r, p, o, xs, Bs)
          +vb2 = mx.vm(~C, ~r, p, o, xs, B2s)
          Equal.trans(V.Vec(C, o), V.v.add(~C, ~r, o, V.v.scale(~C, ~r, a, o, V.v.add(~C, ~r, o, b, b2)), mx.vm(~C, ~r, p, o, xs, mx.madd(~C, ~r, p, o, Bs, B2s))), V.v.add(~C, ~r, o, V.v.add(~C, ~r, o, sb, sb2), V.v.add(~C, ~r, o, vb, vb2)), V.v.add(~C, ~r, o, V.v.add(~C, ~r, o, sb, vb), V.v.add(~C, ~r, o, sb2, vb2)),
            mx.vadd_cong(~C, ~r, o, V.v.scale(~C, ~r, a, o, V.v.add(~C, ~r, o, b, b2)), V.v.add(~C, ~r, o, sb, sb2), mx.vm(~C, ~r, p, o, xs, mx.madd(~C, ~r, p, o, Bs, B2s)), V.v.add(~C, ~r, o, vb, vb2),
              V.v.scale_distl(~C, ~r, a, o, b, b2), mx.vm_x_add(~C, ~r, p, o, xs, Bs, B2s)),
            V.v.add_ex(~C, ~r, o, sb, sb2, vb, vb2))

# x (- B) = - (x B)
def mx.vm_x_neg(~C: Data, ~r: R.CRing<C>, +n: Nat, +o: Nat, +x: V.Vec(C, n), +B: mx.Mat(C, n, o)) -> {mx.vm(~C, ~r, n, o, x, mx.mneg(~C, ~r, n, o, B)) == V.v.neg(~C, ~r, o, mx.vm(~C, ~r, n, o, x, B)) : V.Vec(C, o)}:
  match n:
    case 0n:
      Equal.sym(V.Vec(C, o), V.v.neg(~C, ~r, o, mx.zv(~C, ~r, o)), mx.zv(~C, ~r, o), mx.neg_zv(~C, ~r, o))
    case 1n+p:
      match x B:
        case V.VCon{+a, +xs} V.VCon{+b, +Bs}:
          +sab = V.v.scale(~C, ~r, a, o, b)
          +vx = mx.vm(~C, ~r, p, o, xs, Bs)
          Equal.trans(V.Vec(C, o), V.v.add(~C, ~r, o, V.v.scale(~C, ~r, a, o, V.v.neg(~C, ~r, o, b)), mx.vm(~C, ~r, p, o, xs, mx.mneg(~C, ~r, p, o, Bs))), V.v.add(~C, ~r, o, V.v.neg(~C, ~r, o, sab), V.v.neg(~C, ~r, o, vx)), V.v.neg(~C, ~r, o, V.v.add(~C, ~r, o, sab, vx)),
            mx.vadd_cong(~C, ~r, o, V.v.scale(~C, ~r, a, o, V.v.neg(~C, ~r, o, b)), V.v.neg(~C, ~r, o, sab), mx.vm(~C, ~r, p, o, xs, mx.mneg(~C, ~r, p, o, Bs)), V.v.neg(~C, ~r, o, vx),
              V.v.scale_negr(~C, ~r, a, o, b), mx.vm_x_neg(~C, ~r, p, o, xs, Bs)),
            Equal.sym(V.Vec(C, o), V.v.neg(~C, ~r, o, V.v.add(~C, ~r, o, sab, vx)), V.v.add(~C, ~r, o, V.v.neg(~C, ~r, o, sab), V.v.neg(~C, ~r, o, vx)), V.v.neg_addv(~C, ~r, o, sab, vx)))

# x 0 = 0
def mx.vm_x_zero(~C: Data, ~r: R.CRing<C>, +n: Nat, +o: Nat, +x: V.Vec(C, n)) -> {mx.vm(~C, ~r, n, o, x, mx.mz(~C, ~r, n, o)) == mx.zv(~C, ~r, o) : V.Vec(C, o)}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match x:
        case V.VCon{+a, +xs}:
          +z = mx.zv(~C, ~r, o)
          Equal.trans(V.Vec(C, o), V.v.add(~C, ~r, o, V.v.scale(~C, ~r, a, o, z), mx.vm(~C, ~r, p, o, xs, mx.mz(~C, ~r, p, o))), V.v.add(~C, ~r, o, z, z), z,
            mx.vadd_cong(~C, ~r, o, V.v.scale(~C, ~r, a, o, z), z, mx.vm(~C, ~r, p, o, xs, mx.mz(~C, ~r, p, o)), z,
              V.v.scale_zero_r(~C, ~r, a, o), mx.vm_x_zero(~C, ~r, p, o, xs)),
            V.v.add_idl(~C, ~r, o, z))

# (x B) D = x (B D): the whole of associativity
def mx.vm_vm(~C: Data, ~r: R.CRing<C>, +n: Nat, +o: Nat, +q: Nat, +x: V.Vec(C, n), +B: mx.Mat(C, n, o), +D: mx.Mat(C, o, q)) -> {mx.vm(~C, ~r, o, q, mx.vm(~C, ~r, n, o, x, B), D) == mx.vm(~C, ~r, n, q, x, mx.mmul(~C, ~r, n, o, q, B, D)) : V.Vec(C, q)}:
  match n:
    case 0n:
      mx.vm_zero_x(~C, ~r, o, q, D)
    case 1n+p:
      match x B:
        case V.VCon{+a, +xs} V.VCon{+b, +Bs}:
          +sab = V.v.scale(~C, ~r, a, o, b)
          +vx = mx.vm(~C, ~r, p, o, xs, Bs)
          Equal.trans(V.Vec(C, q), mx.vm(~C, ~r, o, q, V.v.add(~C, ~r, o, sab, vx), D), V.v.add(~C, ~r, q, mx.vm(~C, ~r, o, q, sab, D), mx.vm(~C, ~r, o, q, vx, D)), V.v.add(~C, ~r, q, V.v.scale(~C, ~r, a, q, mx.vm(~C, ~r, o, q, b, D)), mx.vm(~C, ~r, p, q, xs, mx.mmul(~C, ~r, p, o, q, Bs, D))),
            mx.vm_add_x(~C, ~r, o, q, sab, vx, D),
            mx.vadd_cong(~C, ~r, q, mx.vm(~C, ~r, o, q, sab, D), V.v.scale(~C, ~r, a, q, mx.vm(~C, ~r, o, q, b, D)), mx.vm(~C, ~r, o, q, vx, D), mx.vm(~C, ~r, p, q, xs, mx.mmul(~C, ~r, p, o, q, Bs, D)),
              mx.vm_scale_x(~C, ~r, a, o, q, b, D), mx.vm_vm(~C, ~r, p, o, q, xs, Bs, D)))

# The matrix ring's product laws, row by row.

# ·ᴹ-assoc
def mx.mmul_assoc(~C: Data, ~r: R.CRing<C>, +m: Nat, +n: Nat, +o: Nat, +q: Nat, +A: mx.Mat(C, m, n), +B: mx.Mat(C, n, o), +D: mx.Mat(C, o, q)) -> {mx.mmul(~C, ~r, m, o, q, mx.mmul(~C, ~r, m, n, o, A, B), D) == mx.mmul(~C, ~r, m, n, q, A, mx.mmul(~C, ~r, n, o, q, B, D)) : mx.Mat(C, m, q)}:
  match m:
    case 0n:
      {==}
    case 1n+p:
      match A:
        case V.VCon{+a, +As}:
          V.v.cons_eq(V.Vec(C, q), p, mx.vm(~C, ~r, o, q, mx.vm(~C, ~r, n, o, a, B), D), mx.vm(~C, ~r, n, q, a, mx.mmul(~C, ~r, n, o, q, B, D)),
            mx.mmul(~C, ~r, p, o, q, mx.mmul(~C, ~r, p, n, o, As, B), D), mx.mmul(~C, ~r, p, n, q, As, mx.mmul(~C, ~r, n, o, q, B, D)),
            mx.vm_vm(~C, ~r, n, o, q, a, B, D), mx.mmul_assoc(~C, ~r, p, n, o, q, As, B, D))

# ·ᴹ-distribˡ: A (B + B') = A B + A B'
def mx.mmul_distl(~C: Data, ~r: R.CRing<C>, +m: Nat, +n: Nat, +o: Nat, +A: mx.Mat(C, m, n), +B: mx.Mat(C, n, o), +B2: mx.Mat(C, n, o)) -> {mx.mmul(~C, ~r, m, n, o, A, mx.madd(~C, ~r, n, o, B, B2)) == mx.madd(~C, ~r, m, o, mx.mmul(~C, ~r, m, n, o, A, B), mx.mmul(~C, ~r, m, n, o, A, B2)) : mx.Mat(C, m, o)}:
  match m:
    case 0n:
      {==}
    case 1n+p:
      match A:
        case V.VCon{+a, +As}:
          V.v.cons_eq(V.Vec(C, o), p, mx.vm(~C, ~r, n, o, a, mx.madd(~C, ~r, n, o, B, B2)), V.v.add(~C, ~r, o, mx.vm(~C, ~r, n, o, a, B), mx.vm(~C, ~r, n, o, a, B2)),
            mx.mmul(~C, ~r, p, n, o, As, mx.madd(~C, ~r, n, o, B, B2)), mx.madd(~C, ~r, p, o, mx.mmul(~C, ~r, p, n, o, As, B), mx.mmul(~C, ~r, p, n, o, As, B2)),
            mx.vm_x_add(~C, ~r, n, o, a, B, B2), mx.mmul_distl(~C, ~r, p, n, o, As, B, B2))

# ·ᴹ-distribʳ: (A + A') B = A B + A' B
def mx.mmul_distr(~C: Data, ~r: R.CRing<C>, +m: Nat, +n: Nat, +o: Nat, +A: mx.Mat(C, m, n), +A2: mx.Mat(C, m, n), +B: mx.Mat(C, n, o)) -> {mx.mmul(~C, ~r, m, n, o, mx.madd(~C, ~r, m, n, A, A2), B) == mx.madd(~C, ~r, m, o, mx.mmul(~C, ~r, m, n, o, A, B), mx.mmul(~C, ~r, m, n, o, A2, B)) : mx.Mat(C, m, o)}:
  match m:
    case 0n:
      {==}
    case 1n+p:
      match A A2:
        case V.VCon{+a, +As} V.VCon{+a2, +A2s}:
          V.v.cons_eq(V.Vec(C, o), p, mx.vm(~C, ~r, n, o, V.v.add(~C, ~r, n, a, a2), B), V.v.add(~C, ~r, o, mx.vm(~C, ~r, n, o, a, B), mx.vm(~C, ~r, n, o, a2, B)),
            mx.mmul(~C, ~r, p, n, o, mx.madd(~C, ~r, p, n, As, A2s), B), mx.madd(~C, ~r, p, o, mx.mmul(~C, ~r, p, n, o, As, B), mx.mmul(~C, ~r, p, n, o, A2s, B)),
            mx.vm_add_x(~C, ~r, n, o, a, a2, B), mx.mmul_distr(~C, ~r, p, n, o, As, A2s, B))

# ·ᴹ-negˡ: (- A) B = - (A B)
def mx.mmul_negl(~C: Data, ~r: R.CRing<C>, +m: Nat, +n: Nat, +o: Nat, +A: mx.Mat(C, m, n), +B: mx.Mat(C, n, o)) -> {mx.mmul(~C, ~r, m, n, o, mx.mneg(~C, ~r, m, n, A), B) == mx.mneg(~C, ~r, m, o, mx.mmul(~C, ~r, m, n, o, A, B)) : mx.Mat(C, m, o)}:
  match m:
    case 0n:
      {==}
    case 1n+p:
      match A:
        case V.VCon{+a, +As}:
          V.v.cons_eq(V.Vec(C, o), p, mx.vm(~C, ~r, n, o, V.v.neg(~C, ~r, n, a), B), V.v.neg(~C, ~r, o, mx.vm(~C, ~r, n, o, a, B)),
            mx.mmul(~C, ~r, p, n, o, mx.mneg(~C, ~r, p, n, As), B), mx.mneg(~C, ~r, p, o, mx.mmul(~C, ~r, p, n, o, As, B)),
            mx.vm_neg_x(~C, ~r, n, o, a, B), mx.mmul_negl(~C, ~r, p, n, o, As, B))

# ·ᴹ-negʳ: A (- B) = - (A B)
def mx.mmul_negr(~C: Data, ~r: R.CRing<C>, +m: Nat, +n: Nat, +o: Nat, +A: mx.Mat(C, m, n), +B: mx.Mat(C, n, o)) -> {mx.mmul(~C, ~r, m, n, o, A, mx.mneg(~C, ~r, n, o, B)) == mx.mneg(~C, ~r, m, o, mx.mmul(~C, ~r, m, n, o, A, B)) : mx.Mat(C, m, o)}:
  match m:
    case 0n:
      {==}
    case 1n+p:
      match A:
        case V.VCon{+a, +As}:
          V.v.cons_eq(V.Vec(C, o), p, mx.vm(~C, ~r, n, o, a, mx.mneg(~C, ~r, n, o, B)), V.v.neg(~C, ~r, o, mx.vm(~C, ~r, n, o, a, B)),
            mx.mmul(~C, ~r, p, n, o, As, mx.mneg(~C, ~r, n, o, B)), mx.mneg(~C, ~r, p, o, mx.mmul(~C, ~r, p, n, o, As, B)),
            mx.vm_x_neg(~C, ~r, n, o, a, B), mx.mmul_negr(~C, ~r, p, n, o, As, B))

# ·ᴹ-zeroˡ: 0 A = 0
def mx.mmul_zerol(~C: Data, ~r: R.CRing<C>, +m: Nat, +n: Nat, +o: Nat, +A: mx.Mat(C, n, o)) -> {mx.mmul(~C, ~r, m, n, o, mx.mz(~C, ~r, m, n), A) == mx.mz(~C, ~r, m, o) : mx.Mat(C, m, o)}:
  match m:
    case 0n:
      {==}
    case 1n+p:
      V.v.cons_eq(V.Vec(C, o), p, mx.vm(~C, ~r, n, o, mx.zv(~C, ~r, n), A), mx.zv(~C, ~r, o), mx.mmul(~C, ~r, p, n, o, mx.mz(~C, ~r, p, n), A), mx.mz(~C, ~r, p, o),
        mx.vm_zero_x(~C, ~r, n, o, A), mx.mmul_zerol(~C, ~r, p, n, o, A))

# ·ᴹ-zeroʳ: A 0 = 0
def mx.mmul_zeror(~C: Data, ~r: R.CRing<C>, +m: Nat, +n: Nat, +o: Nat, +A: mx.Mat(C, m, n)) -> {mx.mmul(~C, ~r, m, n, o, A, mx.mz(~C, ~r, n, o)) == mx.mz(~C, ~r, m, o) : mx.Mat(C, m, o)}:
  match m:
    case 0n:
      {==}
    case 1n+p:
      match A:
        case V.VCon{+a, +As}:
          V.v.cons_eq(V.Vec(C, o), p, mx.vm(~C, ~r, n, o, a, mx.mz(~C, ~r, n, o)), mx.zv(~C, ~r, o), mx.mmul(~C, ~r, p, n, o, As, mx.mz(~C, ~r, n, o)), mx.mz(~C, ~r, p, o),
            mx.vm_x_zero(~C, ~r, n, o, a), mx.mmul_zeror(~C, ~r, p, n, o, As))

# The identity matrix. Agda's I i j = δ i j, 1 on the diagonal and 0 off it;
# here row 0 is (1, 0, .., 0) and the rest is I of one less, with a column
# of zeros in front.

# a column of zeros in front
def mx.pad(~C: Data, ~r: R.CRing<C>, m: Nat, +n: Nat, A: mx.Mat(C, m, n)) -> mx.Mat(C, m, 1n+n):
  match m:
    case 0n:
      V.VNil{}
    case 1n+p:
      match A:
        case V.VCon{a, As}:
          V.VCon{V.VCon{R.cr.zero(~C, ~r), a}, mx.pad(~C, ~r, p, n, As)}

# Agda's I
def mx.id(~C: Data, ~r: R.CRing<C>, +n: Nat) -> mx.Mat(C, n, n):
  match n:
    case 0n:
      V.VNil{}
    case 1n+p:
      V.VCon{V.VCon{R.cr.one(~C, ~r), mx.zv(~C, ~r, p)}, mx.pad(~C, ~r, p, p, mx.id(~C, ~r, p))}

# Agda's δ i j: the entries of I
def mx.delta(~C: Data, ~r: R.CRing<C>, +n: Nat, i: V.Fin(n), j: V.Fin(n)) -> C:
  V.v.at(C, n, V.v.at(V.Vec(C, n), n, mx.id(~C, ~r, n), i), j)

# x (pad M) = (0, x M)
def mx.vm_pad(~C: Data, ~r: R.CRing<C>, +n: Nat, +o: Nat, +x: V.Vec(C, n), +M: mx.Mat(C, n, o)) -> {mx.vm(~C, ~r, n, 1n+o, x, mx.pad(~C, ~r, n, o, M)) == V.VCon{R.cr.zero(~C, ~r), mx.vm(~C, ~r, n, o, x, M)} : V.Vec(C, 1n+o)}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match x M:
        case V.VCon{+a, +xs} V.VCon{+row, +Ms}:
          +z = R.cr.zero(~C, ~r)
          +hd = {V.VCon{R.cr.mul(~C, ~r, a, z), V.v.scale(~C, ~r, a, o, row)} : V.Vec(C, 1n+o)}
          Equal.trans(V.Vec(C, 1n+o), V.v.add(~C, ~r, 1n+o, hd, mx.vm(~C, ~r, p, 1n+o, xs, mx.pad(~C, ~r, p, o, Ms))), V.v.add(~C, ~r, 1n+o, hd, V.VCon{z, mx.vm(~C, ~r, p, o, xs, Ms)}), V.VCon{z, mx.vm(~C, ~r, 1n+p, o, V.VCon{a, xs}, V.VCon{row, Ms})},
            Equal.cong(V.Vec(C, 1n+o), V.Vec(C, 1n+o), y => V.v.add(~C, ~r, 1n+o, hd, y), mx.vm(~C, ~r, p, 1n+o, xs, mx.pad(~C, ~r, p, o, Ms)), V.VCon{z, mx.vm(~C, ~r, p, o, xs, Ms)}, mx.vm_pad(~C, ~r, p, o, xs, Ms)),
            V.v.cons_eq(C, o, R.cr.add(~C, ~r, R.cr.mul(~C, ~r, a, z), z), z, mx.vm(~C, ~r, 1n+p, o, V.VCon{a, xs}, V.VCon{row, Ms}), mx.vm(~C, ~r, 1n+p, o, V.VCon{a, xs}, V.VCon{row, Ms}),
              Equal.trans(C, R.cr.add(~C, ~r, R.cr.mul(~C, ~r, a, z), z), R.cr.mul(~C, ~r, a, z), z, R.cr.add_idr(~C, ~r, R.cr.mul(~C, ~r, a, z)), R.cr.zero_r(~C, ~r, a)),
              {==}))

# Agda's ∑-δʳ, for the whole row: x I = x
def mx.vm_id(~C: Data, ~r: R.CRing<C>, +n: Nat, +x: V.Vec(C, n)) -> {mx.vm(~C, ~r, n, n, x, mx.id(~C, ~r, n)) == x : V.Vec(C, n)}:
  match n:
    case 0n:
      match x:
        case V.VNil{}:
          {==}
    case 1n+p:
      match x:
        case V.VCon{+a, +xs}:
          +z = R.cr.zero(~C, ~r)
          +zp = mx.zv(~C, ~r, p)
          +hd = {V.VCon{R.cr.mul(~C, ~r, a, R.cr.one(~C, ~r)), V.v.scale(~C, ~r, a, p, zp)} : V.Vec(C, 1n+p)}
          Equal.trans(V.Vec(C, 1n+p), V.v.add(~C, ~r, 1n+p, hd, mx.vm(~C, ~r, p, 1n+p, xs, mx.pad(~C, ~r, p, p, mx.id(~C, ~r, p)))), V.v.add(~C, ~r, 1n+p, hd, V.VCon{z, mx.vm(~C, ~r, p, p, xs, mx.id(~C, ~r, p))}), V.VCon{a, xs},
            Equal.cong(V.Vec(C, 1n+p), V.Vec(C, 1n+p), y => V.v.add(~C, ~r, 1n+p, hd, y), mx.vm(~C, ~r, p, 1n+p, xs, mx.pad(~C, ~r, p, p, mx.id(~C, ~r, p))), V.VCon{z, mx.vm(~C, ~r, p, p, xs, mx.id(~C, ~r, p))}, mx.vm_pad(~C, ~r, p, p, xs, mx.id(~C, ~r, p))),
            V.v.cons_eq(C, p, R.cr.add(~C, ~r, R.cr.mul(~C, ~r, a, R.cr.one(~C, ~r)), z), a, V.v.add(~C, ~r, p, V.v.scale(~C, ~r, a, p, zp), mx.vm(~C, ~r, p, p, xs, mx.id(~C, ~r, p))), xs,
              Equal.trans(C, R.cr.add(~C, ~r, R.cr.mul(~C, ~r, a, R.cr.one(~C, ~r)), z), R.cr.mul(~C, ~r, a, R.cr.one(~C, ~r)), a, R.cr.add_idr(~C, ~r, R.cr.mul(~C, ~r, a, R.cr.one(~C, ~r))), R.cr.mul_idr(~C, ~r, a)),
              Equal.trans(V.Vec(C, p), V.v.add(~C, ~r, p, V.v.scale(~C, ~r, a, p, zp), mx.vm(~C, ~r, p, p, xs, mx.id(~C, ~r, p))), V.v.add(~C, ~r, p, zp, xs), xs,
                mx.vadd_cong(~C, ~r, p, V.v.scale(~C, ~r, a, p, zp), zp, mx.vm(~C, ~r, p, p, xs, mx.id(~C, ~r, p)), xs, V.v.scale_zero_r(~C, ~r, a, p), mx.vm_id(~C, ~r, p, xs)),
                V.v.add_idl(~C, ~r, p, xs))))

# ·ᴹ-identityʳ: A I = A
def mx.mmul_idr(~C: Data, ~r: R.CRing<C>, +m: Nat, +n: Nat, +A: mx.Mat(C, m, n)) -> {mx.mmul(~C, ~r, m, n, n, A, mx.id(~C, ~r, n)) == A : mx.Mat(C, m, n)}:
  match m:
    case 0n:
      match A:
        case V.VNil{}:
          {==}
    case 1n+p:
      match A:
        case V.VCon{+a, +As}:
          V.v.cons_eq(V.Vec(C, n), p, mx.vm(~C, ~r, n, n, a, mx.id(~C, ~r, n)), a, mx.mmul(~C, ~r, p, n, n, As, mx.id(~C, ~r, n)), As,
            mx.vm_id(~C, ~r, n, a), mx.mmul_idr(~C, ~r, p, n, As))

# (pad M) (b, B) = M B: the zero column meets the first row
def mx.mmul_pad(~C: Data, ~r: R.CRing<C>, +m: Nat, +n: Nat, +o: Nat, +M: mx.Mat(C, m, n), +b: V.Vec(C, o), +Bs: mx.Mat(C, n, o)) -> {mx.mmul(~C, ~r, m, 1n+n, o, mx.pad(~C, ~r, m, n, M), V.VCon{b, Bs}) == mx.mmul(~C, ~r, m, n, o, M, Bs) : mx.Mat(C, m, o)}:
  match m:
    case 0n:
      {==}
    case 1n+p:
      match M:
        case V.VCon{+row, +Ms}:
          +vb = mx.vm(~C, ~r, n, o, row, Bs)
          +zo = mx.zv(~C, ~r, o)
          V.v.cons_eq(V.Vec(C, o), p, V.v.add(~C, ~r, o, V.v.scale(~C, ~r, R.cr.zero(~C, ~r), o, b), vb), vb,
            mx.mmul(~C, ~r, p, 1n+n, o, mx.pad(~C, ~r, p, n, Ms), V.VCon{b, Bs}), mx.mmul(~C, ~r, p, n, o, Ms, Bs),
            Equal.trans(V.Vec(C, o), V.v.add(~C, ~r, o, V.v.scale(~C, ~r, R.cr.zero(~C, ~r), o, b), vb), V.v.add(~C, ~r, o, zo, vb), vb,
              Equal.cong(V.Vec(C, o), V.Vec(C, o), y => V.v.add(~C, ~r, o, y, vb), V.v.scale(~C, ~r, R.cr.zero(~C, ~r), o, b), zo, V.v.scale_zero_l(~C, ~r, o, b)),
              V.v.add_idl(~C, ~r, o, vb)),
            mx.mmul_pad(~C, ~r, p, n, o, Ms, b, Bs))

# ·ᴹ-identityˡ: I A = A
def mx.mmul_idl(~C: Data, ~r: R.CRing<C>, +n: Nat, +o: Nat, +A: mx.Mat(C, n, o)) -> {mx.mmul(~C, ~r, n, n, o, mx.id(~C, ~r, n), A) == A : mx.Mat(C, n, o)}:
  match n:
    case 0n:
      match A:
        case V.VNil{}:
          {==}
    case 1n+p:
      match A:
        case V.VCon{+b, +Bs}:
          +zo = mx.zv(~C, ~r, o)
          +one = R.cr.one(~C, ~r)
          V.v.cons_eq(V.Vec(C, o), p, V.v.add(~C, ~r, o, V.v.scale(~C, ~r, one, o, b), mx.vm(~C, ~r, p, o, mx.zv(~C, ~r, p), Bs)), b,
            mx.mmul(~C, ~r, p, 1n+p, o, mx.pad(~C, ~r, p, p, mx.id(~C, ~r, p)), V.VCon{b, Bs}), Bs,
            Equal.trans(V.Vec(C, o), V.v.add(~C, ~r, o, V.v.scale(~C, ~r, one, o, b), mx.vm(~C, ~r, p, o, mx.zv(~C, ~r, p), Bs)), V.v.add(~C, ~r, o, b, zo), b,
              mx.vadd_cong(~C, ~r, o, V.v.scale(~C, ~r, one, o, b), b, mx.vm(~C, ~r, p, o, mx.zv(~C, ~r, p), Bs), zo, V.v.scale_one(~C, ~r, o, b), mx.vm_zero_x(~C, ~r, p, o, Bs)),
              V.v.add_idr(~C, ~r, o, b)),
            Equal.trans(mx.Mat(C, p, o), mx.mmul(~C, ~r, p, 1n+p, o, mx.pad(~C, ~r, p, p, mx.id(~C, ~r, p)), V.VCon{b, Bs}), mx.mmul(~C, ~r, p, p, o, mx.id(~C, ~r, p), Bs), Bs,
              mx.mmul_pad(~C, ~r, p, p, o, mx.id(~C, ~r, p), b, Bs), mx.mmul_idl(~C, ~r, p, o, Bs)))

# The unweighted inner product, from the weighted one at weight 1.

# ⟨ u , v ⟩ = ⟨ v , u ⟩
def mx.dot_comm(~C: Data, ~r: R.CRing<C>, +n: Nat, +u: V.Vec(C, n), +w: V.Vec(C, n)) -> {mx.dot(~C, ~r, n, u, w) == mx.dot(~C, ~r, n, w, u) : C}:
  %mx.mul_comm(~C, ~r, n, u, w) : {mx.dot(~C, ~r, n, u, w) == V.v.sum(~C, ~r, n, _) : C}
  {==}

# ⟨ 0ᵛ , u ⟩ = 0
def mx.dot_zero_l(~C: Data, ~r: R.CRing<C>, +n: Nat, +u: V.Vec(C, n)) -> {mx.dot(~C, ~r, n, mx.zv(~C, ~r, n), u) == R.cr.zero(~C, ~r) : C}:
  Equal.trans(C, mx.dot(~C, ~r, n, mx.zv(~C, ~r, n), u), mx.dot(~C, ~r, n, u, mx.zv(~C, ~r, n)), R.cr.zero(~C, ~r), mx.dot_comm(~C, ~r, n, mx.zv(~C, ~r, n), u), mx.dot_zero(~C, ~r, n, u))

def mx.dot_addl(~C: Data, ~r: R.CRing<C>, +n: Nat, +u: V.Vec(C, n), +u2: V.Vec(C, n), +w: V.Vec(C, n)) -> {mx.dot(~C, ~r, n, V.v.add(~C, ~r, n, u, u2), w) == R.cr.add(~C, ~r, mx.dot(~C, ~r, n, u, w), mx.dot(~C, ~r, n, u2, w)) : C}:
  +ones = V.v.rep(~C, n, R.cr.one(~C, ~r))
  %mx.dotw_unweighted(~C, ~r, n, u, w) : {mx.dot(~C, ~r, n, V.v.add(~C, ~r, n, u, u2), w) == R.cr.add(~C, ~r, _, mx.dot(~C, ~r, n, u2, w)) : C}
  %mx.dotw_unweighted(~C, ~r, n, u2, w) : {mx.dot(~C, ~r, n, V.v.add(~C, ~r, n, u, u2), w) == R.cr.add(~C, ~r, mx.dotw(~C, ~r, n, u, w, ones), _) : C}
  %mx.dotw_unweighted(~C, ~r, n, V.v.add(~C, ~r, n, u, u2), w) : {_ == R.cr.add(~C, ~r, mx.dotw(~C, ~r, n, u, w, ones), mx.dotw(~C, ~r, n, u2, w, ones)) : C}
  mx.dotw_addl(~C, ~r, n, u, u2, w, ones)

def mx.dot_addr(~C: Data, ~r: R.CRing<C>, +n: Nat, +u: V.Vec(C, n), +w: V.Vec(C, n), +w2: V.Vec(C, n)) -> {mx.dot(~C, ~r, n, u, V.v.add(~C, ~r, n, w, w2)) == R.cr.add(~C, ~r, mx.dot(~C, ~r, n, u, w), mx.dot(~C, ~r, n, u, w2)) : C}:
  +ones = V.v.rep(~C, n, R.cr.one(~C, ~r))
  %mx.dotw_unweighted(~C, ~r, n, u, w) : {mx.dot(~C, ~r, n, u, V.v.add(~C, ~r, n, w, w2)) == R.cr.add(~C, ~r, _, mx.dot(~C, ~r, n, u, w2)) : C}
  %mx.dotw_unweighted(~C, ~r, n, u, w2) : {mx.dot(~C, ~r, n, u, V.v.add(~C, ~r, n, w, w2)) == R.cr.add(~C, ~r, mx.dotw(~C, ~r, n, u, w, ones), _) : C}
  %mx.dotw_unweighted(~C, ~r, n, u, V.v.add(~C, ~r, n, w, w2)) : {_ == R.cr.add(~C, ~r, mx.dotw(~C, ~r, n, u, w, ones), mx.dotw(~C, ~r, n, u, w2, ones)) : C}
  mx.dotw_addr(~C, ~r, n, u, w, w2, ones)

def mx.dot_scalel(~C: Data, ~r: R.CRing<C>, +c: C, +n: Nat, +u: V.Vec(C, n), +w: V.Vec(C, n)) -> {mx.dot(~C, ~r, n, V.v.scale(~C, ~r, c, n, u), w) == R.cr.mul(~C, ~r, c, mx.dot(~C, ~r, n, u, w)) : C}:
  +ones = V.v.rep(~C, n, R.cr.one(~C, ~r))
  %mx.dotw_unweighted(~C, ~r, n, u, w) : {mx.dot(~C, ~r, n, V.v.scale(~C, ~r, c, n, u), w) == R.cr.mul(~C, ~r, c, _) : C}
  %mx.dotw_unweighted(~C, ~r, n, V.v.scale(~C, ~r, c, n, u), w) : {_ == R.cr.mul(~C, ~r, c, mx.dotw(~C, ~r, n, u, w, ones)) : C}
  mx.dotw_scalel(~C, ~r, c, n, u, w, ones)

def mx.dot_scaler(~C: Data, ~r: R.CRing<C>, +c: C, +n: Nat, +u: V.Vec(C, n), +w: V.Vec(C, n)) -> {mx.dot(~C, ~r, n, u, V.v.scale(~C, ~r, c, n, w)) == R.cr.mul(~C, ~r, c, mx.dot(~C, ~r, n, u, w)) : C}:
  %mx.dot_comm(~C, ~r, n, w, u) : {mx.dot(~C, ~r, n, u, V.v.scale(~C, ~r, c, n, w)) == R.cr.mul(~C, ~r, c, _) : C}
  %mx.dot_scalel(~C, ~r, c, n, w, u) : {mx.dot(~C, ~r, n, u, V.v.scale(~C, ~r, c, n, w)) == _ : C}
  mx.dot_comm(~C, ~r, n, u, V.v.scale(~C, ~r, c, n, w))

def mx.dot_negr(~C: Data, ~r: R.CRing<C>, +n: Nat, +u: V.Vec(C, n), +w: V.Vec(C, n)) -> {mx.dot(~C, ~r, n, u, V.v.neg(~C, ~r, n, w)) == R.cr.neg(~C, ~r, mx.dot(~C, ~r, n, u, w)) : C}:
  +ones = V.v.rep(~C, n, R.cr.one(~C, ~r))
  %mx.dot_comm(~C, ~r, n, w, u) : {mx.dot(~C, ~r, n, u, V.v.neg(~C, ~r, n, w)) == R.cr.neg(~C, ~r, _) : C}
  %mx.dotw_unweighted(~C, ~r, n, w, u) : {mx.dot(~C, ~r, n, u, V.v.neg(~C, ~r, n, w)) == R.cr.neg(~C, ~r, _) : C}
  %mx.dotw_negl(~C, ~r, n, w, u, ones) : {mx.dot(~C, ~r, n, u, V.v.neg(~C, ~r, n, w)) == _ : C}
  +nw = V.v.neg(~C, ~r, n, w)
  Equal.trans(C, mx.dot(~C, ~r, n, u, nw), mx.dot(~C, ~r, n, nw, u), mx.dotw(~C, ~r, n, nw, u, ones),
    mx.dot_comm(~C, ~r, n, u, nw),
    Equal.sym(C, mx.dotw(~C, ~r, n, nw, u, ones), mx.dot(~C, ~r, n, nw, u), mx.dotw_unweighted(~C, ~r, n, nw, u)))

# Matrices against vectors.

# (pad M) (v0, v) = M v
def mx.mv_pad(~C: Data, ~r: R.CRing<C>, +m: Nat, +n: Nat, +M: mx.Mat(C, m, n), +v0: C, +vs: V.Vec(C, n)) -> {mx.mv(~C, ~r, m, 1n+n, mx.pad(~C, ~r, m, n, M), V.VCon{v0, vs}) == mx.mv(~C, ~r, m, n, M, vs) : V.Vec(C, m)}:
  match m:
    case 0n:
      {==}
    case 1n+p:
      match M:
        case V.VCon{+row, +Ms}:
          +d = mx.dot(~C, ~r, n, row, vs)
          +z = R.cr.zero(~C, ~r)
          V.v.cons_eq(C, p, R.cr.add(~C, ~r, R.cr.mul(~C, ~r, z, v0), d), d, mx.mv(~C, ~r, p, 1n+n, mx.pad(~C, ~r, p, n, Ms), V.VCon{v0, vs}), mx.mv(~C, ~r, p, n, Ms, vs),
            Equal.trans(C, R.cr.add(~C, ~r, R.cr.mul(~C, ~r, z, v0), d), R.cr.add(~C, ~r, z, d), d,
              Equal.cong(C, C, y => R.cr.add(~C, ~r, y, d), R.cr.mul(~C, ~r, z, v0), z, R.cr.zero_l(~C, ~r, v0)),
              R.cr.add_idl(~C, ~r, d)),
            mx.mv_pad(~C, ~r, p, n, Ms, v0, vs))

# ·ᵥ-identity: I v = v
def mx.mv_id(~C: Data, ~r: R.CRing<C>, +n: Nat, +x: V.Vec(C, n)) -> {mx.mv(~C, ~r, n, n, mx.id(~C, ~r, n), x) == x : V.Vec(C, n)}:
  match n:
    case 0n:
      match x:
        case V.VNil{}:
          {==}
    case 1n+p:
      match x:
        case V.VCon{+a, +xs}:
          +one = R.cr.one(~C, ~r)
          +z = R.cr.zero(~C, ~r)
          V.v.cons_eq(C, p, R.cr.add(~C, ~r, R.cr.mul(~C, ~r, one, a), mx.dot(~C, ~r, p, mx.zv(~C, ~r, p), xs)), a,
            mx.mv(~C, ~r, p, 1n+p, mx.pad(~C, ~r, p, p, mx.id(~C, ~r, p)), V.VCon{a, xs}), xs,
            Equal.trans(C, R.cr.add(~C, ~r, R.cr.mul(~C, ~r, one, a), mx.dot(~C, ~r, p, mx.zv(~C, ~r, p), xs)), R.cr.add(~C, ~r, a, z), a,
              R.cr.add_cong(~C, ~r, R.cr.mul(~C, ~r, one, a), a, mx.dot(~C, ~r, p, mx.zv(~C, ~r, p), xs), z, R.cr.mul_idl(~C, ~r, a), mx.dot_zero_l(~C, ~r, p, xs)),
              R.cr.add_idr(~C, ~r, a)),
            Equal.trans(V.Vec(C, p), mx.mv(~C, ~r, p, 1n+p, mx.pad(~C, ~r, p, p, mx.id(~C, ~r, p)), V.VCon{a, xs}), mx.mv(~C, ~r, p, p, mx.id(~C, ~r, p), xs), xs,
              mx.mv_pad(~C, ~r, p, p, mx.id(~C, ~r, p), a, xs), mx.mv_id(~C, ~r, p, xs)))

# ·ᵥ-+: A (u + v) = A u + A v
def mx.mv_add(~C: Data, ~r: R.CRing<C>, +m: Nat, +n: Nat, +A: mx.Mat(C, m, n), +u: V.Vec(C, n), +w: V.Vec(C, n)) -> {mx.mv(~C, ~r, m, n, A, V.v.add(~C, ~r, n, u, w)) == V.v.add(~C, ~r, m, mx.mv(~C, ~r, m, n, A, u), mx.mv(~C, ~r, m, n, A, w)) : V.Vec(C, m)}:
  match m:
    case 0n:
      {==}
    case 1n+p:
      match A:
        case V.VCon{+a, +As}:
          V.v.cons_eq(C, p, mx.dot(~C, ~r, n, a, V.v.add(~C, ~r, n, u, w)), R.cr.add(~C, ~r, mx.dot(~C, ~r, n, a, u), mx.dot(~C, ~r, n, a, w)),
            mx.mv(~C, ~r, p, n, As, V.v.add(~C, ~r, n, u, w)), V.v.add(~C, ~r, p, mx.mv(~C, ~r, p, n, As, u), mx.mv(~C, ~r, p, n, As, w)),
            mx.dot_addr(~C, ~r, n, a, u, w), mx.mv_add(~C, ~r, p, n, As, u, w))

# +ᴹ-·ᵥ: (A + B) v = A v + B v
def mx.madd_mv(~C: Data, ~r: R.CRing<C>, +m: Nat, +n: Nat, +A: mx.Mat(C, m, n), +B: mx.Mat(C, m, n), +x: V.Vec(C, n)) -> {mx.mv(~C, ~r, m, n, mx.madd(~C, ~r, m, n, A, B), x) == V.v.add(~C, ~r, m, mx.mv(~C, ~r, m, n, A, x), mx.mv(~C, ~r, m, n, B, x)) : V.Vec(C, m)}:
  match m:
    case 0n:
      {==}
    case 1n+p:
      match A B:
        case V.VCon{+a, +As} V.VCon{+b, +Bs}:
          V.v.cons_eq(C, p, mx.dot(~C, ~r, n, V.v.add(~C, ~r, n, a, b), x), R.cr.add(~C, ~r, mx.dot(~C, ~r, n, a, x), mx.dot(~C, ~r, n, b, x)),
            mx.mv(~C, ~r, p, n, mx.madd(~C, ~r, p, n, As, Bs), x), V.v.add(~C, ~r, p, mx.mv(~C, ~r, p, n, As, x), mx.mv(~C, ~r, p, n, Bs, x)),
            mx.dot_addl(~C, ~r, n, a, b, x), mx.madd_mv(~C, ~r, p, n, As, Bs, x))

# ·ᵥ-neg: A (- v) = - (A v)
def mx.mv_neg(~C: Data, ~r: R.CRing<C>, +m: Nat, +n: Nat, +A: mx.Mat(C, m, n), +x: V.Vec(C, n)) -> {mx.mv(~C, ~r, m, n, A, V.v.neg(~C, ~r, n, x)) == V.v.neg(~C, ~r, m, mx.mv(~C, ~r, m, n, A, x)) : V.Vec(C, m)}:
  match m:
    case 0n:
      {==}
    case 1n+p:
      match A:
        case V.VCon{+a, +As}:
          V.v.cons_eq(C, p, mx.dot(~C, ~r, n, a, V.v.neg(~C, ~r, n, x)), R.cr.neg(~C, ~r, mx.dot(~C, ~r, n, a, x)),
            mx.mv(~C, ~r, p, n, As, V.v.neg(~C, ~r, n, x)), V.v.neg(~C, ~r, p, mx.mv(~C, ~r, p, n, As, x)),
            mx.dot_negr(~C, ~r, n, a, x), mx.mv_neg(~C, ~r, p, n, As, x))

# ·ᵥ-·: A (c v) = c (A v)
def mx.mv_scale(~C: Data, ~r: R.CRing<C>, +c: C, +m: Nat, +n: Nat, +A: mx.Mat(C, m, n), +x: V.Vec(C, n)) -> {mx.mv(~C, ~r, m, n, A, V.v.scale(~C, ~r, c, n, x)) == V.v.scale(~C, ~r, c, m, mx.mv(~C, ~r, m, n, A, x)) : V.Vec(C, m)}:
  match m:
    case 0n:
      {==}
    case 1n+p:
      match A:
        case V.VCon{+a, +As}:
          V.v.cons_eq(C, p, mx.dot(~C, ~r, n, a, V.v.scale(~C, ~r, c, n, x)), R.cr.mul(~C, ~r, c, mx.dot(~C, ~r, n, a, x)),
            mx.mv(~C, ~r, p, n, As, V.v.scale(~C, ~r, c, n, x)), V.v.scale(~C, ~r, c, p, mx.mv(~C, ~r, p, n, As, x)),
            mx.dot_scaler(~C, ~r, c, n, a, x), mx.mv_scale(~C, ~r, c, p, n, As, x))

# ⟨ x B , v ⟩ = ⟨ x , B v ⟩
def mx.dot_vm(~C: Data, ~r: R.CRing<C>, +n: Nat, +o: Nat, +x: V.Vec(C, n), +B: mx.Mat(C, n, o), +w: V.Vec(C, o)) -> {mx.dot(~C, ~r, o, mx.vm(~C, ~r, n, o, x, B), w) == mx.dot(~C, ~r, n, x, mx.mv(~C, ~r, n, o, B, w)) : C}:
  match n:
    case 0n:
      mx.dot_zero_l(~C, ~r, o, w)
    case 1n+p:
      match x B:
        case V.VCon{+a, +xs} V.VCon{+b, +Bs}:
          +sab = V.v.scale(~C, ~r, a, o, b)
          +vx = mx.vm(~C, ~r, p, o, xs, Bs)
          Equal.trans(C, mx.dot(~C, ~r, o, V.v.add(~C, ~r, o, sab, vx), w), R.cr.add(~C, ~r, mx.dot(~C, ~r, o, sab, w), mx.dot(~C, ~r, o, vx, w)), R.cr.add(~C, ~r, R.cr.mul(~C, ~r, a, mx.dot(~C, ~r, o, b, w)), mx.dot(~C, ~r, p, xs, mx.mv(~C, ~r, p, o, Bs, w))),
            mx.dot_addl(~C, ~r, o, sab, vx, w),
            R.cr.add_cong(~C, ~r, mx.dot(~C, ~r, o, sab, w), R.cr.mul(~C, ~r, a, mx.dot(~C, ~r, o, b, w)), mx.dot(~C, ~r, o, vx, w), mx.dot(~C, ~r, p, xs, mx.mv(~C, ~r, p, o, Bs, w)),
              mx.dot_scalel(~C, ~r, a, o, b, w), mx.dot_vm(~C, ~r, p, o, xs, Bs, w)))

# ·ᵥ-·ᴹ: (A B) v = A (B v)
def mx.mv_mmul(~C: Data, ~r: R.CRing<C>, +m: Nat, +n: Nat, +o: Nat, +A: mx.Mat(C, m, n), +B: mx.Mat(C, n, o), +x: V.Vec(C, o)) -> {mx.mv(~C, ~r, m, o, mx.mmul(~C, ~r, m, n, o, A, B), x) == mx.mv(~C, ~r, m, n, A, mx.mv(~C, ~r, n, o, B, x)) : V.Vec(C, m)}:
  match m:
    case 0n:
      {==}
    case 1n+p:
      match A:
        case V.VCon{+a, +As}:
          V.v.cons_eq(C, p, mx.dot(~C, ~r, o, mx.vm(~C, ~r, n, o, a, B), x), mx.dot(~C, ~r, n, a, mx.mv(~C, ~r, n, o, B, x)),
            mx.mv(~C, ~r, p, o, mx.mmul(~C, ~r, p, n, o, As, B), x), mx.mv(~C, ~r, p, n, As, mx.mv(~C, ~r, n, o, B, x)),
            mx.dot_vm(~C, ~r, n, o, a, B, x), mx.mv_mmul(~C, ~r, p, n, o, As, B, x))

# Concatenation, for Sample's χ²-++.

# (u ++ u2) - (w ++ w2) = (u - w) ++ (u2 - w2)
def mx.sub_app(~C: Data, ~r: R.CRing<C>, +m: Nat, +n: Nat, u: V.Vec(C, m), +u2: V.Vec(C, n), w: V.Vec(C, m), +w2: V.Vec(C, n)) -> {mx.sub(~C, ~r, Nat.add(m, n), V.v.app(~C, m, n, u, u2), V.v.app(~C, m, n, w, w2)) == V.v.app(~C, m, n, mx.sub(~C, ~r, m, u, w), mx.sub(~C, ~r, n, u2, w2)) : V.Vec(C, Nat.add(m, n))}:
  match m:
    case 0n:
      match u w:
        case V.VNil{} V.VNil{}:
          {==}
    case 1n+p:
      match u w:
        case V.VCon{+a, +t} V.VCon{+b, +s}:
          V.v.cons_eq(C, Nat.add(p, n), R.cr.sub(~C, ~r, a, b), R.cr.sub(~C, ~r, a, b),
            mx.sub(~C, ~r, Nat.add(p, n), V.v.app(~C, p, n, t, u2), V.v.app(~C, p, n, s, w2)), V.v.app(~C, p, n, mx.sub(~C, ~r, p, t, s), mx.sub(~C, ~r, n, u2, w2)),
            {==}, mx.sub_app(~C, ~r, p, n, t, u2, s, w2))

# ⟨ u ++ u2 , w ++ w2 ⟩[ z ++ z2 ] = ⟨ u , w ⟩[ z ] + ⟨ u2 , w2 ⟩[ z2 ]
def mx.dotw_app(~C: Data, ~r: R.CRing<C>, +m: Nat, +n: Nat, +u: V.Vec(C, m), +u2: V.Vec(C, n), +w: V.Vec(C, m), +w2: V.Vec(C, n), +z: V.Vec(C, m), +z2: V.Vec(C, n)) -> {mx.dotw(~C, ~r, Nat.add(m, n), V.v.app(~C, m, n, u, u2), V.v.app(~C, m, n, w, w2), V.v.app(~C, m, n, z, z2)) == R.cr.add(~C, ~r, mx.dotw(~C, ~r, m, u, w, z), mx.dotw(~C, ~r, n, u2, w2, z2)) : C}:
  +N = Nat.add(m, n)
  +zz = V.v.app(~C, m, n, z, z2)
  +uw = V.v.mul(~C, ~r, m, u, w)
  +uw2 = V.v.mul(~C, ~r, n, u2, w2)
  +a1 = V.v.mul(~C, ~r, m, z, uw)
  +a2 = V.v.mul(~C, ~r, n, z2, uw2)
  +uwN = V.v.mul(~C, ~r, N, V.v.app(~C, m, n, u, u2), V.v.app(~C, m, n, w, w2))
  Equal.trans(C, V.v.sum(~C, ~r, N, V.v.mul(~C, ~r, N, zz, uwN)), V.v.sum(~C, ~r, N, V.v.mul(~C, ~r, N, zz, V.v.app(~C, m, n, uw, uw2))), R.cr.add(~C, ~r, V.v.sum(~C, ~r, m, a1), V.v.sum(~C, ~r, n, a2)),
    Equal.cong(V.Vec(C, N), C, y => V.v.sum(~C, ~r, N, V.v.mul(~C, ~r, N, zz, y)), uwN, V.v.app(~C, m, n, uw, uw2), V.v.mul_app(~C, ~r, m, n, u, u2, w, w2)),
    Equal.trans(C, V.v.sum(~C, ~r, N, V.v.mul(~C, ~r, N, zz, V.v.app(~C, m, n, uw, uw2))), V.v.sum(~C, ~r, N, V.v.app(~C, m, n, a1, a2)), R.cr.add(~C, ~r, V.v.sum(~C, ~r, m, a1), V.v.sum(~C, ~r, n, a2)),
      Equal.cong(V.Vec(C, N), C, y => V.v.sum(~C, ~r, N, y), V.v.mul(~C, ~r, N, zz, V.v.app(~C, m, n, uw, uw2)), V.v.app(~C, m, n, a1, a2), V.v.mul_app(~C, ~r, m, n, z, z2, uw, uw2)),
      V.v.sum_app(~C, ~r, m, n, a1, a2)))

# ⟨ u ++ u2 , w ++ w2 ⟩ = ⟨ u , w ⟩ + ⟨ u2 , w2 ⟩
def mx.dot_app(~C: Data, ~r: R.CRing<C>, +m: Nat, +n: Nat, +u: V.Vec(C, m), +u2: V.Vec(C, n), +w: V.Vec(C, m), +w2: V.Vec(C, n)) -> {mx.dot(~C, ~r, Nat.add(m, n), V.v.app(~C, m, n, u, u2), V.v.app(~C, m, n, w, w2)) == R.cr.add(~C, ~r, mx.dot(~C, ~r, m, u, w), mx.dot(~C, ~r, n, u2, w2)) : C}:
  +N = Nat.add(m, n)
  +uw = V.v.mul(~C, ~r, m, u, w)
  +uw2 = V.v.mul(~C, ~r, n, u2, w2)
  Equal.trans(C, V.v.sum(~C, ~r, N, V.v.mul(~C, ~r, N, V.v.app(~C, m, n, u, u2), V.v.app(~C, m, n, w, w2))), V.v.sum(~C, ~r, N, V.v.app(~C, m, n, uw, uw2)), R.cr.add(~C, ~r, V.v.sum(~C, ~r, m, uw), V.v.sum(~C, ~r, n, uw2)),
    Equal.cong(V.Vec(C, N), C, y => V.v.sum(~C, ~r, N, y), V.v.mul(~C, ~r, N, V.v.app(~C, m, n, u, u2), V.v.app(~C, m, n, w, w2)), V.v.app(~C, m, n, uw, uw2), V.v.mul_app(~C, ~r, m, n, u, u2, w, w2)),
    V.v.sum_app(~C, ~r, m, n, uw, uw2))

# rearranging both sides by one permutation keeps ⟨ u , w ⟩
def mx.dot_perm(~C: Data, ~r: R.CRing<C>, +n: Nat, +pi: V.Perm(n), +u: V.Vec(C, n), +w: V.Vec(C, n)) -> {mx.dot(~C, ~r, n, V.v.perm(~C, n, pi, u), V.v.perm(~C, n, pi, w)) == mx.dot(~C, ~r, n, u, w) : C}:
  +uw = V.v.mul(~C, ~r, n, u, w)
  Equal.trans(C, V.v.sum(~C, ~r, n, V.v.mul(~C, ~r, n, V.v.perm(~C, n, pi, u), V.v.perm(~C, n, pi, w))), V.v.sum(~C, ~r, n, V.v.perm(~C, n, pi, uw)), V.v.sum(~C, ~r, n, uw),
    Equal.cong(V.Vec(C, n), C, y => V.v.sum(~C, ~r, n, y), V.v.mul(~C, ~r, n, V.v.perm(~C, n, pi, u), V.v.perm(~C, n, pi, w)), V.v.perm(~C, n, pi, uw), V.v.mul_perm(~C, ~r, n, pi, u, w)),
    V.v.sum_perm(~C, ~r, n, pi, uw))

# Transposes: Agda's (A ᵀ) i j = A j i. No rows transpose to n empty rows,
# and a first row goes in front of the rest's transpose as its first column.

# n empty rows
def mx.nils(~C: Data, n: Nat) -> mx.Mat(C, n, 0n):
  match n:
    case 0n:
      V.VNil{}
    case 1n+p:
      V.VCon{V.VNil{}, mx.nils(~C, p)}

# a column in front: row j of zcons(a, X) is (a j, row j of X)
def mx.zcons(~C: Data, n: Nat, +k: Nat, a: V.Vec(C, n), X: mx.Mat(C, n, k)) -> mx.Mat(C, n, 1n+k):
  match n:
    case 0n:
      V.VNil{}
    case 1n+p:
      match a X:
        case V.VCon{x, xs} V.VCon{row, Xs}:
          V.VCon{V.VCon{x, row}, mx.zcons(~C, p, k, xs, Xs)}

# Agda's _ᵀ
def mx.tr(~C: Data, +m: Nat, +n: Nat, A: mx.Mat(C, m, n)) -> mx.Mat(C, n, m):
  match m:
    case 0n:
      mx.nils(~C, n)
    case 1n+p:
      match A:
        case V.VCon{a, As}:
          mx.zcons(~C, n, p, a, mx.tr(~C, p, n, As))

# column j of B: Agda's λ k → B k j
def mx.col(~C: Data, n: Nat, +o: Nat, B: mx.Mat(C, n, o), +j: V.Fin(o)) -> V.Vec(C, n):
  match n:
    case 0n:
      V.VNil{}
    case 1n+p:
      match B:
        case V.VCon{b, Bs}:
          V.VCon{V.v.at(C, o, b, j), mx.col(~C, p, o, Bs, j)}

def mx.zcons_cong(~C: Data, +n: Nat, +k: Nat, -a: V.Vec(C, n), -b: V.Vec(C, n), -X: mx.Mat(C, n, k), -Y: mx.Mat(C, n, k), e: {a == b : V.Vec(C, n)}, q: {X == Y : mx.Mat(C, n, k)}) -> {mx.zcons(~C, n, k, a, X) == mx.zcons(~C, n, k, b, Y) : mx.Mat(C, n, 1n+k)}:
  %e : {mx.zcons(~C, n, k, a, X) == mx.zcons(~C, n, k, _, Y) : mx.Mat(C, n, 1n+k)}
  %q : {mx.zcons(~C, n, k, a, X) == mx.zcons(~C, n, k, a, _) : mx.Mat(C, n, 1n+k)}
  {==}

def mx.madd_nils(~C: Data, ~r: R.CRing<C>, +n: Nat) -> {mx.madd(~C, ~r, n, 0n, mx.nils(~C, n), mx.nils(~C, n)) == mx.nils(~C, n) : mx.Mat(C, n, 0n)}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      V.v.cons_eq(V.Vec(C, 0n), p, V.VNil{}, V.VNil{}, mx.madd(~C, ~r, p, 0n, mx.nils(~C, p), mx.nils(~C, p)), mx.nils(~C, p), {==}, mx.madd_nils(~C, ~r, p))

def mx.madd_zcons(~C: Data, ~r: R.CRing<C>, +n: Nat, +k: Nat, +a: V.Vec(C, n), +b: V.Vec(C, n), +X: mx.Mat(C, n, k), +Y: mx.Mat(C, n, k)) -> {mx.madd(~C, ~r, n, 1n+k, mx.zcons(~C, n, k, a, X), mx.zcons(~C, n, k, b, Y)) == mx.zcons(~C, n, k, V.v.add(~C, ~r, n, a, b), mx.madd(~C, ~r, n, k, X, Y)) : mx.Mat(C, n, 1n+k)}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match a b X Y:
        case V.VCon{+x, +xs} V.VCon{+y, +ys} V.VCon{+rx, +Xs} V.VCon{+ry, +Ys}:
          V.v.cons_eq(V.Vec(C, 1n+k), p, V.VCon{R.cr.add(~C, ~r, x, y), V.v.add(~C, ~r, k, rx, ry)}, V.VCon{R.cr.add(~C, ~r, x, y), V.v.add(~C, ~r, k, rx, ry)},
            mx.madd(~C, ~r, p, 1n+k, mx.zcons(~C, p, k, xs, Xs), mx.zcons(~C, p, k, ys, Ys)), mx.zcons(~C, p, k, V.v.add(~C, ~r, p, xs, ys), mx.madd(~C, ~r, p, k, Xs, Ys)),
            {==}, mx.madd_zcons(~C, ~r, p, k, xs, ys, Xs, Ys))

# ᵀ-+ᴹ: (A + B)ᵀ = Aᵀ + Bᵀ
def mx.tr_madd(~C: Data, ~r: R.CRing<C>, +m: Nat, +n: Nat, +A: mx.Mat(C, m, n), +B: mx.Mat(C, m, n)) -> {mx.tr(~C, m, n, mx.madd(~C, ~r, m, n, A, B)) == mx.madd(~C, ~r, n, m, mx.tr(~C, m, n, A), mx.tr(~C, m, n, B)) : mx.Mat(C, n, m)}:
  match m:
    case 0n:
      Equal.sym(mx.Mat(C, n, 0n), mx.madd(~C, ~r, n, 0n, mx.nils(~C, n), mx.nils(~C, n)), mx.nils(~C, n), mx.madd_nils(~C, ~r, n))
    case 1n+p:
      match A B:
        case V.VCon{+a, +As} V.VCon{+b, +Bs}:
          +ab = V.v.add(~C, ~r, n, a, b)
          +tAs = mx.tr(~C, p, n, As)
          +tBs = mx.tr(~C, p, n, Bs)
          Equal.trans(mx.Mat(C, n, 1n+p), mx.zcons(~C, n, p, ab, mx.tr(~C, p, n, mx.madd(~C, ~r, p, n, As, Bs))), mx.zcons(~C, n, p, ab, mx.madd(~C, ~r, n, p, tAs, tBs)), mx.madd(~C, ~r, n, 1n+p, mx.zcons(~C, n, p, a, tAs), mx.zcons(~C, n, p, b, tBs)),
            mx.zcons_cong(~C, n, p, ab, ab, mx.tr(~C, p, n, mx.madd(~C, ~r, p, n, As, Bs)), mx.madd(~C, ~r, n, p, tAs, tBs), {==}, mx.tr_madd(~C, ~r, p, n, As, Bs)),
            Equal.sym(mx.Mat(C, n, 1n+p), mx.madd(~C, ~r, n, 1n+p, mx.zcons(~C, n, p, a, tAs), mx.zcons(~C, n, p, b, tBs)), mx.zcons(~C, n, p, ab, mx.madd(~C, ~r, n, p, tAs, tBs)), mx.madd_zcons(~C, ~r, n, p, a, b, tAs, tBs)))

# n empty rows transpose to no rows
def mx.tr_nils(~C: Data, +n: Nat) -> {mx.tr(~C, n, 0n, mx.nils(~C, n)) == V.VNil{} : mx.Mat(C, 0n, n)}:
  match n:
    case 0n:
      {==}
    case 1n+q:
      {==}

# (a in front of X)ᵀ = (a, Xᵀ)
def mx.tr_zcons(~C: Data, +n: Nat, +k: Nat, +a: V.Vec(C, n), +X: mx.Mat(C, n, k)) -> {mx.tr(~C, n, 1n+k, mx.zcons(~C, n, k, a, X)) == V.VCon{a, mx.tr(~C, n, k, X)} : mx.Mat(C, 1n+k, n)}:
  match n:
    case 0n:
      match a:
        case V.VNil{}:
          {==}
    case 1n+q:
      match a X:
        case V.VCon{+x, +xs} V.VCon{+row, +Xs}:
          +xr = {V.VCon{x, row} : V.Vec(C, 1n+k)}
          Equal.cong(mx.Mat(C, 1n+k, q), mx.Mat(C, 1n+k, 1n+q), y => mx.zcons(~C, 1n+k, q, xr, y), mx.tr(~C, q, 1n+k, mx.zcons(~C, q, k, xs, Xs)), V.VCon{xs, mx.tr(~C, q, k, Xs)}, mx.tr_zcons(~C, q, k, xs, Xs))

# Aᵀᵀ = A
def mx.tr_tr(~C: Data, +m: Nat, +n: Nat, +A: mx.Mat(C, m, n)) -> {mx.tr(~C, n, m, mx.tr(~C, m, n, A)) == A : mx.Mat(C, m, n)}:
  match m:
    case 0n:
      match A:
        case V.VNil{}:
          mx.tr_nils(~C, n)
    case 1n+p:
      match A:
        case V.VCon{+a, +As}:
          +tAs = mx.tr(~C, p, n, As)
          Equal.trans(mx.Mat(C, 1n+p, n), mx.tr(~C, n, 1n+p, mx.zcons(~C, n, p, a, tAs)), V.VCon{a, mx.tr(~C, n, p, tAs)}, V.VCon{a, As},
            mx.tr_zcons(~C, n, p, a, tAs),
            V.v.cons_eq(V.Vec(C, n), p, a, a, mx.tr(~C, n, p, tAs), As, {==}, mx.tr_tr(~C, p, n, As)))

def mx.mneg_nils(~C: Data, ~r: R.CRing<C>, +n: Nat) -> {mx.mneg(~C, ~r, n, 0n, mx.nils(~C, n)) == mx.nils(~C, n) : mx.Mat(C, n, 0n)}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      V.v.cons_eq(V.Vec(C, 0n), p, V.VNil{}, V.VNil{}, mx.mneg(~C, ~r, p, 0n, mx.nils(~C, p)), mx.nils(~C, p), {==}, mx.mneg_nils(~C, ~r, p))

def mx.mneg_zcons(~C: Data, ~r: R.CRing<C>, +n: Nat, +k: Nat, +a: V.Vec(C, n), +X: mx.Mat(C, n, k)) -> {mx.mneg(~C, ~r, n, 1n+k, mx.zcons(~C, n, k, a, X)) == mx.zcons(~C, n, k, V.v.neg(~C, ~r, n, a), mx.mneg(~C, ~r, n, k, X)) : mx.Mat(C, n, 1n+k)}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match a X:
        case V.VCon{+x, +xs} V.VCon{+row, +Xs}:
          +h = {V.VCon{R.cr.neg(~C, ~r, x), V.v.neg(~C, ~r, k, row)} : V.Vec(C, 1n+k)}
          V.v.cons_eq(V.Vec(C, 1n+k), p, h, h, mx.mneg(~C, ~r, p, 1n+k, mx.zcons(~C, p, k, xs, Xs)), mx.zcons(~C, p, k, V.v.neg(~C, ~r, p, xs), mx.mneg(~C, ~r, p, k, Xs)), {==}, mx.mneg_zcons(~C, ~r, p, k, xs, Xs))

# (-A)ᵀ = -(Aᵀ)
def mx.tr_mneg(~C: Data, ~r: R.CRing<C>, +m: Nat, +n: Nat, +A: mx.Mat(C, m, n)) -> {mx.tr(~C, m, n, mx.mneg(~C, ~r, m, n, A)) == mx.mneg(~C, ~r, n, m, mx.tr(~C, m, n, A)) : mx.Mat(C, n, m)}:
  match m:
    case 0n:
      Equal.sym(mx.Mat(C, n, 0n), mx.mneg(~C, ~r, n, 0n, mx.nils(~C, n)), mx.nils(~C, n), mx.mneg_nils(~C, ~r, n))
    case 1n+p:
      match A:
        case V.VCon{+a, +As}:
          +na = V.v.neg(~C, ~r, n, a)
          +tAs = mx.tr(~C, p, n, As)
          Equal.trans(mx.Mat(C, n, 1n+p), mx.zcons(~C, n, p, na, mx.tr(~C, p, n, mx.mneg(~C, ~r, p, n, As))), mx.zcons(~C, n, p, na, mx.mneg(~C, ~r, n, p, tAs)), mx.mneg(~C, ~r, n, 1n+p, mx.zcons(~C, n, p, a, tAs)),
            mx.zcons_cong(~C, n, p, na, na, mx.tr(~C, p, n, mx.mneg(~C, ~r, p, n, As)), mx.mneg(~C, ~r, n, p, tAs), {==}, mx.tr_mneg(~C, ~r, p, n, As)),
            Equal.sym(mx.Mat(C, n, 1n+p), mx.mneg(~C, ~r, n, 1n+p, mx.zcons(~C, n, p, a, tAs)), mx.zcons(~C, n, p, na, mx.mneg(~C, ~r, n, p, tAs)), mx.mneg_zcons(~C, ~r, n, p, a, tAs)))

# x (n empty rows) is empty
def mx.vm_nils(~C: Data, ~r: R.CRing<C>, +n: Nat, +x: V.Vec(C, n)) -> {mx.vm(~C, ~r, n, 0n, x, mx.nils(~C, n)) == V.VNil{} : V.Vec(C, 0n)}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match x:
        case V.VCon{+a, +xs}:
          {==}

def mx.mmul_nils(~C: Data, ~r: R.CRing<C>, +o: Nat, +n: Nat, +M: mx.Mat(C, o, n)) -> {mx.mmul(~C, ~r, o, n, 0n, M, mx.nils(~C, n)) == mx.nils(~C, o) : mx.Mat(C, o, 0n)}:
  match o:
    case 0n:
      {==}
    case 1n+q:
      match M:
        case V.VCon{+row, +Ms}:
          V.v.cons_eq(V.Vec(C, 0n), q, mx.vm(~C, ~r, n, 0n, row, mx.nils(~C, n)), V.VNil{}, mx.mmul(~C, ~r, q, n, 0n, Ms, mx.nils(~C, n)), mx.nils(~C, q),
            mx.vm_nils(~C, ~r, n, row), mx.mmul_nils(~C, ~r, q, n, Ms))

# x (a in front of X) = (⟨ x , a ⟩, x X)
def mx.vm_zcons(~C: Data, ~r: R.CRing<C>, +n: Nat, +k: Nat, +x: V.Vec(C, n), +a: V.Vec(C, n), +X: mx.Mat(C, n, k)) -> {mx.vm(~C, ~r, n, 1n+k, x, mx.zcons(~C, n, k, a, X)) == V.VCon{mx.dot(~C, ~r, n, x, a), mx.vm(~C, ~r, n, k, x, X)} : V.Vec(C, 1n+k)}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match x a X:
        case V.VCon{+c, +xs} V.VCon{+y, +ys} V.VCon{+row, +Xs}:
          +hd = {V.VCon{R.cr.mul(~C, ~r, c, y), V.v.scale(~C, ~r, c, k, row)} : V.Vec(C, 1n+k)}
          Equal.cong(V.Vec(C, 1n+k), V.Vec(C, 1n+k), z => V.v.add(~C, ~r, 1n+k, hd, z), mx.vm(~C, ~r, p, 1n+k, xs, mx.zcons(~C, p, k, ys, Xs)), V.VCon{mx.dot(~C, ~r, p, xs, ys), mx.vm(~C, ~r, p, k, xs, Xs)}, mx.vm_zcons(~C, ~r, p, k, xs, ys, Xs))

# M (a in front of X) = (M a in front of M X)
def mx.mmul_zcons(~C: Data, ~r: R.CRing<C>, +o: Nat, +n: Nat, +k: Nat, +M: mx.Mat(C, o, n), +a: V.Vec(C, n), +X: mx.Mat(C, n, k)) -> {mx.mmul(~C, ~r, o, n, 1n+k, M, mx.zcons(~C, n, k, a, X)) == mx.zcons(~C, o, k, mx.mv(~C, ~r, o, n, M, a), mx.mmul(~C, ~r, o, n, k, M, X)) : mx.Mat(C, o, 1n+k)}:
  match o:
    case 0n:
      {==}
    case 1n+q:
      match M:
        case V.VCon{+row, +Ms}:
          V.v.cons_eq(V.Vec(C, 1n+k), q, mx.vm(~C, ~r, n, 1n+k, row, mx.zcons(~C, n, k, a, X)), V.VCon{mx.dot(~C, ~r, n, row, a), mx.vm(~C, ~r, n, k, row, X)},
            mx.mmul(~C, ~r, q, n, 1n+k, Ms, mx.zcons(~C, n, k, a, X)), mx.zcons(~C, q, k, mx.mv(~C, ~r, q, n, Ms, a), mx.mmul(~C, ~r, q, n, k, Ms, X)),
            mx.vm_zcons(~C, ~r, n, k, row, a, X), mx.mmul_zcons(~C, ~r, q, n, k, Ms, a, X))

# (n empty rows) x = 0
def mx.mv_nils(~C: Data, ~r: R.CRing<C>, +o: Nat, +x: V.Vec(C, 0n)) -> {mx.mv(~C, ~r, o, 0n, mx.nils(~C, o), x) == mx.zv(~C, ~r, o) : V.Vec(C, o)}:
  match o:
    case 0n:
      {==}
    case 1n+q:
      V.v.cons_eq(C, q, R.cr.zero(~C, ~r), R.cr.zero(~C, ~r), mx.mv(~C, ~r, q, 0n, mx.nils(~C, q), x), mx.zv(~C, ~r, q), {==}, mx.mv_nils(~C, ~r, q, x))

# (b in front of X) (a, xs) = a b + X xs
def mx.mv_zcons(~C: Data, ~r: R.CRing<C>, +o: Nat, +p: Nat, +b: V.Vec(C, o), +X: mx.Mat(C, o, p), +a: C, +xs: V.Vec(C, p)) -> {mx.mv(~C, ~r, o, 1n+p, mx.zcons(~C, o, p, b, X), V.VCon{a, xs}) == V.v.add(~C, ~r, o, V.v.scale(~C, ~r, a, o, b), mx.mv(~C, ~r, o, p, X, xs)) : V.Vec(C, o)}:
  match o:
    case 0n:
      {==}
    case 1n+q:
      match b X:
        case V.VCon{+bk, +bs} V.VCon{+xr, +Xs}:
          +d = mx.dot(~C, ~r, p, xr, xs)
          V.v.cons_eq(C, q, R.cr.add(~C, ~r, R.cr.mul(~C, ~r, bk, a), d), R.cr.add(~C, ~r, R.cr.mul(~C, ~r, a, bk), d),
            mx.mv(~C, ~r, q, 1n+p, mx.zcons(~C, q, p, bs, Xs), V.VCon{a, xs}), V.v.add(~C, ~r, q, V.v.scale(~C, ~r, a, q, bs), mx.mv(~C, ~r, q, p, Xs, xs)),
            Equal.cong(C, C, y => R.cr.add(~C, ~r, y, d), R.cr.mul(~C, ~r, bk, a), R.cr.mul(~C, ~r, a, bk), R.cr.mul_comm(~C, ~r, bk, a)),
            mx.mv_zcons(~C, ~r, q, p, bs, Xs, a, xs))

# x B = Bᵀ x
def mx.vm_tr(~C: Data, ~r: R.CRing<C>, +n: Nat, +o: Nat, +x: V.Vec(C, n), +B: mx.Mat(C, n, o)) -> {mx.vm(~C, ~r, n, o, x, B) == mx.mv(~C, ~r, o, n, mx.tr(~C, n, o, B), x) : V.Vec(C, o)}:
  match n:
    case 0n:
      Equal.sym(V.Vec(C, o), mx.mv(~C, ~r, o, 0n, mx.nils(~C, o), x), mx.zv(~C, ~r, o), mx.mv_nils(~C, ~r, o, x))
    case 1n+p:
      match x B:
        case V.VCon{+a, +xs} V.VCon{+b, +Bs}:
          +sab = V.v.scale(~C, ~r, a, o, b)
          +tBs = mx.tr(~C, p, o, Bs)
          Equal.trans(V.Vec(C, o), V.v.add(~C, ~r, o, sab, mx.vm(~C, ~r, p, o, xs, Bs)), V.v.add(~C, ~r, o, sab, mx.mv(~C, ~r, o, p, tBs, xs)), mx.mv(~C, ~r, o, 1n+p, mx.zcons(~C, o, p, b, tBs), V.VCon{a, xs}),
            Equal.cong(V.Vec(C, o), V.Vec(C, o), y => V.v.add(~C, ~r, o, sab, y), mx.vm(~C, ~r, p, o, xs, Bs), mx.mv(~C, ~r, o, p, tBs, xs), mx.vm_tr(~C, ~r, p, o, xs, Bs)),
            Equal.sym(V.Vec(C, o), mx.mv(~C, ~r, o, 1n+p, mx.zcons(~C, o, p, b, tBs), V.VCon{a, xs}), V.v.add(~C, ~r, o, sab, mx.mv(~C, ~r, o, p, tBs, xs)), mx.mv_zcons(~C, ~r, o, p, b, tBs, a, xs)))

# ᵀ-·ᴹ: (A B)ᵀ = Bᵀ Aᵀ
def mx.tr_mmul(~C: Data, ~r: R.CRing<C>, +m: Nat, +n: Nat, +o: Nat, +A: mx.Mat(C, m, n), +B: mx.Mat(C, n, o)) -> {mx.tr(~C, m, o, mx.mmul(~C, ~r, m, n, o, A, B)) == mx.mmul(~C, ~r, o, n, m, mx.tr(~C, n, o, B), mx.tr(~C, m, n, A)) : mx.Mat(C, o, m)}:
  match m:
    case 0n:
      Equal.sym(mx.Mat(C, o, 0n), mx.mmul(~C, ~r, o, n, 0n, mx.tr(~C, n, o, B), mx.nils(~C, n)), mx.nils(~C, o), mx.mmul_nils(~C, ~r, o, n, mx.tr(~C, n, o, B)))
    case 1n+p:
      match A:
        case V.VCon{+a, +As}:
          +tB = mx.tr(~C, n, o, B)
          +tAs = mx.tr(~C, p, n, As)
          Equal.trans(mx.Mat(C, o, 1n+p), mx.zcons(~C, o, p, mx.vm(~C, ~r, n, o, a, B), mx.tr(~C, p, o, mx.mmul(~C, ~r, p, n, o, As, B))), mx.zcons(~C, o, p, mx.mv(~C, ~r, o, n, tB, a), mx.mmul(~C, ~r, o, n, p, tB, tAs)), mx.mmul(~C, ~r, o, n, 1n+p, tB, mx.zcons(~C, n, p, a, tAs)),
            mx.zcons_cong(~C, o, p, mx.vm(~C, ~r, n, o, a, B), mx.mv(~C, ~r, o, n, tB, a), mx.tr(~C, p, o, mx.mmul(~C, ~r, p, n, o, As, B)), mx.mmul(~C, ~r, o, n, p, tB, tAs), mx.vm_tr(~C, ~r, n, o, a, B), mx.tr_mmul(~C, ~r, p, n, o, As, B)),
            Equal.sym(mx.Mat(C, o, 1n+p), mx.mmul(~C, ~r, o, n, 1n+p, tB, mx.zcons(~C, n, p, a, tAs)), mx.zcons(~C, o, p, mx.mv(~C, ~r, o, n, tB, a), mx.mmul(~C, ~r, o, n, p, tB, tAs)), mx.mmul_zcons(~C, ~r, o, n, p, tB, a, tAs)))

# adjoint: ⟨ A v , u ⟩ = ⟨ v , Aᵀ u ⟩
def mx.adjoint(~C: Data, ~r: R.CRing<C>, +m: Nat, +n: Nat, +A: mx.Mat(C, m, n), +x: V.Vec(C, n), +u: V.Vec(C, m)) -> {mx.dot(~C, ~r, m, mx.mv(~C, ~r, m, n, A, x), u) == mx.dot(~C, ~r, n, x, mx.mv(~C, ~r, n, m, mx.tr(~C, m, n, A), u)) : C}:
  +Ax = mx.mv(~C, ~r, m, n, A, x)
  +tAu = mx.mv(~C, ~r, n, m, mx.tr(~C, m, n, A), u)
  +uA = mx.vm(~C, ~r, m, n, u, A)
  Equal.trans(C, mx.dot(~C, ~r, m, Ax, u), mx.dot(~C, ~r, m, u, Ax), mx.dot(~C, ~r, n, x, tAu),
    mx.dot_comm(~C, ~r, m, Ax, u),
    Equal.trans(C, mx.dot(~C, ~r, m, u, Ax), mx.dot(~C, ~r, n, uA, x), mx.dot(~C, ~r, n, x, tAu),
      Equal.sym(C, mx.dot(~C, ~r, n, uA, x), mx.dot(~C, ~r, m, u, Ax), mx.dot_vm(~C, ~r, m, n, u, A, x)),
      Equal.trans(C, mx.dot(~C, ~r, n, uA, x), mx.dot(~C, ~r, n, tAu, x), mx.dot(~C, ~r, n, x, tAu),
        Equal.cong(V.Vec(C, n), C, y => mx.dot(~C, ~r, n, y, x), uA, tAu, mx.vm_tr(~C, ~r, m, n, u, A)),
        mx.dot_comm(~C, ~r, n, tAu, x))))

# The entries of I. Agda decides i ≟ j inside δ; here δ i j is read off I,
# and the same three facts hold: 1 on the diagonal, 0 off it, symmetric.

# row i of (pad M) is (0, row i of M)
def mx.at_pad(~C: Data, ~r: R.CRing<C>, +m: Nat, +n: Nat, +M: mx.Mat(C, m, n), +i: V.Fin(m)) -> {V.v.at(V.Vec(C, 1n+n), m, mx.pad(~C, ~r, m, n, M), i) == V.VCon{R.cr.zero(~C, ~r), V.v.at(V.Vec(C, n), m, M, i)} : V.Vec(C, 1n+n)}:
  match m:
    case 0n:
      match i:
    case 1n+p:
      match M i:
        case V.VCon{+a, +As} V.FZ{}:
          {==}
        case V.VCon{+a, +As} V.FS{+j}:
          mx.at_pad(~C, ~r, p, n, As, j)

def mx.delta_zs(~C: Data, ~r: R.CRing<C>, +p: Nat, +k: V.Fin(p)) -> {mx.delta(~C, ~r, 1n+p, V.FZ{}, V.FS{k}) == R.cr.zero(~C, ~r) : C}:
  V.v.at_rep(~C, p, R.cr.zero(~C, ~r), k)

def mx.delta_sz(~C: Data, ~r: R.CRing<C>, +p: Nat, +k: V.Fin(p)) -> {mx.delta(~C, ~r, 1n+p, V.FS{k}, V.FZ{}) == R.cr.zero(~C, ~r) : C}:
  Equal.cong(V.Vec(C, 1n+p), C, y => V.v.at(C, 1n+p, y, V.FZ{}), V.v.at(V.Vec(C, 1n+p), p, mx.pad(~C, ~r, p, p, mx.id(~C, ~r, p)), k), V.VCon{R.cr.zero(~C, ~r), V.v.at(V.Vec(C, p), p, mx.id(~C, ~r, p), k)}, mx.at_pad(~C, ~r, p, p, mx.id(~C, ~r, p), k))

def mx.delta_ss(~C: Data, ~r: R.CRing<C>, +p: Nat, +k: V.Fin(p), +l: V.Fin(p)) -> {mx.delta(~C, ~r, 1n+p, V.FS{k}, V.FS{l}) == mx.delta(~C, ~r, p, k, l) : C}:
  Equal.cong(V.Vec(C, 1n+p), C, y => V.v.at(C, 1n+p, y, V.FS{l}), V.v.at(V.Vec(C, 1n+p), p, mx.pad(~C, ~r, p, p, mx.id(~C, ~r, p)), k), V.VCon{R.cr.zero(~C, ~r), V.v.at(V.Vec(C, p), p, mx.id(~C, ~r, p), k)}, mx.at_pad(~C, ~r, p, p, mx.id(~C, ~r, p), k))

# δ-diag
def mx.delta_diag(~C: Data, ~r: R.CRing<C>, +n: Nat, +i: V.Fin(n)) -> {mx.delta(~C, ~r, n, i, i) == R.cr.one(~C, ~r) : C}:
  match n:
    case 0n:
      match i:
    case 1n+p:
      match i:
        case V.FZ{}:
          {==}
        case V.FS{+j}:
          Equal.trans(C, mx.delta(~C, ~r, 1n+p, V.FS{j}, V.FS{j}), mx.delta(~C, ~r, p, j, j), R.cr.one(~C, ~r), mx.delta_ss(~C, ~r, p, j, j), mx.delta_diag(~C, ~r, p, j))

# δ-≢
def mx.delta_ne(~C: Data, ~r: R.CRing<C>, +n: Nat, +i: V.Fin(n), +j: V.Fin(n), ne: {i != j : V.Fin(n)}) -> {mx.delta(~C, ~r, n, i, j) == R.cr.zero(~C, ~r) : C}:
  match n:
    case 0n:
      match i:
    case 1n+p:
      match i j:
        case V.FZ{} V.FZ{}:
          Empty.absurd({mx.delta(~C, ~r, 1n+p, V.FZ{}, V.FZ{}) == R.cr.zero(~C, ~r) : C}, ne({==}))
        case V.FZ{} V.FS{+l}:
          mx.delta_zs(~C, ~r, p, l)
        case V.FS{+k} V.FZ{}:
          mx.delta_sz(~C, ~r, p, k)
        case V.FS{+k} V.FS{+l}:
          Equal.trans(C, mx.delta(~C, ~r, 1n+p, V.FS{k}, V.FS{l}), mx.delta(~C, ~r, p, k, l), R.cr.zero(~C, ~r),
            mx.delta_ss(~C, ~r, p, k, l),
            mx.delta_ne(~C, ~r, p, k, l, e => ne(Equal.cong(V.Fin(p), V.Fin(1n+p), x => V.FS{x}, k, l, e))))

# δ-sym
def mx.delta_sym(~C: Data, ~r: R.CRing<C>, +n: Nat, +i: V.Fin(n), +j: V.Fin(n)) -> {mx.delta(~C, ~r, n, i, j) == mx.delta(~C, ~r, n, j, i) : C}:
  match n:
    case 0n:
      match i:
    case 1n+p:
      match i j:
        case V.FZ{} V.FZ{}:
          {==}
        case V.FZ{} V.FS{+l}:
          Equal.trans(C, mx.delta(~C, ~r, 1n+p, V.FZ{}, V.FS{l}), R.cr.zero(~C, ~r), mx.delta(~C, ~r, 1n+p, V.FS{l}, V.FZ{}),
            mx.delta_zs(~C, ~r, p, l), Equal.sym(C, mx.delta(~C, ~r, 1n+p, V.FS{l}, V.FZ{}), R.cr.zero(~C, ~r), mx.delta_sz(~C, ~r, p, l)))
        case V.FS{+k} V.FZ{}:
          Equal.trans(C, mx.delta(~C, ~r, 1n+p, V.FS{k}, V.FZ{}), R.cr.zero(~C, ~r), mx.delta(~C, ~r, 1n+p, V.FZ{}, V.FS{k}),
            mx.delta_sz(~C, ~r, p, k), Equal.sym(C, mx.delta(~C, ~r, 1n+p, V.FZ{}, V.FS{k}), R.cr.zero(~C, ~r), mx.delta_zs(~C, ~r, p, k)))
        case V.FS{+k} V.FS{+l}:
          Equal.trans(C, mx.delta(~C, ~r, 1n+p, V.FS{k}, V.FS{l}), mx.delta(~C, ~r, p, k, l), mx.delta(~C, ~r, 1n+p, V.FS{l}, V.FS{k}),
            mx.delta_ss(~C, ~r, p, k, l),
            Equal.trans(C, mx.delta(~C, ~r, p, k, l), mx.delta(~C, ~r, p, l, k), mx.delta(~C, ~r, 1n+p, V.FS{l}, V.FS{k}),
              mx.delta_sym(~C, ~r, p, k, l), Equal.sym(C, mx.delta(~C, ~r, 1n+p, V.FS{l}, V.FS{k}), mx.delta(~C, ~r, p, l, k), mx.delta_ss(~C, ~r, p, l, k))))

# entry i of M x is ⟨ row i of M , x ⟩
def mx.at_mv(~C: Data, ~r: R.CRing<C>, +m: Nat, +n: Nat, +M: mx.Mat(C, m, n), +x: V.Vec(C, n), +i: V.Fin(m)) -> {V.v.at(C, m, mx.mv(~C, ~r, m, n, M, x), i) == mx.dot(~C, ~r, n, V.v.at(V.Vec(C, n), m, M, i), x) : C}:
  match m:
    case 0n:
      match i:
    case 1n+p:
      match M i:
        case V.VCon{+a, +As} V.FZ{}:
          {==}
        case V.VCon{+a, +As} V.FS{+j}:
          mx.at_mv(~C, ~r, p, n, As, x, j)

# entry j of x B is ⟨ x , column j of B ⟩
def mx.at_vm(~C: Data, ~r: R.CRing<C>, +n: Nat, +o: Nat, +x: V.Vec(C, n), +B: mx.Mat(C, n, o), +j: V.Fin(o)) -> {V.v.at(C, o, mx.vm(~C, ~r, n, o, x, B), j) == mx.dot(~C, ~r, n, x, mx.col(~C, n, o, B, j)) : C}:
  match n:
    case 0n:
      V.v.at_rep(~C, o, R.cr.zero(~C, ~r), j)
    case 1n+p:
      match x B:
        case V.VCon{+c, +xs} V.VCon{+b, +Bs}:
          +sb = V.v.scale(~C, ~r, c, o, b)
          +vx = mx.vm(~C, ~r, p, o, xs, Bs)
          Equal.trans(C, V.v.at(C, o, V.v.add(~C, ~r, o, sb, vx), j), R.cr.add(~C, ~r, V.v.at(C, o, sb, j), V.v.at(C, o, vx, j)), mx.dot(~C, ~r, 1n+p, V.VCon{c, xs}, mx.col(~C, 1n+p, o, V.VCon{b, Bs}, j)),
            V.v.at_add(~C, ~r, o, sb, vx, j),
            R.cr.add_cong(~C, ~r, V.v.at(C, o, sb, j), R.cr.mul(~C, ~r, c, V.v.at(C, o, b, j)), V.v.at(C, o, vx, j), mx.dot(~C, ~r, p, xs, mx.col(~C, p, o, Bs, j)),
              V.v.at_scale(~C, ~r, c, o, b, j), mx.at_vm(~C, ~r, p, o, xs, Bs, j)))

# ∑-δˡ: sum (λ k → δ i k * a k) = a i
def mx.sum_delta_l(~C: Data, ~r: R.CRing<C>, +n: Nat, +i: V.Fin(n), +a: V.Vec(C, n)) -> {mx.dot(~C, ~r, n, V.v.at(V.Vec(C, n), n, mx.id(~C, ~r, n), i), a) == V.v.at(C, n, a, i) : C}:
  +I = mx.id(~C, ~r, n)
  Equal.trans(C, mx.dot(~C, ~r, n, V.v.at(V.Vec(C, n), n, I, i), a), V.v.at(C, n, mx.mv(~C, ~r, n, n, I, a), i), V.v.at(C, n, a, i),
    Equal.sym(C, V.v.at(C, n, mx.mv(~C, ~r, n, n, I, a), i), mx.dot(~C, ~r, n, V.v.at(V.Vec(C, n), n, I, i), a), mx.at_mv(~C, ~r, n, n, I, a, i)),
    Equal.cong(V.Vec(C, n), C, y => V.v.at(C, n, y, i), mx.mv(~C, ~r, n, n, I, a), a, mx.mv_id(~C, ~r, n, a)))

# ∑-δʳ: sum (λ k → a k * δ k j) = a j
def mx.sum_delta_r(~C: Data, ~r: R.CRing<C>, +n: Nat, +j: V.Fin(n), +a: V.Vec(C, n)) -> {mx.dot(~C, ~r, n, a, mx.col(~C, n, n, mx.id(~C, ~r, n), j)) == V.v.at(C, n, a, j) : C}:
  +I = mx.id(~C, ~r, n)
  Equal.trans(C, mx.dot(~C, ~r, n, a, mx.col(~C, n, n, I, j)), V.v.at(C, n, mx.vm(~C, ~r, n, n, a, I), j), V.v.at(C, n, a, j),
    Equal.sym(C, V.v.at(C, n, mx.vm(~C, ~r, n, n, a, I), j), mx.dot(~C, ~r, n, a, mx.col(~C, n, n, I, j)), mx.at_vm(~C, ~r, n, n, a, I, j)),
    Equal.cong(V.Vec(C, n), C, y => V.v.at(C, n, y, j), mx.vm(~C, ~r, n, n, a, I), a, mx.vm_id(~C, ~r, n, a)))

# Diagonal matrices: Agda's diag w i j = w i * δ i j, row i of I scaled by w i.

# row i of M scaled by w i
def mx.rscale(~C: Data, ~r: R.CRing<C>, n: Nat, +k: Nat, w: V.Vec(C, n), M: mx.Mat(C, n, k)) -> mx.Mat(C, n, k):
  match n:
    case 0n:
      V.VNil{}
    case 1n+p:
      match w M:
        case V.VCon{c, ws} V.VCon{row, Ms}:
          V.VCon{V.v.scale(~C, ~r, c, k, row), mx.rscale(~C, ~r, p, k, ws, Ms)}

# Agda's diag
def mx.diag(~C: Data, ~r: R.CRing<C>, +n: Nat, w: V.Vec(C, n)) -> mx.Mat(C, n, n):
  mx.rscale(~C, ~r, n, n, w, mx.id(~C, ~r, n))

def mx.rscale_pad(~C: Data, ~r: R.CRing<C>, +n: Nat, +k: Nat, +w: V.Vec(C, n), +M: mx.Mat(C, n, k)) -> {mx.rscale(~C, ~r, n, 1n+k, w, mx.pad(~C, ~r, n, k, M)) == mx.pad(~C, ~r, n, k, mx.rscale(~C, ~r, n, k, w, M)) : mx.Mat(C, n, 1n+k)}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match w M:
        case V.VCon{+c, +ws} V.VCon{+row, +Ms}:
          +z = R.cr.zero(~C, ~r)
          +sr = V.v.scale(~C, ~r, c, k, row)
          V.v.cons_eq(V.Vec(C, 1n+k), p, V.VCon{R.cr.mul(~C, ~r, c, z), sr}, V.VCon{z, sr},
            mx.rscale(~C, ~r, p, 1n+k, ws, mx.pad(~C, ~r, p, k, Ms)), mx.pad(~C, ~r, p, k, mx.rscale(~C, ~r, p, k, ws, Ms)),
            V.v.cons_eq(C, k, R.cr.mul(~C, ~r, c, z), z, sr, sr, R.cr.zero_r(~C, ~r, c), {==}),
            mx.rscale_pad(~C, ~r, p, k, ws, Ms))

# diag (c, ws) = ((c, 0, .., 0), a column of zeros in front of diag ws)
def mx.diag_nf(~C: Data, ~r: R.CRing<C>, +p: Nat, +c: C, +ws: V.Vec(C, p)) -> {mx.diag(~C, ~r, 1n+p, V.VCon{c, ws}) == V.VCon{V.VCon{c, mx.zv(~C, ~r, p)}, mx.pad(~C, ~r, p, p, mx.diag(~C, ~r, p, ws))} : mx.Mat(C, 1n+p, 1n+p)}:
  +zp = mx.zv(~C, ~r, p)
  +c1 = R.cr.mul(~C, ~r, c, R.cr.one(~C, ~r))
  V.v.cons_eq(V.Vec(C, 1n+p), p, V.VCon{c1, V.v.scale(~C, ~r, c, p, zp)}, V.VCon{c, zp},
    mx.rscale(~C, ~r, p, 1n+p, ws, mx.pad(~C, ~r, p, p, mx.id(~C, ~r, p))), mx.pad(~C, ~r, p, p, mx.diag(~C, ~r, p, ws)),
    V.v.cons_eq(C, p, c1, c, V.v.scale(~C, ~r, c, p, zp), zp, R.cr.mul_idr(~C, ~r, c), V.v.scale_zero_r(~C, ~r, c, p)),
    mx.rscale_pad(~C, ~r, p, p, ws, mx.id(~C, ~r, p)))

# (pad M)ᵀ = (0, Mᵀ)
def mx.tr_pad(~C: Data, ~r: R.CRing<C>, +m: Nat, +n: Nat, +M: mx.Mat(C, m, n)) -> {mx.tr(~C, m, 1n+n, mx.pad(~C, ~r, m, n, M)) == V.VCon{mx.zv(~C, ~r, m), mx.tr(~C, m, n, M)} : mx.Mat(C, 1n+n, m)}:
  match m:
    case 0n:
      {==}
    case 1n+q:
      match M:
        case V.VCon{+row, +Ms}:
          +zr = {V.VCon{R.cr.zero(~C, ~r), row} : V.Vec(C, 1n+n)}
          Equal.cong(mx.Mat(C, 1n+n, q), mx.Mat(C, 1n+n, 1n+q), y => mx.zcons(~C, 1n+n, q, zr, y), mx.tr(~C, q, 1n+n, mx.pad(~C, ~r, q, n, Ms)), V.VCon{mx.zv(~C, ~r, q), mx.tr(~C, q, n, Ms)}, mx.tr_pad(~C, ~r, q, n, Ms))

# a column of zeros in front is pad
def mx.zcons_zv(~C: Data, ~r: R.CRing<C>, +n: Nat, +k: Nat, +X: mx.Mat(C, n, k)) -> {mx.zcons(~C, n, k, mx.zv(~C, ~r, n), X) == mx.pad(~C, ~r, n, k, X) : mx.Mat(C, n, 1n+k)}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match X:
        case V.VCon{+row, +Xs}:
          +zr = {V.VCon{R.cr.zero(~C, ~r), row} : V.Vec(C, 1n+k)}
          V.v.cons_eq(V.Vec(C, 1n+k), p, zr, zr, mx.zcons(~C, p, k, mx.zv(~C, ~r, p), Xs), mx.pad(~C, ~r, p, k, Xs), {==}, mx.zcons_zv(~C, ~r, p, k, Xs))

# Iᵀ = I
def mx.tr_id(~C: Data, ~r: R.CRing<C>, +n: Nat) -> {mx.tr(~C, n, n, mx.id(~C, ~r, n)) == mx.id(~C, ~r, n) : mx.Mat(C, n, n)}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      +zp = mx.zv(~C, ~r, p)
      +Ip = mx.id(~C, ~r, p)
      +h = {V.VCon{R.cr.one(~C, ~r), zp} : V.Vec(C, 1n+p)}
      +tI = mx.tr(~C, p, p, Ip)
      Equal.trans(mx.Mat(C, 1n+p, 1n+p), mx.zcons(~C, 1n+p, p, h, mx.tr(~C, p, 1n+p, mx.pad(~C, ~r, p, p, Ip))), mx.zcons(~C, 1n+p, p, h, V.VCon{zp, tI}), mx.id(~C, ~r, 1n+p),
        Equal.cong(mx.Mat(C, 1n+p, p), mx.Mat(C, 1n+p, 1n+p), y => mx.zcons(~C, 1n+p, p, h, y), mx.tr(~C, p, 1n+p, mx.pad(~C, ~r, p, p, Ip)), V.VCon{zp, tI}, mx.tr_pad(~C, ~r, p, p, Ip)),
        V.v.cons_eq(V.Vec(C, 1n+p), p, h, h, mx.zcons(~C, p, p, zp, tI), mx.pad(~C, ~r, p, p, Ip), {==},
          Equal.trans(mx.Mat(C, p, 1n+p), mx.zcons(~C, p, p, zp, tI), mx.zcons(~C, p, p, zp, Ip), mx.pad(~C, ~r, p, p, Ip),
            mx.zcons_cong(~C, p, p, zp, zp, tI, Ip, {==}, mx.tr_id(~C, ~r, p)),
            mx.zcons_zv(~C, ~r, p, p, Ip))))

# diag-sym: (diag w)ᵀ = diag w
def mx.diag_sym(~C: Data, ~r: R.CRing<C>, +n: Nat, +w: V.Vec(C, n)) -> {mx.tr(~C, n, n, mx.diag(~C, ~r, n, w)) == mx.diag(~C, ~r, n, w) : mx.Mat(C, n, n)}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match w:
        case V.VCon{+c, +ws}:
          +D = mx.diag(~C, ~r, p, ws)
          +tD = mx.tr(~C, p, p, D)
          +zp = mx.zv(~C, ~r, p)
          +hd = {V.VCon{c, zp} : V.Vec(C, 1n+p)}
          +N = {V.VCon{hd, mx.pad(~C, ~r, p, p, D)} : mx.Mat(C, 1n+p, 1n+p)}
          +W = mx.diag(~C, ~r, 1n+p, V.VCon{c, ws})
          Equal.trans(mx.Mat(C, 1n+p, 1n+p), mx.tr(~C, 1n+p, 1n+p, W), mx.tr(~C, 1n+p, 1n+p, N), W,
            Equal.cong(mx.Mat(C, 1n+p, 1n+p), mx.Mat(C, 1n+p, 1n+p), y => mx.tr(~C, 1n+p, 1n+p, y), W, N, mx.diag_nf(~C, ~r, p, c, ws)),
            Equal.trans(mx.Mat(C, 1n+p, 1n+p), mx.tr(~C, 1n+p, 1n+p, N), N, W,
              Equal.trans(mx.Mat(C, 1n+p, 1n+p), mx.tr(~C, 1n+p, 1n+p, N), mx.zcons(~C, 1n+p, p, hd, V.VCon{zp, tD}), N,
                Equal.cong(mx.Mat(C, 1n+p, p), mx.Mat(C, 1n+p, 1n+p), y => mx.zcons(~C, 1n+p, p, hd, y), mx.tr(~C, p, 1n+p, mx.pad(~C, ~r, p, p, D)), V.VCon{zp, tD}, mx.tr_pad(~C, ~r, p, p, D)),
                V.v.cons_eq(V.Vec(C, 1n+p), p, hd, hd, mx.zcons(~C, p, p, zp, tD), mx.pad(~C, ~r, p, p, D), {==},
                  Equal.trans(mx.Mat(C, p, 1n+p), mx.zcons(~C, p, p, zp, tD), mx.pad(~C, ~r, p, p, tD), mx.pad(~C, ~r, p, p, D),
                    mx.zcons_zv(~C, ~r, p, p, tD),
                    Equal.cong(mx.Mat(C, p, p), mx.Mat(C, p, 1n+p), y => mx.pad(~C, ~r, p, p, y), tD, D, mx.diag_sym(~C, ~r, p, ws))))),
              Equal.sym(mx.Mat(C, 1n+p, 1n+p), W, N, mx.diag_nf(~C, ~r, p, c, ws))))

# (rows of M scaled by w) x = w * (M x)
def mx.mv_rscale(~C: Data, ~r: R.CRing<C>, +n: Nat, +k: Nat, +w: V.Vec(C, n), +M: mx.Mat(C, n, k), +x: V.Vec(C, k)) -> {mx.mv(~C, ~r, n, k, mx.rscale(~C, ~r, n, k, w, M), x) == V.v.mul(~C, ~r, n, w, mx.mv(~C, ~r, n, k, M, x)) : V.Vec(C, n)}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match w M:
        case V.VCon{+c, +ws} V.VCon{+row, +Ms}:
          V.v.cons_eq(C, p, mx.dot(~C, ~r, k, V.v.scale(~C, ~r, c, k, row), x), R.cr.mul(~C, ~r, c, mx.dot(~C, ~r, k, row, x)),
            mx.mv(~C, ~r, p, k, mx.rscale(~C, ~r, p, k, ws, Ms), x), V.v.mul(~C, ~r, p, ws, mx.mv(~C, ~r, p, k, Ms, x)),
            mx.dot_scalel(~C, ~r, c, k, row, x), mx.mv_rscale(~C, ~r, p, k, ws, Ms, x))

# diag-·ᵥ: diag w v = zipWith _*_ w v
def mx.diag_mv(~C: Data, ~r: R.CRing<C>, +n: Nat, +w: V.Vec(C, n), +x: V.Vec(C, n)) -> {mx.mv(~C, ~r, n, n, mx.diag(~C, ~r, n, w), x) == V.v.mul(~C, ~r, n, w, x) : V.Vec(C, n)}:
  +I = mx.id(~C, ~r, n)
  Equal.trans(V.Vec(C, n), mx.mv(~C, ~r, n, n, mx.diag(~C, ~r, n, w), x), V.v.mul(~C, ~r, n, w, mx.mv(~C, ~r, n, n, I, x)), V.v.mul(~C, ~r, n, w, x),
    mx.mv_rscale(~C, ~r, n, n, w, I, x),
    Equal.cong(V.Vec(C, n), V.Vec(C, n), y => V.v.mul(~C, ~r, n, w, y), mx.mv(~C, ~r, n, n, I, x), x, mx.mv_id(~C, ~r, n, x)))

# u * (w * z) = w * (u * z), entrywise
def mx.mul_swap(~C: Data, ~r: R.CRing<C>, +n: Nat, +u: V.Vec(C, n), +w: V.Vec(C, n), +z: V.Vec(C, n)) -> {V.v.mul(~C, ~r, n, u, V.v.mul(~C, ~r, n, w, z)) == V.v.mul(~C, ~r, n, w, V.v.mul(~C, ~r, n, u, z)) : V.Vec(C, n)}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match u w z:
        case V.VCon{+a, +t} V.VCon{+b, +s} V.VCon{+c, +q}:
          V.v.cons_eq(C, p, R.cr.mul(~C, ~r, a, R.cr.mul(~C, ~r, b, c)), R.cr.mul(~C, ~r, b, R.cr.mul(~C, ~r, a, c)),
            V.v.mul(~C, ~r, p, t, V.v.mul(~C, ~r, p, s, q)), V.v.mul(~C, ~r, p, s, V.v.mul(~C, ~r, p, t, q)),
            R.cr.mul_swap(~C, ~r, a, b, c), mx.mul_swap(~C, ~r, p, t, s, q))

# diag-⟨⟩: ⟨ u , diag w v ⟩ = ⟨ u , v ⟩[ w ]
def mx.diag_dot(~C: Data, ~r: R.CRing<C>, +n: Nat, +u: V.Vec(C, n), +x: V.Vec(C, n), +w: V.Vec(C, n)) -> {mx.dot(~C, ~r, n, u, mx.mv(~C, ~r, n, n, mx.diag(~C, ~r, n, w), x)) == mx.dotw(~C, ~r, n, u, x, w) : C}:
  +Dx = mx.mv(~C, ~r, n, n, mx.diag(~C, ~r, n, w), x)
  +wx = V.v.mul(~C, ~r, n, w, x)
  Equal.trans(C, mx.dot(~C, ~r, n, u, Dx), mx.dot(~C, ~r, n, u, wx), mx.dotw(~C, ~r, n, u, x, w),
    Equal.cong(V.Vec(C, n), C, y => mx.dot(~C, ~r, n, u, y), Dx, wx, mx.diag_mv(~C, ~r, n, w, x)),
    Equal.cong(V.Vec(C, n), C, y => V.v.sum(~C, ~r, n, y), V.v.mul(~C, ~r, n, u, wx), V.v.mul(~C, ~r, n, w, V.v.mul(~C, ~r, n, u, x)), mx.mul_swap(~C, ~r, n, u, w, x)))

# Inverses: Agda's Inverse A = Σ[ B ] (A ·ᴹ B ≈ᴹ I) × (B ·ᴹ A ≈ᴹ I)
def mx.Inverse(~C: Data, ~r: R.CRing<C>, +n: Nat, +A: mx.Mat(C, n, n)) -> Data:
  Sigma<&2, &2, mx.Mat(C, n, n), +B => Sigma<&2, &2, {mx.mmul(~C, ~r, n, n, n, A, B) == mx.id(~C, ~r, n) : mx.Mat(C, n, n)}, _ => {mx.mmul(~C, ~r, n, n, n, B, A) == mx.id(~C, ~r, n) : mx.Mat(C, n, n)}>>

# Agda's inv = proj₁
def mx.inv(~C: Data, ~r: R.CRing<C>, +n: Nat, -A: mx.Mat(C, n, n), b: mx.Inverse(~C, ~r, n, A)) -> mx.Mat(C, n, n):
  match b:
    case Tuple{B, _}:
      B

# left-right-unique: a left inverse and a right inverse are equal
def mx.left_right_unique(~C: Data, ~r: R.CRing<C>, +n: Nat, +A: mx.Mat(C, n, n), +B1: mx.Mat(C, n, n), +B2: mx.Mat(C, n, n), left: {mx.mmul(~C, ~r, n, n, n, B1, A) == mx.id(~C, ~r, n) : mx.Mat(C, n, n)}, right: {mx.mmul(~C, ~r, n, n, n, A, B2) == mx.id(~C, ~r, n) : mx.Mat(C, n, n)}) -> {B1 == B2 : mx.Mat(C, n, n)}:
  +I = mx.id(~C, ~r, n)
  +AB2 = mx.mmul(~C, ~r, n, n, n, A, B2)
  +B1A = mx.mmul(~C, ~r, n, n, n, B1, A)
  Equal.trans(mx.Mat(C, n, n), B1, mx.mmul(~C, ~r, n, n, n, B1, I), B2,
    Equal.sym(mx.Mat(C, n, n), mx.mmul(~C, ~r, n, n, n, B1, I), B1, mx.mmul_idr(~C, ~r, n, n, B1)),
    Equal.trans(mx.Mat(C, n, n), mx.mmul(~C, ~r, n, n, n, B1, I), mx.mmul(~C, ~r, n, n, n, B1, AB2), B2,
      Equal.cong(mx.Mat(C, n, n), mx.Mat(C, n, n), y => mx.mmul(~C, ~r, n, n, n, B1, y), I, AB2, Equal.sym(mx.Mat(C, n, n), AB2, I, right)),
      Equal.trans(mx.Mat(C, n, n), mx.mmul(~C, ~r, n, n, n, B1, AB2), mx.mmul(~C, ~r, n, n, n, B1A, B2), B2,
        Equal.sym(mx.Mat(C, n, n), mx.mmul(~C, ~r, n, n, n, B1A, B2), mx.mmul(~C, ~r, n, n, n, B1, AB2), mx.mmul_assoc(~C, ~r, n, n, n, n, B1, A, B2)),
        Equal.trans(mx.Mat(C, n, n), mx.mmul(~C, ~r, n, n, n, B1A, B2), mx.mmul(~C, ~r, n, n, n, I, B2), B2,
          Equal.cong(mx.Mat(C, n, n), mx.Mat(C, n, n), y => mx.mmul(~C, ~r, n, n, n, y, B2), B1A, I, left),
          mx.mmul_idl(~C, ~r, n, n, B2)))))

# inverse-unique
def mx.inverse_unique(~C: Data, ~r: R.CRing<C>, +n: Nat, +A: mx.Mat(C, n, n), +b1: mx.Inverse(~C, ~r, n, A), +b2: mx.Inverse(~C, ~r, n, A)) -> {mx.inv(~C, ~r, n, A, b1) == mx.inv(~C, ~r, n, A, b2) : mx.Mat(C, n, n)}:
  match b1 b2:
    case Tuple{+B1, Tuple{_, left1}} Tuple{+B2, Tuple{right2, _}}:
      mx.left_right_unique(~C, ~r, n, A, B1, B2, left1, right2)

# the two halves of an Inverse, as lemmas about inv: A (inv b) = I
def mx.inv_r(~C: Data, ~r: R.CRing<C>, +n: Nat, +A: mx.Mat(C, n, n), +b: mx.Inverse(~C, ~r, n, A)) -> {mx.mmul(~C, ~r, n, n, n, A, mx.inv(~C, ~r, n, A, b)) == mx.id(~C, ~r, n) : mx.Mat(C, n, n)}:
  match b:
    case Tuple{+B, Tuple{right, _}}:
      right

# (inv b) A = I
def mx.inv_l(~C: Data, ~r: R.CRing<C>, +n: Nat, +A: mx.Mat(C, n, n), +b: mx.Inverse(~C, ~r, n, A)) -> {mx.mmul(~C, ~r, n, n, n, mx.inv(~C, ~r, n, A, b), A) == mx.id(~C, ~r, n) : mx.Mat(C, n, n)}:
  match b:
    case Tuple{+B, Tuple{_, left}}:
      left

# the inverse of a symmetric matrix is symmetric: (inv b)ᵀ is a left
# inverse, since (inv b)ᵀ A = (inv b)ᵀ Aᵀ = (A (inv b))ᵀ = Iᵀ = I
def mx.inv_sym(~C: Data, ~r: R.CRing<C>, +n: Nat, +A: mx.Mat(C, n, n), +b: mx.Inverse(~C, ~r, n, A), sym: {mx.tr(~C, n, n, A) == A : mx.Mat(C, n, n)}) -> {mx.tr(~C, n, n, mx.inv(~C, ~r, n, A, b)) == mx.inv(~C, ~r, n, A, b) : mx.Mat(C, n, n)}:
  +B = mx.inv(~C, ~r, n, A, b)
  +tB = mx.tr(~C, n, n, B)
  +I = mx.id(~C, ~r, n)
  mx.left_right_unique(~C, ~r, n, A, tB, B,
    Equal.trans(mx.Mat(C, n, n), mx.mmul(~C, ~r, n, n, n, tB, A), mx.mmul(~C, ~r, n, n, n, tB, mx.tr(~C, n, n, A)), I,
      Equal.cong(mx.Mat(C, n, n), mx.Mat(C, n, n), y => mx.mmul(~C, ~r, n, n, n, tB, y), A, mx.tr(~C, n, n, A), Equal.sym(mx.Mat(C, n, n), mx.tr(~C, n, n, A), A, sym)),
      Equal.trans(mx.Mat(C, n, n), mx.mmul(~C, ~r, n, n, n, tB, mx.tr(~C, n, n, A)), mx.tr(~C, n, n, mx.mmul(~C, ~r, n, n, n, A, B)), I,
        Equal.sym(mx.Mat(C, n, n), mx.tr(~C, n, n, mx.mmul(~C, ~r, n, n, n, A, B)), mx.mmul(~C, ~r, n, n, n, tB, mx.tr(~C, n, n, A)), mx.tr_mmul(~C, ~r, n, n, n, A, B)),
        Equal.trans(mx.Mat(C, n, n), mx.tr(~C, n, n, mx.mmul(~C, ~r, n, n, n, A, B)), mx.tr(~C, n, n, I), I,
          Equal.cong(mx.Mat(C, n, n), mx.Mat(C, n, n), y => mx.tr(~C, n, n, y), mx.mmul(~C, ~r, n, n, n, A, B), I, mx.inv_r(~C, ~r, n, A, b)),
          mx.tr_id(~C, ~r, n)))),
    mx.inv_r(~C, ~r, n, A, b))

# every template above, at the one-element ring
def model.v2() -> V.Vec(Unit, 2n):
  V.VCon{Unit{}, V.VCon{Unit{}, V.VNil{}}}

def model.ops() -> List<Unit>:
  [mx.dot(~Unit, ~R.model.ring(), 2n, model.v2(), mx.zv(~Unit, ~R.model.ring(), 2n)),
   mx.dotw(~Unit, ~R.model.ring(), 2n, model.v2(), model.v2(), mx.sub(~Unit, ~R.model.ring(), 2n, model.v2(), model.v2()))]

def model.m2() -> mx.Mat(Unit, 2n, 2n):
  V.VCon{model.v2(), V.VCon{model.v2(), V.VNil{}}}

# FZ and FS are distinct: rewrite through a motive that is Unit at FZ only
def model.disc(i: V.Fin(2n)) -> Data:
  match i:
    case V.FZ{}:
      Unit
    case V.FS{_}:
      Empty

def model.ne(q: {V.FZ{} == V.FS{V.FZ{}} : V.Fin(2n)}) -> Empty:
  %q : model.disc(_)
  Unit{}

def model.inv0() -> mx.Inverse(~Unit, ~R.model.ring(), 0n, V.VNil{}):
  (V.VNil{}, ({==}, {==}))

def model.laws() -> Unit:
  +u = model.v2()
  +M = model.m2()
  +e = {Unit{} : Unit}
  +i = {V.FS{V.FZ{}} : V.Fin(2n)}
  +inv0 = model.inv0()
  o11 = mx.nils(~Unit, 2n)
  o12 = mx.zcons(~Unit, 2n, 2n, u, M)
  o13 = mx.tr(~Unit, 2n, 2n, M)
  o14 = mx.col(~Unit, 2n, 2n, M, i)
  o15 = mx.rscale(~Unit, ~R.model.ring(), 2n, 2n, u, M)
  o16 = mx.diag(~Unit, ~R.model.ring(), 2n, u)
  o17 = mx.inv(~Unit, ~R.model.ring(), 0n, V.VNil{}, inv0)
  o18 = mx.Inverse(~Unit, ~R.model.ring(), 2n, M)
  o19 = mx.sub_app(~Unit, ~R.model.ring(), 2n, 2n, u, u, u, u)
  o20 = mx.dotw_app(~Unit, ~R.model.ring(), 2n, 2n, u, u, u, u, u, u)
  o21 = mx.dot_app(~Unit, ~R.model.ring(), 2n, 2n, u, u, u, u)
  o22 = mx.dot_perm(~Unit, ~R.model.ring(), 2n, {V.PCon{V.FS{V.FZ{}}, V.PCon{V.FZ{}, V.PNil{}}} : V.Perm(2n)}, u, u)
  m1 = mx.zcons_cong(~Unit, 2n, 2n, u, u, M, M, {==}, {==})
  m2 = mx.madd_nils(~Unit, ~R.model.ring(), 2n)
  m3 = mx.madd_zcons(~Unit, ~R.model.ring(), 2n, 2n, u, u, M, M)
  m4 = mx.tr_madd(~Unit, ~R.model.ring(), 2n, 2n, M, M)
  m5 = mx.vm_nils(~Unit, ~R.model.ring(), 2n, u)
  m6 = mx.mmul_nils(~Unit, ~R.model.ring(), 2n, 2n, M)
  m7 = mx.vm_zcons(~Unit, ~R.model.ring(), 2n, 2n, u, u, M)
  m8 = mx.mmul_zcons(~Unit, ~R.model.ring(), 2n, 2n, 2n, M, u, M)
  m9 = mx.mv_nils(~Unit, ~R.model.ring(), 2n, V.VNil{})
  n1 = mx.mv_zcons(~Unit, ~R.model.ring(), 2n, 2n, u, M, e, u)
  n2 = mx.vm_tr(~Unit, ~R.model.ring(), 2n, 2n, u, M)
  n3 = mx.tr_mmul(~Unit, ~R.model.ring(), 2n, 2n, 2n, M, M)
  n4 = mx.adjoint(~Unit, ~R.model.ring(), 2n, 2n, M, u, u)
  p1 = mx.at_pad(~Unit, ~R.model.ring(), 2n, 2n, M, i)
  p2 = mx.delta_zs(~Unit, ~R.model.ring(), 1n, V.FZ{})
  p3 = mx.delta_sz(~Unit, ~R.model.ring(), 1n, V.FZ{})
  p4 = mx.delta_ss(~Unit, ~R.model.ring(), 1n, V.FZ{}, V.FZ{})
  p5 = mx.delta_diag(~Unit, ~R.model.ring(), 2n, i)
  p6 = mx.delta_ne(~Unit, ~R.model.ring(), 2n, V.FZ{}, V.FS{V.FZ{}}, q => model.ne(q))
  p7 = mx.delta_sym(~Unit, ~R.model.ring(), 2n, i, i)
  p8 = mx.at_mv(~Unit, ~R.model.ring(), 2n, 2n, M, u, i)
  p9 = mx.at_vm(~Unit, ~R.model.ring(), 2n, 2n, u, M, i)
  s1 = mx.sum_delta_l(~Unit, ~R.model.ring(), 2n, i, u)
  s2 = mx.sum_delta_r(~Unit, ~R.model.ring(), 2n, i, u)
  s3 = mx.rscale_pad(~Unit, ~R.model.ring(), 2n, 2n, u, M)
  s4 = mx.diag_nf(~Unit, ~R.model.ring(), 1n, e, V.VCon{e, V.VNil{}})
  s5 = mx.tr_pad(~Unit, ~R.model.ring(), 2n, 2n, M)
  s6 = mx.zcons_zv(~Unit, ~R.model.ring(), 2n, 2n, M)
  s7 = mx.diag_sym(~Unit, ~R.model.ring(), 2n, u)
  s8 = mx.mv_rscale(~Unit, ~R.model.ring(), 2n, 2n, u, M, u)
  s9 = mx.diag_mv(~Unit, ~R.model.ring(), 2n, u, u)
  t1 = mx.mul_swap(~Unit, ~R.model.ring(), 2n, u, u, u)
  t2 = mx.diag_dot(~Unit, ~R.model.ring(), 2n, u, u, u)
  t3 = mx.left_right_unique(~Unit, ~R.model.ring(), 0n, V.VNil{}, V.VNil{}, V.VNil{}, {==}, {==})
  t4 = mx.inverse_unique(~Unit, ~R.model.ring(), 0n, V.VNil{}, inv0, inv0)
  t5 = mx.sub_def(~Unit, ~R.model.ring(), 2n, u, u)
  o1 = mx.mz(~Unit, ~R.model.ring(), 2n, 2n)
  o2 = mx.madd(~Unit, ~R.model.ring(), 2n, 2n, M, M)
  o3 = mx.mneg(~Unit, ~R.model.ring(), 2n, 2n, M)
  o4 = mx.msub(~Unit, ~R.model.ring(), 2n, 2n, M, M)
  o5 = mx.vm(~Unit, ~R.model.ring(), 2n, 2n, u, M)
  o6 = mx.mmul(~Unit, ~R.model.ring(), 2n, 2n, 2n, M, M)
  o7 = mx.mv(~Unit, ~R.model.ring(), 2n, 2n, M, u)
  o8 = mx.pad(~Unit, ~R.model.ring(), 2n, 2n, M)
  o9 = mx.id(~Unit, ~R.model.ring(), 2n)
  o10 = mx.delta(~Unit, ~R.model.ring(), 2n, V.FZ{}, V.FS{V.FZ{}})
  a1 = mx.mul_comm(~Unit, ~R.model.ring(), 2n, u, u)
  a2 = mx.mul_zero(~Unit, ~R.model.ring(), 2n, u)
  a3 = mx.mul_addl(~Unit, ~R.model.ring(), 2n, u, u, u, u)
  a4 = mx.mul_scalel(~Unit, ~R.model.ring(), e, 2n, u, u, u)
  a5 = mx.mul_negl(~Unit, ~R.model.ring(), 2n, u, u, u)
  a6 = mx.mul_onel(~Unit, ~R.model.ring(), 2n, u)
  b1 = mx.dotw_comm(~Unit, ~R.model.ring(), 2n, u, u, u)
  b2 = mx.dotw_cong(~Unit, ~R.model.ring(), 2n, u, u, u, u, u, {==}, {==})
  b3 = mx.dot_zero(~Unit, ~R.model.ring(), 2n, u)
  b4 = mx.dotw_addl(~Unit, ~R.model.ring(), 2n, u, u, u, u)
  b5 = mx.dotw_addr(~Unit, ~R.model.ring(), 2n, u, u, u, u)
  b6 = mx.dotw_scalel(~Unit, ~R.model.ring(), e, 2n, u, u, u)
  b7 = mx.dotw_negl(~Unit, ~R.model.ring(), 2n, u, u, u)
  b8 = mx.dotw_unweighted(~Unit, ~R.model.ring(), 2n, u, u)
  c1 = mx.vadd_cong(~Unit, ~R.model.ring(), 2n, u, u, u, u, {==}, {==})
  c2 = mx.neg_zv(~Unit, ~R.model.ring(), 2n)
  c3 = mx.madd_assoc(~Unit, ~R.model.ring(), 2n, 2n, M, M, M)
  c4 = mx.madd_comm(~Unit, ~R.model.ring(), 2n, 2n, M, M)
  c5 = mx.madd_idl(~Unit, ~R.model.ring(), 2n, 2n, M)
  c6 = mx.madd_idr(~Unit, ~R.model.ring(), 2n, 2n, M)
  c7 = mx.mneg_invl(~Unit, ~R.model.ring(), 2n, 2n, M)
  c8 = mx.mneg_invr(~Unit, ~R.model.ring(), 2n, 2n, M)
  d1 = mx.vm_zero_x(~Unit, ~R.model.ring(), 2n, 2n, M)
  d2 = mx.vm_add_x(~Unit, ~R.model.ring(), 2n, 2n, u, u, M)
  d3 = mx.vm_scale_x(~Unit, ~R.model.ring(), e, 2n, 2n, u, M)
  d4 = mx.vm_neg_x(~Unit, ~R.model.ring(), 2n, 2n, u, M)
  d5 = mx.vm_x_add(~Unit, ~R.model.ring(), 2n, 2n, u, M, M)
  d6 = mx.vm_x_neg(~Unit, ~R.model.ring(), 2n, 2n, u, M)
  d7 = mx.vm_x_zero(~Unit, ~R.model.ring(), 2n, 2n, u)
  d8 = mx.vm_vm(~Unit, ~R.model.ring(), 2n, 2n, 2n, u, M, M)
  f1 = mx.mmul_assoc(~Unit, ~R.model.ring(), 2n, 2n, 2n, 2n, M, M, M)
  f2 = mx.mmul_distl(~Unit, ~R.model.ring(), 2n, 2n, 2n, M, M, M)
  f3 = mx.mmul_distr(~Unit, ~R.model.ring(), 2n, 2n, 2n, M, M, M)
  f4 = mx.mmul_negl(~Unit, ~R.model.ring(), 2n, 2n, 2n, M, M)
  f5 = mx.mmul_negr(~Unit, ~R.model.ring(), 2n, 2n, 2n, M, M)
  f6 = mx.mmul_zerol(~Unit, ~R.model.ring(), 2n, 2n, 2n, M)
  f7 = mx.mmul_zeror(~Unit, ~R.model.ring(), 2n, 2n, 2n, M)
  g1 = mx.vm_pad(~Unit, ~R.model.ring(), 2n, 2n, u, M)
  g2 = mx.vm_id(~Unit, ~R.model.ring(), 2n, u)
  g3 = mx.mmul_idr(~Unit, ~R.model.ring(), 2n, 2n, M)
  g4 = mx.mmul_pad(~Unit, ~R.model.ring(), 2n, 2n, 2n, M, u, M)
  g5 = mx.mmul_idl(~Unit, ~R.model.ring(), 2n, 2n, M)
  h1 = mx.dot_comm(~Unit, ~R.model.ring(), 2n, u, u)
  h2 = mx.dot_zero_l(~Unit, ~R.model.ring(), 2n, u)
  h3 = mx.dot_addl(~Unit, ~R.model.ring(), 2n, u, u, u)
  h4 = mx.dot_addr(~Unit, ~R.model.ring(), 2n, u, u, u)
  h5 = mx.dot_scalel(~Unit, ~R.model.ring(), e, 2n, u, u)
  h6 = mx.dot_scaler(~Unit, ~R.model.ring(), e, 2n, u, u)
  h7 = mx.dot_negr(~Unit, ~R.model.ring(), 2n, u, u)
  k1 = mx.mv_pad(~Unit, ~R.model.ring(), 2n, 2n, M, e, u)
  k2 = mx.mv_id(~Unit, ~R.model.ring(), 2n, u)
  k3 = mx.mv_add(~Unit, ~R.model.ring(), 2n, 2n, M, u, u)
  k4 = mx.madd_mv(~Unit, ~R.model.ring(), 2n, 2n, M, M, u)
  k5 = mx.mv_neg(~Unit, ~R.model.ring(), 2n, 2n, M, u)
  k6 = mx.mv_scale(~Unit, ~R.model.ring(), e, 2n, 2n, M, u)
  k7 = mx.dot_vm(~Unit, ~R.model.ring(), 2n, 2n, u, M, u)
  k8 = mx.mv_mmul(~Unit, ~R.model.ring(), 2n, 2n, 2n, M, M, u)
  k9 = mx.msub_def(~Unit, ~R.model.ring(), 2n, 2n, M, M)
  l1 = mx.tr_nils(~Unit, 2n)
  l2 = mx.tr_zcons(~Unit, 2n, 2n, u, M)
  l3 = mx.tr_tr(~Unit, 2n, 2n, M)
  l4 = mx.mneg_nils(~Unit, ~R.model.ring(), 2n)
  l5 = mx.mneg_zcons(~Unit, ~R.model.ring(), 2n, 2n, u, M)
  l6 = mx.tr_mneg(~Unit, ~R.model.ring(), 2n, 2n, M)
  l7 = mx.tr_id(~Unit, ~R.model.ring(), 2n)
  l8 = mx.inv_r(~Unit, ~R.model.ring(), 0n, V.VNil{}, inv0)
  l9 = mx.inv_l(~Unit, ~R.model.ring(), 0n, V.VNil{}, inv0)
  q1 = mx.inv_sym(~Unit, ~R.model.ring(), 0n, V.VNil{}, inv0, {==})
  q2 = mx.mneg_mz(~Unit, ~R.model.ring(), 2n, 2n)
  Unit{}

def main() -> List<Unit>:
  model.laws() <> model.ops()
