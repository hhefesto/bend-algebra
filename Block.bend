import Base
import ./Ring.bend as R
import ./Vec.bend as V
import ./Matrix.bend as X

# Block matrices and the Schur complement: Spectra2's Block module. Agda
# reads a matrix over Fin (a + b) through four projections and builds one
# from four blocks. Here a matrix is its rows, so a matrix of a + b rows is
# its first a rows on top of its last b (bk.vcat: Agda's _++_ on the rows),
# and a row of a + b entries is its first a entries then its last b
# (bk.hcat). The projections pp pq qp qq cut those apart again, and the
# proofs go by those cuts where Agda goes by splitAt cases.

# ---- stacking rows

# T on top of U
def bk.vcat(~C: Data, m: Nat, +n: Nat, +k: Nat, T: X.mx.Mat(C, m, k), U: X.mx.Mat(C, n, k)) -> X.mx.Mat(C, Nat.add(m, n), k):
  match m:
    case 0n:
      match T:
        case V.VNil{}:
          U
    case 1n+p:
      match T:
        case V.VCon{t, Ts}:
          V.VCon{t, bk.vcat(~C, p, n, k, Ts, U)}

# the first m rows
def bk.vtake(~C: Data, m: Nat, +n: Nat, +k: Nat, M: X.mx.Mat(C, Nat.add(m, n), k)) -> X.mx.Mat(C, m, k):
  match m:
    case 0n:
      V.VNil{}
    case 1n+p:
      match M:
        case V.VCon{t, Ts}:
          V.VCon{t, bk.vtake(~C, p, n, k, Ts)}

# the last n rows
def bk.vdrop(~C: Data, m: Nat, +n: Nat, +k: Nat, M: X.mx.Mat(C, Nat.add(m, n), k)) -> X.mx.Mat(C, n, k):
  match m:
    case 0n:
      M
    case 1n+p:
      match M:
        case V.VCon{_, Ts}:
          bk.vdrop(~C, p, n, k, Ts)

# ---- side by side

# Agda's hcat: L's columns, then Q's
def bk.hcat(~C: Data, m: Nat, +a: Nat, +b: Nat, L: X.mx.Mat(C, m, a), Q: X.mx.Mat(C, m, b)) -> X.mx.Mat(C, m, Nat.add(a, b)):
  match m:
    case 0n:
      V.VNil{}
    case 1n+p:
      match L Q:
        case V.VCon{l, Ls} V.VCon{q, Qs}:
          V.VCon{V.v.app(~C, a, b, l, q), bk.hcat(~C, p, a, b, Ls, Qs)}

# the first a columns
def bk.ltake(~C: Data, m: Nat, +a: Nat, +b: Nat, M: X.mx.Mat(C, m, Nat.add(a, b))) -> X.mx.Mat(C, m, a):
  match m:
    case 0n:
      V.VNil{}
    case 1n+p:
      match M:
        case V.VCon{t, Ts}:
          V.VCon{V.v.take(~C, a, b, t), bk.ltake(~C, p, a, b, Ts)}

# the last b columns
def bk.ldrop(~C: Data, m: Nat, +a: Nat, +b: Nat, M: X.mx.Mat(C, m, Nat.add(a, b))) -> X.mx.Mat(C, m, b):
  match m:
    case 0n:
      V.VNil{}
    case 1n+p:
      match M:
        case V.VCon{t, Ts}:
          V.VCon{V.v.drop(~C, a, b, t), bk.ldrop(~C, p, a, b, Ts)}

# ---- Agda's projections and block

def bk.pp(~C: Data, +a: Nat, +b: Nat, M: X.mx.Mat(C, Nat.add(a, b), Nat.add(a, b))) -> X.mx.Mat(C, a, a):
  bk.ltake(~C, a, a, b, bk.vtake(~C, a, b, Nat.add(a, b), M))

def bk.pq(~C: Data, +a: Nat, +b: Nat, M: X.mx.Mat(C, Nat.add(a, b), Nat.add(a, b))) -> X.mx.Mat(C, a, b):
  bk.ldrop(~C, a, a, b, bk.vtake(~C, a, b, Nat.add(a, b), M))

def bk.qp(~C: Data, +a: Nat, +b: Nat, M: X.mx.Mat(C, Nat.add(a, b), Nat.add(a, b))) -> X.mx.Mat(C, b, a):
  bk.ltake(~C, b, a, b, bk.vdrop(~C, a, b, Nat.add(a, b), M))

def bk.qq(~C: Data, +a: Nat, +b: Nat, M: X.mx.Mat(C, Nat.add(a, b), Nat.add(a, b))) -> X.mx.Mat(C, b, b):
  bk.ldrop(~C, b, a, b, bk.vdrop(~C, a, b, Nat.add(a, b), M))

# [[A, B], [Cm, D]]
def bk.block(~C: Data, +a: Nat, +b: Nat, A: X.mx.Mat(C, a, a), B: X.mx.Mat(C, a, b), Cm: X.mx.Mat(C, b, a), D: X.mx.Mat(C, b, b)) -> X.mx.Mat(C, Nat.add(a, b), Nat.add(a, b)):
  bk.vcat(~C, a, b, Nat.add(a, b), bk.hcat(~C, a, a, b, A, B), bk.hcat(~C, b, a, b, Cm, D))

# ---- cutting undoes stacking, and back

# the top of a stack is what was put on top ...
def bk.vtake_vcat(~C: Data, +m: Nat, +n: Nat, +k: Nat, T: X.mx.Mat(C, m, k), +U: X.mx.Mat(C, n, k)) -> {bk.vtake(~C, m, n, k, bk.vcat(~C, m, n, k, T, U)) == T : X.mx.Mat(C, m, k)}:
  match m:
    case 0n:
      match T:
        case V.VNil{}:
          {==}
    case 1n+p:
      match T:
        case V.VCon{+t, +Ts}:
          V.v.cons_eq(V.Vec(C, k), p, t, t, bk.vtake(~C, p, n, k, bk.vcat(~C, p, n, k, Ts, U)), Ts, {==}, bk.vtake_vcat(~C, p, n, k, Ts, U))

# ... and the rest is the bottom
def bk.vdrop_vcat(~C: Data, +m: Nat, +n: Nat, +k: Nat, T: X.mx.Mat(C, m, k), +U: X.mx.Mat(C, n, k)) -> {bk.vdrop(~C, m, n, k, bk.vcat(~C, m, n, k, T, U)) == U : X.mx.Mat(C, n, k)}:
  match m:
    case 0n:
      match T:
        case V.VNil{}:
          {==}
    case 1n+p:
      match T:
        case V.VCon{_, +Ts}:
          bk.vdrop_vcat(~C, p, n, k, Ts, U)

# Agda's join-splitAt for rows: the top and the rest make the whole
def bk.vcat_eta(~C: Data, +m: Nat, +n: Nat, +k: Nat, +M: X.mx.Mat(C, Nat.add(m, n), k)) -> {bk.vcat(~C, m, n, k, bk.vtake(~C, m, n, k, M), bk.vdrop(~C, m, n, k, M)) == M : X.mx.Mat(C, Nat.add(m, n), k)}:
  match m:
    case 0n:
      {==}
    case 1n+p:
      match M:
        case V.VCon{+t, +Ts}:
          V.v.cons_eq(V.Vec(C, k), Nat.add(p, n), t, t, bk.vcat(~C, p, n, k, bk.vtake(~C, p, n, k, Ts), bk.vdrop(~C, p, n, k, Ts)), Ts, {==}, bk.vcat_eta(~C, p, n, k, Ts))

# the left columns of L beside Q are L ...
def bk.ltake_hcat(~C: Data, +m: Nat, +a: Nat, +b: Nat, L: X.mx.Mat(C, m, a), Q: X.mx.Mat(C, m, b)) -> {bk.ltake(~C, m, a, b, bk.hcat(~C, m, a, b, L, Q)) == L : X.mx.Mat(C, m, a)}:
  match m:
    case 0n:
      match L:
        case V.VNil{}:
          {==}
    case 1n+p:
      match L Q:
        case V.VCon{+l, +Ls} V.VCon{+q, +Qs}:
          V.v.cons_eq(V.Vec(C, a), p, V.v.take(~C, a, b, V.v.app(~C, a, b, l, q)), l, bk.ltake(~C, p, a, b, bk.hcat(~C, p, a, b, Ls, Qs)), Ls,
            V.v.take_app(~C, a, b, l, q), bk.ltake_hcat(~C, p, a, b, Ls, Qs))

# ... and the right ones are Q
def bk.ldrop_hcat(~C: Data, +m: Nat, +a: Nat, +b: Nat, L: X.mx.Mat(C, m, a), Q: X.mx.Mat(C, m, b)) -> {bk.ldrop(~C, m, a, b, bk.hcat(~C, m, a, b, L, Q)) == Q : X.mx.Mat(C, m, b)}:
  match m:
    case 0n:
      match Q:
        case V.VNil{}:
          {==}
    case 1n+p:
      match L Q:
        case V.VCon{+l, +Ls} V.VCon{+q, +Qs}:
          V.v.cons_eq(V.Vec(C, b), p, V.v.drop(~C, a, b, V.v.app(~C, a, b, l, q)), q, bk.ldrop(~C, p, a, b, bk.hcat(~C, p, a, b, Ls, Qs)), Qs,
            V.v.drop_app(~C, a, b, l, q), bk.ldrop_hcat(~C, p, a, b, Ls, Qs))

# the left and right columns make the whole
def bk.hcat_eta(~C: Data, +m: Nat, +a: Nat, +b: Nat, +M: X.mx.Mat(C, m, Nat.add(a, b))) -> {bk.hcat(~C, m, a, b, bk.ltake(~C, m, a, b, M), bk.ldrop(~C, m, a, b, M)) == M : X.mx.Mat(C, m, Nat.add(a, b))}:
  match m:
    case 0n:
      match M:
        case V.VNil{}:
          {==}
    case 1n+p:
      match M:
        case V.VCon{+t, +Ts}:
          V.v.cons_eq(V.Vec(C, Nat.add(a, b)), p, V.v.app(~C, a, b, V.v.take(~C, a, b, t), V.v.drop(~C, a, b, t)), t, bk.hcat(~C, p, a, b, bk.ltake(~C, p, a, b, Ts), bk.ldrop(~C, p, a, b, Ts)), Ts,
            V.v.take_drop(~C, a, b, t), bk.hcat_eta(~C, p, a, b, Ts))

# congruences
def bk.vcat_cong(~C: Data, +m: Nat, +n: Nat, +k: Nat, -T: X.mx.Mat(C, m, k), -T2: X.mx.Mat(C, m, k), -U: X.mx.Mat(C, n, k), -U2: X.mx.Mat(C, n, k), e: {T == T2 : X.mx.Mat(C, m, k)}, q: {U == U2 : X.mx.Mat(C, n, k)}) -> {bk.vcat(~C, m, n, k, T, U) == bk.vcat(~C, m, n, k, T2, U2) : X.mx.Mat(C, Nat.add(m, n), k)}:
  %e : {bk.vcat(~C, m, n, k, T, U) == bk.vcat(~C, m, n, k, _, U2) : X.mx.Mat(C, Nat.add(m, n), k)}
  %q : {bk.vcat(~C, m, n, k, T, U) == bk.vcat(~C, m, n, k, T, _) : X.mx.Mat(C, Nat.add(m, n), k)}
  {==}

def bk.madd_cong(~C: Data, ~r: R.CRing<C>, +m: Nat, +n: Nat, -P: X.mx.Mat(C, m, n), -P2: X.mx.Mat(C, m, n), -Q: X.mx.Mat(C, m, n), -Q2: X.mx.Mat(C, m, n), e: {P == P2 : X.mx.Mat(C, m, n)}, q: {Q == Q2 : X.mx.Mat(C, m, n)}) -> {X.mx.madd(~C, ~r, m, n, P, Q) == X.mx.madd(~C, ~r, m, n, P2, Q2) : X.mx.Mat(C, m, n)}:
  %e : {X.mx.madd(~C, ~r, m, n, P, Q) == X.mx.madd(~C, ~r, m, n, _, Q2) : X.mx.Mat(C, m, n)}
  %q : {X.mx.madd(~C, ~r, m, n, P, Q) == X.mx.madd(~C, ~r, m, n, P, _) : X.mx.Mat(C, m, n)}
  {==}

def bk.mneg_cong(~C: Data, ~r: R.CRing<C>, +m: Nat, +n: Nat, -P: X.mx.Mat(C, m, n), -P2: X.mx.Mat(C, m, n), e: {P == P2 : X.mx.Mat(C, m, n)}) -> {X.mx.mneg(~C, ~r, m, n, P) == X.mx.mneg(~C, ~r, m, n, P2) : X.mx.Mat(C, m, n)}:
  %e : {X.mx.mneg(~C, ~r, m, n, P) == X.mx.mneg(~C, ~r, m, n, _) : X.mx.Mat(C, m, n)}
  {==}

def bk.mmul_cong(~C: Data, ~r: R.CRing<C>, +m: Nat, +n: Nat, +o: Nat, -P: X.mx.Mat(C, m, n), -P2: X.mx.Mat(C, m, n), -Q: X.mx.Mat(C, n, o), -Q2: X.mx.Mat(C, n, o), e: {P == P2 : X.mx.Mat(C, m, n)}, q: {Q == Q2 : X.mx.Mat(C, n, o)}) -> {X.mx.mmul(~C, ~r, m, n, o, P, Q) == X.mx.mmul(~C, ~r, m, n, o, P2, Q2) : X.mx.Mat(C, m, o)}:
  %e : {X.mx.mmul(~C, ~r, m, n, o, P, Q) == X.mx.mmul(~C, ~r, m, n, o, _, Q2) : X.mx.Mat(C, m, o)}
  %q : {X.mx.mmul(~C, ~r, m, n, o, P, Q) == X.mx.mmul(~C, ~r, m, n, o, P, _) : X.mx.Mat(C, m, o)}
  {==}

def bk.block_cong(~C: Data, +a: Nat, +b: Nat, -A: X.mx.Mat(C, a, a), -A2: X.mx.Mat(C, a, a), -B: X.mx.Mat(C, a, b), -B2: X.mx.Mat(C, a, b), -Cm: X.mx.Mat(C, b, a), -C2: X.mx.Mat(C, b, a), -D: X.mx.Mat(C, b, b), -D2: X.mx.Mat(C, b, b), ea: {A == A2 : X.mx.Mat(C, a, a)}, eb: {B == B2 : X.mx.Mat(C, a, b)}, ec: {Cm == C2 : X.mx.Mat(C, b, a)}, ed: {D == D2 : X.mx.Mat(C, b, b)}) -> {bk.block(~C, a, b, A, B, Cm, D) == bk.block(~C, a, b, A2, B2, C2, D2) : X.mx.Mat(C, Nat.add(a, b), Nat.add(a, b))}:
  %ea : {bk.block(~C, a, b, A, B, Cm, D) == bk.block(~C, a, b, _, B2, C2, D2) : X.mx.Mat(C, Nat.add(a, b), Nat.add(a, b))}
  %eb : {bk.block(~C, a, b, A, B, Cm, D) == bk.block(~C, a, b, A, _, C2, D2) : X.mx.Mat(C, Nat.add(a, b), Nat.add(a, b))}
  %ec : {bk.block(~C, a, b, A, B, Cm, D) == bk.block(~C, a, b, A, B, _, D2) : X.mx.Mat(C, Nat.add(a, b), Nat.add(a, b))}
  %ed : {bk.block(~C, a, b, A, B, Cm, D) == bk.block(~C, a, b, A, B, Cm, _) : X.mx.Mat(C, Nat.add(a, b), Nat.add(a, b))}
  {==}

# ---- reading a block matrix (Agda's pp-block, pq-block, qp-block, qq-block)

def bk.pp_block(~C: Data, +a: Nat, +b: Nat, +A: X.mx.Mat(C, a, a), +B: X.mx.Mat(C, a, b), +Cm: X.mx.Mat(C, b, a), +D: X.mx.Mat(C, b, b)) -> {bk.pp(~C, a, b, bk.block(~C, a, b, A, B, Cm, D)) == A : X.mx.Mat(C, a, a)}:
  +n = Nat.add(a, b)
  +top = bk.hcat(~C, a, a, b, A, B)
  Equal.trans(X.mx.Mat(C, a, a), bk.pp(~C, a, b, bk.block(~C, a, b, A, B, Cm, D)), bk.ltake(~C, a, a, b, top), A,
    Equal.cong(X.mx.Mat(C, a, n), X.mx.Mat(C, a, a), y => bk.ltake(~C, a, a, b, y), bk.vtake(~C, a, b, n, bk.block(~C, a, b, A, B, Cm, D)), top,
      bk.vtake_vcat(~C, a, b, n, top, bk.hcat(~C, b, a, b, Cm, D))),
    bk.ltake_hcat(~C, a, a, b, A, B))

def bk.pq_block(~C: Data, +a: Nat, +b: Nat, +A: X.mx.Mat(C, a, a), +B: X.mx.Mat(C, a, b), +Cm: X.mx.Mat(C, b, a), +D: X.mx.Mat(C, b, b)) -> {bk.pq(~C, a, b, bk.block(~C, a, b, A, B, Cm, D)) == B : X.mx.Mat(C, a, b)}:
  +n = Nat.add(a, b)
  +top = bk.hcat(~C, a, a, b, A, B)
  Equal.trans(X.mx.Mat(C, a, b), bk.pq(~C, a, b, bk.block(~C, a, b, A, B, Cm, D)), bk.ldrop(~C, a, a, b, top), B,
    Equal.cong(X.mx.Mat(C, a, n), X.mx.Mat(C, a, b), y => bk.ldrop(~C, a, a, b, y), bk.vtake(~C, a, b, n, bk.block(~C, a, b, A, B, Cm, D)), top,
      bk.vtake_vcat(~C, a, b, n, top, bk.hcat(~C, b, a, b, Cm, D))),
    bk.ldrop_hcat(~C, a, a, b, A, B))

def bk.qp_block(~C: Data, +a: Nat, +b: Nat, +A: X.mx.Mat(C, a, a), +B: X.mx.Mat(C, a, b), +Cm: X.mx.Mat(C, b, a), +D: X.mx.Mat(C, b, b)) -> {bk.qp(~C, a, b, bk.block(~C, a, b, A, B, Cm, D)) == Cm : X.mx.Mat(C, b, a)}:
  +n = Nat.add(a, b)
  +bot = bk.hcat(~C, b, a, b, Cm, D)
  Equal.trans(X.mx.Mat(C, b, a), bk.qp(~C, a, b, bk.block(~C, a, b, A, B, Cm, D)), bk.ltake(~C, b, a, b, bot), Cm,
    Equal.cong(X.mx.Mat(C, b, n), X.mx.Mat(C, b, a), y => bk.ltake(~C, b, a, b, y), bk.vdrop(~C, a, b, n, bk.block(~C, a, b, A, B, Cm, D)), bot,
      bk.vdrop_vcat(~C, a, b, n, bk.hcat(~C, a, a, b, A, B), bot)),
    bk.ltake_hcat(~C, b, a, b, Cm, D))

def bk.qq_block(~C: Data, +a: Nat, +b: Nat, +A: X.mx.Mat(C, a, a), +B: X.mx.Mat(C, a, b), +Cm: X.mx.Mat(C, b, a), +D: X.mx.Mat(C, b, b)) -> {bk.qq(~C, a, b, bk.block(~C, a, b, A, B, Cm, D)) == D : X.mx.Mat(C, b, b)}:
  +n = Nat.add(a, b)
  +bot = bk.hcat(~C, b, a, b, Cm, D)
  Equal.trans(X.mx.Mat(C, b, b), bk.qq(~C, a, b, bk.block(~C, a, b, A, B, Cm, D)), bk.ldrop(~C, b, a, b, bot), D,
    Equal.cong(X.mx.Mat(C, b, n), X.mx.Mat(C, b, b), y => bk.ldrop(~C, b, a, b, y), bk.vdrop(~C, a, b, n, bk.block(~C, a, b, A, B, Cm, D)), bot,
      bk.vdrop_vcat(~C, a, b, n, bk.hcat(~C, a, a, b, A, B), bot)),
    bk.ldrop_hcat(~C, b, a, b, Cm, D))

# every matrix is the block matrix of its four blocks
def bk.block_eta(~C: Data, +a: Nat, +b: Nat, +M: X.mx.Mat(C, Nat.add(a, b), Nat.add(a, b))) -> {bk.block(~C, a, b, bk.pp(~C, a, b, M), bk.pq(~C, a, b, M), bk.qp(~C, a, b, M), bk.qq(~C, a, b, M)) == M : X.mx.Mat(C, Nat.add(a, b), Nat.add(a, b))}:
  +n = Nat.add(a, b)
  +top = bk.vtake(~C, a, b, n, M)
  +bot = bk.vdrop(~C, a, b, n, M)
  Equal.trans(X.mx.Mat(C, n, n), bk.block(~C, a, b, bk.pp(~C, a, b, M), bk.pq(~C, a, b, M), bk.qp(~C, a, b, M), bk.qq(~C, a, b, M)), bk.vcat(~C, a, b, n, top, bot), M,
    bk.vcat_cong(~C, a, b, n, bk.hcat(~C, a, a, b, bk.ltake(~C, a, a, b, top), bk.ldrop(~C, a, a, b, top)), top, bk.hcat(~C, b, a, b, bk.ltake(~C, b, a, b, bot), bk.ldrop(~C, b, a, b, bot)), bot,
      bk.hcat_eta(~C, a, a, b, top), bk.hcat_eta(~C, b, a, b, bot)),
    bk.vcat_eta(~C, a, b, n, M))

# Agda's blocks-ext: matrices with equal blocks are equal
def bk.blocks_ext(~C: Data, +a: Nat, +b: Nat, +M: X.mx.Mat(C, Nat.add(a, b), Nat.add(a, b)), +N: X.mx.Mat(C, Nat.add(a, b), Nat.add(a, b)), epp: {bk.pp(~C, a, b, M) == bk.pp(~C, a, b, N) : X.mx.Mat(C, a, a)}, epq: {bk.pq(~C, a, b, M) == bk.pq(~C, a, b, N) : X.mx.Mat(C, a, b)}, eqp: {bk.qp(~C, a, b, M) == bk.qp(~C, a, b, N) : X.mx.Mat(C, b, a)}, eqq: {bk.qq(~C, a, b, M) == bk.qq(~C, a, b, N) : X.mx.Mat(C, b, b)}) -> {M == N : X.mx.Mat(C, Nat.add(a, b), Nat.add(a, b))}:
  +n = Nat.add(a, b)
  +BM = bk.block(~C, a, b, bk.pp(~C, a, b, M), bk.pq(~C, a, b, M), bk.qp(~C, a, b, M), bk.qq(~C, a, b, M))
  +BN = bk.block(~C, a, b, bk.pp(~C, a, b, N), bk.pq(~C, a, b, N), bk.qp(~C, a, b, N), bk.qq(~C, a, b, N))
  Equal.trans(X.mx.Mat(C, n, n), M, BM, N,
    Equal.sym(X.mx.Mat(C, n, n), BM, M, bk.block_eta(~C, a, b, M)),
    Equal.trans(X.mx.Mat(C, n, n), BM, BN, N,
      bk.block_cong(~C, a, b, bk.pp(~C, a, b, M), bk.pp(~C, a, b, N), bk.pq(~C, a, b, M), bk.pq(~C, a, b, N), bk.qp(~C, a, b, M), bk.qp(~C, a, b, N), bk.qq(~C, a, b, M), bk.qq(~C, a, b, N), epp, epq, eqp, eqq),
      bk.block_eta(~C, a, b, N)))

# ---- multiplying in blocks (Agda's sum-split, done once for a whole row)

# (T on U) N = (T N) on (U N)
def bk.mmul_vcat(~C: Data, ~r: R.CRing<C>, +m: Nat, +n: Nat, +k: Nat, +o: Nat, T: X.mx.Mat(C, m, k), +U: X.mx.Mat(C, n, k), +N: X.mx.Mat(C, k, o)) -> {X.mx.mmul(~C, ~r, Nat.add(m, n), k, o, bk.vcat(~C, m, n, k, T, U), N) == bk.vcat(~C, m, n, o, X.mx.mmul(~C, ~r, m, k, o, T, N), X.mx.mmul(~C, ~r, n, k, o, U, N)) : X.mx.Mat(C, Nat.add(m, n), o)}:
  match m:
    case 0n:
      match T:
        case V.VNil{}:
          {==}
    case 1n+p:
      match T:
        case V.VCon{+t, +Ts}:
          V.v.cons_eq(V.Vec(C, o), Nat.add(p, n), X.mx.vm(~C, ~r, k, o, t, N), X.mx.vm(~C, ~r, k, o, t, N),
            X.mx.mmul(~C, ~r, Nat.add(p, n), k, o, bk.vcat(~C, p, n, k, Ts, U), N), bk.vcat(~C, p, n, o, X.mx.mmul(~C, ~r, p, k, o, Ts, N), X.mx.mmul(~C, ~r, n, k, o, U, N)),
            {==}, bk.mmul_vcat(~C, ~r, p, n, k, o, Ts, U, N))

# x [P Q] = [x P, x Q]
def bk.vm_hcat(~C: Data, ~r: R.CRing<C>, +n: Nat, +c: Nat, +d: Nat, x: V.Vec(C, n), P: X.mx.Mat(C, n, c), Q: X.mx.Mat(C, n, d)) -> {X.mx.vm(~C, ~r, n, Nat.add(c, d), x, bk.hcat(~C, n, c, d, P, Q)) == V.v.app(~C, c, d, X.mx.vm(~C, ~r, n, c, x, P), X.mx.vm(~C, ~r, n, d, x, Q)) : V.Vec(C, Nat.add(c, d))}:
  match n:
    case 0n:
      V.v.rep_app(~C, c, d, R.cr.zero(~C, ~r))
    case 1n+p:
      match x P Q:
        case V.VCon{+a, +xs} V.VCon{+u, +Ps} V.VCon{+w, +Qs}:
          +cd = Nat.add(c, d)
          +au = V.v.scale(~C, ~r, a, c, u)
          +aw = V.v.scale(~C, ~r, a, d, w)
          +xP = X.mx.vm(~C, ~r, p, c, xs, Ps)
          +xQ = X.mx.vm(~C, ~r, p, d, xs, Qs)
          Equal.trans(V.Vec(C, cd),
            V.v.add(~C, ~r, cd, V.v.scale(~C, ~r, a, cd, V.v.app(~C, c, d, u, w)), X.mx.vm(~C, ~r, p, cd, xs, bk.hcat(~C, p, c, d, Ps, Qs))),
            V.v.add(~C, ~r, cd, V.v.app(~C, c, d, au, aw), V.v.app(~C, c, d, xP, xQ)),
            V.v.app(~C, c, d, V.v.add(~C, ~r, c, au, xP), V.v.add(~C, ~r, d, aw, xQ)),
            X.mx.vadd_cong(~C, ~r, cd, V.v.scale(~C, ~r, a, cd, V.v.app(~C, c, d, u, w)), V.v.app(~C, c, d, au, aw), X.mx.vm(~C, ~r, p, cd, xs, bk.hcat(~C, p, c, d, Ps, Qs)), V.v.app(~C, c, d, xP, xQ),
              V.v.scale_app(~C, ~r, a, c, d, u, w), bk.vm_hcat(~C, ~r, p, c, d, xs, Ps, Qs)),
            V.v.add_app(~C, ~r, c, d, au, aw, xP, xQ))

# (x ++ y) (T on U) = x T + y U
def bk.vm_vcat(~C: Data, ~r: R.CRing<C>, +m: Nat, +n: Nat, +o: Nat, x: V.Vec(C, m), +y: V.Vec(C, n), T: X.mx.Mat(C, m, o), +U: X.mx.Mat(C, n, o)) -> {X.mx.vm(~C, ~r, Nat.add(m, n), o, V.v.app(~C, m, n, x, y), bk.vcat(~C, m, n, o, T, U)) == V.v.add(~C, ~r, o, X.mx.vm(~C, ~r, m, o, x, T), X.mx.vm(~C, ~r, n, o, y, U)) : V.Vec(C, o)}:
  match m:
    case 0n:
      match x T:
        case V.VNil{} V.VNil{}:
          Equal.sym(V.Vec(C, o), V.v.add(~C, ~r, o, X.mx.zv(~C, ~r, o), X.mx.vm(~C, ~r, n, o, y, U)), X.mx.vm(~C, ~r, n, o, y, U), V.v.add_idl(~C, ~r, o, X.mx.vm(~C, ~r, n, o, y, U)))
    case 1n+p:
      match x T:
        case V.VCon{+a, +xs} V.VCon{+t, +Ts}:
          +st = V.v.scale(~C, ~r, a, o, t)
          +vx = X.mx.vm(~C, ~r, p, o, xs, Ts)
          +vy = X.mx.vm(~C, ~r, n, o, y, U)
          +rest = X.mx.vm(~C, ~r, Nat.add(p, n), o, V.v.app(~C, p, n, xs, y), bk.vcat(~C, p, n, o, Ts, U))
          Equal.trans(V.Vec(C, o), V.v.add(~C, ~r, o, st, rest), V.v.add(~C, ~r, o, st, V.v.add(~C, ~r, o, vx, vy)), V.v.add(~C, ~r, o, V.v.add(~C, ~r, o, st, vx), vy),
            Equal.cong(V.Vec(C, o), V.Vec(C, o), z => V.v.add(~C, ~r, o, st, z), rest, V.v.add(~C, ~r, o, vx, vy), bk.vm_vcat(~C, ~r, p, n, o, xs, y, Ts, U)),
            Equal.sym(V.Vec(C, o), V.v.add(~C, ~r, o, V.v.add(~C, ~r, o, st, vx), vy), V.v.add(~C, ~r, o, st, V.v.add(~C, ~r, o, vx, vy)), V.v.add_assoc(~C, ~r, o, st, vx, vy)))

# [L Y] ([P Q] on [G H]) = [L P + Y G, L Q + Y H]: a band of rows times a block matrix
def bk.hmul(~C: Data, ~r: R.CRing<C>, +m: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, L: X.mx.Mat(C, m, a), Y: X.mx.Mat(C, m, b), +P: X.mx.Mat(C, a, c), +Q: X.mx.Mat(C, a, d), +G: X.mx.Mat(C, b, c), +H: X.mx.Mat(C, b, d)) -> {X.mx.mmul(~C, ~r, m, Nat.add(a, b), Nat.add(c, d), bk.hcat(~C, m, a, b, L, Y), bk.vcat(~C, a, b, Nat.add(c, d), bk.hcat(~C, a, c, d, P, Q), bk.hcat(~C, b, c, d, G, H))) == bk.hcat(~C, m, c, d, X.mx.madd(~C, ~r, m, c, X.mx.mmul(~C, ~r, m, a, c, L, P), X.mx.mmul(~C, ~r, m, b, c, Y, G)), X.mx.madd(~C, ~r, m, d, X.mx.mmul(~C, ~r, m, a, d, L, Q), X.mx.mmul(~C, ~r, m, b, d, Y, H))) : X.mx.Mat(C, m, Nat.add(c, d))}:
  match m:
    case 0n:
      {==}
    case 1n+p:
      match L Y:
        case V.VCon{+x, +Ls} V.VCon{+y, +Ys}:
          +cd = Nat.add(c, d)
          +PQ = bk.hcat(~C, a, c, d, P, Q)
          +GH = bk.hcat(~C, b, c, d, G, H)
          +N = bk.vcat(~C, a, b, cd, PQ, GH)
          +xP = X.mx.vm(~C, ~r, a, c, x, P)
          +xQ = X.mx.vm(~C, ~r, a, d, x, Q)
          +yG = X.mx.vm(~C, ~r, b, c, y, G)
          +yH = X.mx.vm(~C, ~r, b, d, y, H)
          V.v.cons_eq(V.Vec(C, cd), p,
            X.mx.vm(~C, ~r, Nat.add(a, b), cd, V.v.app(~C, a, b, x, y), N),
            V.v.app(~C, c, d, V.v.add(~C, ~r, c, xP, yG), V.v.add(~C, ~r, d, xQ, yH)),
            X.mx.mmul(~C, ~r, p, Nat.add(a, b), cd, bk.hcat(~C, p, a, b, Ls, Ys), N),
            bk.hcat(~C, p, c, d, X.mx.madd(~C, ~r, p, c, X.mx.mmul(~C, ~r, p, a, c, Ls, P), X.mx.mmul(~C, ~r, p, b, c, Ys, G)), X.mx.madd(~C, ~r, p, d, X.mx.mmul(~C, ~r, p, a, d, Ls, Q), X.mx.mmul(~C, ~r, p, b, d, Ys, H))),
            Equal.trans(V.Vec(C, cd), X.mx.vm(~C, ~r, Nat.add(a, b), cd, V.v.app(~C, a, b, x, y), N), V.v.add(~C, ~r, cd, X.mx.vm(~C, ~r, a, cd, x, PQ), X.mx.vm(~C, ~r, b, cd, y, GH)), V.v.app(~C, c, d, V.v.add(~C, ~r, c, xP, yG), V.v.add(~C, ~r, d, xQ, yH)),
              bk.vm_vcat(~C, ~r, a, b, cd, x, y, PQ, GH),
              Equal.trans(V.Vec(C, cd), V.v.add(~C, ~r, cd, X.mx.vm(~C, ~r, a, cd, x, PQ), X.mx.vm(~C, ~r, b, cd, y, GH)), V.v.add(~C, ~r, cd, V.v.app(~C, c, d, xP, xQ), V.v.app(~C, c, d, yG, yH)), V.v.app(~C, c, d, V.v.add(~C, ~r, c, xP, yG), V.v.add(~C, ~r, d, xQ, yH)),
                X.mx.vadd_cong(~C, ~r, cd, X.mx.vm(~C, ~r, a, cd, x, PQ), V.v.app(~C, c, d, xP, xQ), X.mx.vm(~C, ~r, b, cd, y, GH), V.v.app(~C, c, d, yG, yH), bk.vm_hcat(~C, ~r, a, c, d, x, P, Q), bk.vm_hcat(~C, ~r, b, c, d, y, G, H)),
                V.v.add_app(~C, ~r, c, d, xP, xQ, yG, yH))),
            bk.hmul(~C, ~r, p, a, b, c, d, Ls, Ys, P, Q, G, H))

# [[A, B], [Cm, D]] [[A2, B2], [C2, D2]] = [[A A2 + B C2, A B2 + B D2], [Cm A2 + D C2, Cm B2 + D D2]]
def bk.block_mul(~C: Data, ~r: R.CRing<C>, +a: Nat, +b: Nat, +A: X.mx.Mat(C, a, a), +B: X.mx.Mat(C, a, b), +Cm: X.mx.Mat(C, b, a), +D: X.mx.Mat(C, b, b), +A2: X.mx.Mat(C, a, a), +B2: X.mx.Mat(C, a, b), +C2: X.mx.Mat(C, b, a), +D2: X.mx.Mat(C, b, b)) -> {X.mx.mmul(~C, ~r, Nat.add(a, b), Nat.add(a, b), Nat.add(a, b), bk.block(~C, a, b, A, B, Cm, D), bk.block(~C, a, b, A2, B2, C2, D2)) == bk.block(~C, a, b, X.mx.madd(~C, ~r, a, a, X.mx.mmul(~C, ~r, a, a, a, A, A2), X.mx.mmul(~C, ~r, a, b, a, B, C2)), X.mx.madd(~C, ~r, a, b, X.mx.mmul(~C, ~r, a, a, b, A, B2), X.mx.mmul(~C, ~r, a, b, b, B, D2)), X.mx.madd(~C, ~r, b, a, X.mx.mmul(~C, ~r, b, a, a, Cm, A2), X.mx.mmul(~C, ~r, b, b, a, D, C2)), X.mx.madd(~C, ~r, b, b, X.mx.mmul(~C, ~r, b, a, b, Cm, B2), X.mx.mmul(~C, ~r, b, b, b, D, D2))) : X.mx.Mat(C, Nat.add(a, b), Nat.add(a, b))}:
  +n = Nat.add(a, b)
  +N = bk.block(~C, a, b, A2, B2, C2, D2)
  +top = bk.hcat(~C, a, a, b, A, B)
  +bot = bk.hcat(~C, b, a, b, Cm, D)
  +top2 = bk.hcat(~C, a, a, b, X.mx.madd(~C, ~r, a, a, X.mx.mmul(~C, ~r, a, a, a, A, A2), X.mx.mmul(~C, ~r, a, b, a, B, C2)), X.mx.madd(~C, ~r, a, b, X.mx.mmul(~C, ~r, a, a, b, A, B2), X.mx.mmul(~C, ~r, a, b, b, B, D2)))
  +bot2 = bk.hcat(~C, b, a, b, X.mx.madd(~C, ~r, b, a, X.mx.mmul(~C, ~r, b, a, a, Cm, A2), X.mx.mmul(~C, ~r, b, b, a, D, C2)), X.mx.madd(~C, ~r, b, b, X.mx.mmul(~C, ~r, b, a, b, Cm, B2), X.mx.mmul(~C, ~r, b, b, b, D, D2)))
  Equal.trans(X.mx.Mat(C, n, n), X.mx.mmul(~C, ~r, n, n, n, bk.block(~C, a, b, A, B, Cm, D), N), bk.vcat(~C, a, b, n, X.mx.mmul(~C, ~r, a, n, n, top, N), X.mx.mmul(~C, ~r, b, n, n, bot, N)), bk.vcat(~C, a, b, n, top2, bot2),
    bk.mmul_vcat(~C, ~r, a, b, n, n, top, bot, N),
    bk.vcat_cong(~C, a, b, n, X.mx.mmul(~C, ~r, a, n, n, top, N), top2, X.mx.mmul(~C, ~r, b, n, n, bot, N), bot2,
      bk.hmul(~C, ~r, a, a, b, a, b, A, B, A2, B2, C2, D2), bk.hmul(~C, ~r, b, a, b, a, b, Cm, D, A2, B2, C2, D2)))

# M N in blocks, for any M and N
def bk.mul_blocks(~C: Data, ~r: R.CRing<C>, +a: Nat, +b: Nat, +M: X.mx.Mat(C, Nat.add(a, b), Nat.add(a, b)), +N: X.mx.Mat(C, Nat.add(a, b), Nat.add(a, b))) -> {X.mx.mmul(~C, ~r, Nat.add(a, b), Nat.add(a, b), Nat.add(a, b), M, N) == bk.block(~C, a, b, X.mx.madd(~C, ~r, a, a, X.mx.mmul(~C, ~r, a, a, a, bk.pp(~C, a, b, M), bk.pp(~C, a, b, N)), X.mx.mmul(~C, ~r, a, b, a, bk.pq(~C, a, b, M), bk.qp(~C, a, b, N))), X.mx.madd(~C, ~r, a, b, X.mx.mmul(~C, ~r, a, a, b, bk.pp(~C, a, b, M), bk.pq(~C, a, b, N)), X.mx.mmul(~C, ~r, a, b, b, bk.pq(~C, a, b, M), bk.qq(~C, a, b, N))), X.mx.madd(~C, ~r, b, a, X.mx.mmul(~C, ~r, b, a, a, bk.qp(~C, a, b, M), bk.pp(~C, a, b, N)), X.mx.mmul(~C, ~r, b, b, a, bk.qq(~C, a, b, M), bk.qp(~C, a, b, N))), X.mx.madd(~C, ~r, b, b, X.mx.mmul(~C, ~r, b, a, b, bk.qp(~C, a, b, M), bk.pq(~C, a, b, N)), X.mx.mmul(~C, ~r, b, b, b, bk.qq(~C, a, b, M), bk.qq(~C, a, b, N)))) : X.mx.Mat(C, Nat.add(a, b), Nat.add(a, b))}:
  +n = Nat.add(a, b)
  +BM = bk.block(~C, a, b, bk.pp(~C, a, b, M), bk.pq(~C, a, b, M), bk.qp(~C, a, b, M), bk.qq(~C, a, b, M))
  +BN = bk.block(~C, a, b, bk.pp(~C, a, b, N), bk.pq(~C, a, b, N), bk.qp(~C, a, b, N), bk.qq(~C, a, b, N))
  Equal.trans(X.mx.Mat(C, n, n), X.mx.mmul(~C, ~r, n, n, n, M, N), X.mx.mmul(~C, ~r, n, n, n, BM, BN), bk.block(~C, a, b, X.mx.madd(~C, ~r, a, a, X.mx.mmul(~C, ~r, a, a, a, bk.pp(~C, a, b, M), bk.pp(~C, a, b, N)), X.mx.mmul(~C, ~r, a, b, a, bk.pq(~C, a, b, M), bk.qp(~C, a, b, N))), X.mx.madd(~C, ~r, a, b, X.mx.mmul(~C, ~r, a, a, b, bk.pp(~C, a, b, M), bk.pq(~C, a, b, N)), X.mx.mmul(~C, ~r, a, b, b, bk.pq(~C, a, b, M), bk.qq(~C, a, b, N))), X.mx.madd(~C, ~r, b, a, X.mx.mmul(~C, ~r, b, a, a, bk.qp(~C, a, b, M), bk.pp(~C, a, b, N)), X.mx.mmul(~C, ~r, b, b, a, bk.qq(~C, a, b, M), bk.qp(~C, a, b, N))), X.mx.madd(~C, ~r, b, b, X.mx.mmul(~C, ~r, b, a, b, bk.qp(~C, a, b, M), bk.pq(~C, a, b, N)), X.mx.mmul(~C, ~r, b, b, b, bk.qq(~C, a, b, M), bk.qq(~C, a, b, N)))),
    bk.mmul_cong(~C, ~r, n, n, n, M, BM, N, BN, Equal.sym(X.mx.Mat(C, n, n), BM, M, bk.block_eta(~C, a, b, M)), Equal.sym(X.mx.Mat(C, n, n), BN, N, bk.block_eta(~C, a, b, N))),
    bk.block_mul(~C, ~r, a, b, bk.pp(~C, a, b, M), bk.pq(~C, a, b, M), bk.qp(~C, a, b, M), bk.qq(~C, a, b, M), bk.pp(~C, a, b, N), bk.pq(~C, a, b, N), bk.qp(~C, a, b, N), bk.qq(~C, a, b, N)))

# Agda's pp-·ᴹ: pp (M N) = pp M pp N + pq M qp N
def bk.pp_mul(~C: Data, ~r: R.CRing<C>, +a: Nat, +b: Nat, +M: X.mx.Mat(C, Nat.add(a, b), Nat.add(a, b)), +N: X.mx.Mat(C, Nat.add(a, b), Nat.add(a, b))) -> {bk.pp(~C, a, b, X.mx.mmul(~C, ~r, Nat.add(a, b), Nat.add(a, b), Nat.add(a, b), M, N)) == X.mx.madd(~C, ~r, a, a, X.mx.mmul(~C, ~r, a, a, a, bk.pp(~C, a, b, M), bk.pp(~C, a, b, N)), X.mx.mmul(~C, ~r, a, b, a, bk.pq(~C, a, b, M), bk.qp(~C, a, b, N))) : X.mx.Mat(C, a, a)}:
  +n = Nat.add(a, b)
  +P1 = X.mx.madd(~C, ~r, a, a, X.mx.mmul(~C, ~r, a, a, a, bk.pp(~C, a, b, M), bk.pp(~C, a, b, N)), X.mx.mmul(~C, ~r, a, b, a, bk.pq(~C, a, b, M), bk.qp(~C, a, b, N)))
  +P2 = X.mx.madd(~C, ~r, a, b, X.mx.mmul(~C, ~r, a, a, b, bk.pp(~C, a, b, M), bk.pq(~C, a, b, N)), X.mx.mmul(~C, ~r, a, b, b, bk.pq(~C, a, b, M), bk.qq(~C, a, b, N)))
  +P3 = X.mx.madd(~C, ~r, b, a, X.mx.mmul(~C, ~r, b, a, a, bk.qp(~C, a, b, M), bk.pp(~C, a, b, N)), X.mx.mmul(~C, ~r, b, b, a, bk.qq(~C, a, b, M), bk.qp(~C, a, b, N)))
  +P4 = X.mx.madd(~C, ~r, b, b, X.mx.mmul(~C, ~r, b, a, b, bk.qp(~C, a, b, M), bk.pq(~C, a, b, N)), X.mx.mmul(~C, ~r, b, b, b, bk.qq(~C, a, b, M), bk.qq(~C, a, b, N)))
  Equal.trans(X.mx.Mat(C, a, a), bk.pp(~C, a, b, X.mx.mmul(~C, ~r, n, n, n, M, N)), bk.pp(~C, a, b, bk.block(~C, a, b, P1, P2, P3, P4)), P1,
    Equal.cong(X.mx.Mat(C, n, n), X.mx.Mat(C, a, a), y => bk.pp(~C, a, b, y), X.mx.mmul(~C, ~r, n, n, n, M, N), bk.block(~C, a, b, P1, P2, P3, P4), bk.mul_blocks(~C, ~r, a, b, M, N)),
    bk.pp_block(~C, a, b, P1, P2, P3, P4))

# Agda's pq-·ᴹ: pq (M N) = pp M pq N + pq M qq N
def bk.pq_mul(~C: Data, ~r: R.CRing<C>, +a: Nat, +b: Nat, +M: X.mx.Mat(C, Nat.add(a, b), Nat.add(a, b)), +N: X.mx.Mat(C, Nat.add(a, b), Nat.add(a, b))) -> {bk.pq(~C, a, b, X.mx.mmul(~C, ~r, Nat.add(a, b), Nat.add(a, b), Nat.add(a, b), M, N)) == X.mx.madd(~C, ~r, a, b, X.mx.mmul(~C, ~r, a, a, b, bk.pp(~C, a, b, M), bk.pq(~C, a, b, N)), X.mx.mmul(~C, ~r, a, b, b, bk.pq(~C, a, b, M), bk.qq(~C, a, b, N))) : X.mx.Mat(C, a, b)}:
  +n = Nat.add(a, b)
  +P1 = X.mx.madd(~C, ~r, a, a, X.mx.mmul(~C, ~r, a, a, a, bk.pp(~C, a, b, M), bk.pp(~C, a, b, N)), X.mx.mmul(~C, ~r, a, b, a, bk.pq(~C, a, b, M), bk.qp(~C, a, b, N)))
  +P2 = X.mx.madd(~C, ~r, a, b, X.mx.mmul(~C, ~r, a, a, b, bk.pp(~C, a, b, M), bk.pq(~C, a, b, N)), X.mx.mmul(~C, ~r, a, b, b, bk.pq(~C, a, b, M), bk.qq(~C, a, b, N)))
  +P3 = X.mx.madd(~C, ~r, b, a, X.mx.mmul(~C, ~r, b, a, a, bk.qp(~C, a, b, M), bk.pp(~C, a, b, N)), X.mx.mmul(~C, ~r, b, b, a, bk.qq(~C, a, b, M), bk.qp(~C, a, b, N)))
  +P4 = X.mx.madd(~C, ~r, b, b, X.mx.mmul(~C, ~r, b, a, b, bk.qp(~C, a, b, M), bk.pq(~C, a, b, N)), X.mx.mmul(~C, ~r, b, b, b, bk.qq(~C, a, b, M), bk.qq(~C, a, b, N)))
  Equal.trans(X.mx.Mat(C, a, b), bk.pq(~C, a, b, X.mx.mmul(~C, ~r, n, n, n, M, N)), bk.pq(~C, a, b, bk.block(~C, a, b, P1, P2, P3, P4)), P2,
    Equal.cong(X.mx.Mat(C, n, n), X.mx.Mat(C, a, b), y => bk.pq(~C, a, b, y), X.mx.mmul(~C, ~r, n, n, n, M, N), bk.block(~C, a, b, P1, P2, P3, P4), bk.mul_blocks(~C, ~r, a, b, M, N)),
    bk.pq_block(~C, a, b, P1, P2, P3, P4))

# Agda's qp-·ᴹ: qp (M N) = qp M pp N + qq M qp N
def bk.qp_mul(~C: Data, ~r: R.CRing<C>, +a: Nat, +b: Nat, +M: X.mx.Mat(C, Nat.add(a, b), Nat.add(a, b)), +N: X.mx.Mat(C, Nat.add(a, b), Nat.add(a, b))) -> {bk.qp(~C, a, b, X.mx.mmul(~C, ~r, Nat.add(a, b), Nat.add(a, b), Nat.add(a, b), M, N)) == X.mx.madd(~C, ~r, b, a, X.mx.mmul(~C, ~r, b, a, a, bk.qp(~C, a, b, M), bk.pp(~C, a, b, N)), X.mx.mmul(~C, ~r, b, b, a, bk.qq(~C, a, b, M), bk.qp(~C, a, b, N))) : X.mx.Mat(C, b, a)}:
  +n = Nat.add(a, b)
  +P1 = X.mx.madd(~C, ~r, a, a, X.mx.mmul(~C, ~r, a, a, a, bk.pp(~C, a, b, M), bk.pp(~C, a, b, N)), X.mx.mmul(~C, ~r, a, b, a, bk.pq(~C, a, b, M), bk.qp(~C, a, b, N)))
  +P2 = X.mx.madd(~C, ~r, a, b, X.mx.mmul(~C, ~r, a, a, b, bk.pp(~C, a, b, M), bk.pq(~C, a, b, N)), X.mx.mmul(~C, ~r, a, b, b, bk.pq(~C, a, b, M), bk.qq(~C, a, b, N)))
  +P3 = X.mx.madd(~C, ~r, b, a, X.mx.mmul(~C, ~r, b, a, a, bk.qp(~C, a, b, M), bk.pp(~C, a, b, N)), X.mx.mmul(~C, ~r, b, b, a, bk.qq(~C, a, b, M), bk.qp(~C, a, b, N)))
  +P4 = X.mx.madd(~C, ~r, b, b, X.mx.mmul(~C, ~r, b, a, b, bk.qp(~C, a, b, M), bk.pq(~C, a, b, N)), X.mx.mmul(~C, ~r, b, b, b, bk.qq(~C, a, b, M), bk.qq(~C, a, b, N)))
  Equal.trans(X.mx.Mat(C, b, a), bk.qp(~C, a, b, X.mx.mmul(~C, ~r, n, n, n, M, N)), bk.qp(~C, a, b, bk.block(~C, a, b, P1, P2, P3, P4)), P3,
    Equal.cong(X.mx.Mat(C, n, n), X.mx.Mat(C, b, a), y => bk.qp(~C, a, b, y), X.mx.mmul(~C, ~r, n, n, n, M, N), bk.block(~C, a, b, P1, P2, P3, P4), bk.mul_blocks(~C, ~r, a, b, M, N)),
    bk.qp_block(~C, a, b, P1, P2, P3, P4))

# Agda's qq-·ᴹ: qq (M N) = qp M pq N + qq M qq N
def bk.qq_mul(~C: Data, ~r: R.CRing<C>, +a: Nat, +b: Nat, +M: X.mx.Mat(C, Nat.add(a, b), Nat.add(a, b)), +N: X.mx.Mat(C, Nat.add(a, b), Nat.add(a, b))) -> {bk.qq(~C, a, b, X.mx.mmul(~C, ~r, Nat.add(a, b), Nat.add(a, b), Nat.add(a, b), M, N)) == X.mx.madd(~C, ~r, b, b, X.mx.mmul(~C, ~r, b, a, b, bk.qp(~C, a, b, M), bk.pq(~C, a, b, N)), X.mx.mmul(~C, ~r, b, b, b, bk.qq(~C, a, b, M), bk.qq(~C, a, b, N))) : X.mx.Mat(C, b, b)}:
  +n = Nat.add(a, b)
  +P1 = X.mx.madd(~C, ~r, a, a, X.mx.mmul(~C, ~r, a, a, a, bk.pp(~C, a, b, M), bk.pp(~C, a, b, N)), X.mx.mmul(~C, ~r, a, b, a, bk.pq(~C, a, b, M), bk.qp(~C, a, b, N)))
  +P2 = X.mx.madd(~C, ~r, a, b, X.mx.mmul(~C, ~r, a, a, b, bk.pp(~C, a, b, M), bk.pq(~C, a, b, N)), X.mx.mmul(~C, ~r, a, b, b, bk.pq(~C, a, b, M), bk.qq(~C, a, b, N)))
  +P3 = X.mx.madd(~C, ~r, b, a, X.mx.mmul(~C, ~r, b, a, a, bk.qp(~C, a, b, M), bk.pp(~C, a, b, N)), X.mx.mmul(~C, ~r, b, b, a, bk.qq(~C, a, b, M), bk.qp(~C, a, b, N)))
  +P4 = X.mx.madd(~C, ~r, b, b, X.mx.mmul(~C, ~r, b, a, b, bk.qp(~C, a, b, M), bk.pq(~C, a, b, N)), X.mx.mmul(~C, ~r, b, b, b, bk.qq(~C, a, b, M), bk.qq(~C, a, b, N)))
  Equal.trans(X.mx.Mat(C, b, b), bk.qq(~C, a, b, X.mx.mmul(~C, ~r, n, n, n, M, N)), bk.qq(~C, a, b, bk.block(~C, a, b, P1, P2, P3, P4)), P4,
    Equal.cong(X.mx.Mat(C, n, n), X.mx.Mat(C, b, b), y => bk.qq(~C, a, b, y), X.mx.mmul(~C, ~r, n, n, n, M, N), bk.block(~C, a, b, P1, P2, P3, P4), bk.mul_blocks(~C, ~r, a, b, M, N)),
    bk.qq_block(~C, a, b, P1, P2, P3, P4))

# ---- transposes and Gram matrices in blocks (Uncertainty's curvature-pp ..)

# n empty rows on n' empty rows
def bk.vcat_nils(~C: Data, +a: Nat, +b: Nat) -> {bk.vcat(~C, a, b, 0n, X.mx.nils(~C, a), X.mx.nils(~C, b)) == X.mx.nils(~C, Nat.add(a, b)) : X.mx.Mat(C, Nat.add(a, b), 0n)}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      V.v.cons_eq(V.Vec(C, 0n), Nat.add(p, b), V.VNil{}, V.VNil{}, bk.vcat(~C, p, b, 0n, X.mx.nils(~C, p), X.mx.nils(~C, b)), X.mx.nils(~C, Nat.add(p, b)), {==}, bk.vcat_nils(~C, p, b))

# a column x ++ y in front of T on U is (x in front of T) on (y in front of U)
def bk.zcons_vcat(~C: Data, +a: Nat, +b: Nat, +k: Nat, x: V.Vec(C, a), +y: V.Vec(C, b), T: X.mx.Mat(C, a, k), +U: X.mx.Mat(C, b, k)) -> {X.mx.zcons(~C, Nat.add(a, b), k, V.v.app(~C, a, b, x, y), bk.vcat(~C, a, b, k, T, U)) == bk.vcat(~C, a, b, 1n+k, X.mx.zcons(~C, a, k, x, T), X.mx.zcons(~C, b, k, y, U)) : X.mx.Mat(C, Nat.add(a, b), 1n+k)}:
  match a:
    case 0n:
      match x T:
        case V.VNil{} V.VNil{}:
          {==}
    case 1n+p:
      match x T:
        case V.VCon{+x0, +xs} V.VCon{+t, +Ts}:
          +h = {V.VCon{x0, t} : V.Vec(C, 1n+k)}
          V.v.cons_eq(V.Vec(C, 1n+k), Nat.add(p, b), h, h,
            X.mx.zcons(~C, Nat.add(p, b), k, V.v.app(~C, p, b, xs, y), bk.vcat(~C, p, b, k, Ts, U)), bk.vcat(~C, p, b, 1n+k, X.mx.zcons(~C, p, k, xs, Ts), X.mx.zcons(~C, b, k, y, U)),
            {==}, bk.zcons_vcat(~C, p, b, k, xs, y, Ts, U))

# [L Q]ᵀ = Lᵀ on Qᵀ
def bk.tr_hcat(~C: Data, +n: Nat, +a: Nat, +b: Nat, +L: X.mx.Mat(C, n, a), +Q: X.mx.Mat(C, n, b)) -> {X.mx.tr(~C, n, Nat.add(a, b), bk.hcat(~C, n, a, b, L, Q)) == bk.vcat(~C, a, b, n, X.mx.tr(~C, n, a, L), X.mx.tr(~C, n, b, Q)) : X.mx.Mat(C, Nat.add(a, b), n)}:
  match n:
    case 0n:
      Equal.sym(X.mx.Mat(C, Nat.add(a, b), 0n), bk.vcat(~C, a, b, 0n, X.mx.nils(~C, a), X.mx.nils(~C, b)), X.mx.nils(~C, Nat.add(a, b)), bk.vcat_nils(~C, a, b))
    case 1n+q:
      match L Q:
        case V.VCon{+l, +Ls} V.VCon{+w, +Qs}:
          +ab = Nat.add(a, b)
          +lw = V.v.app(~C, a, b, l, w)
          +tL = X.mx.tr(~C, q, a, Ls)
          +tQ = X.mx.tr(~C, q, b, Qs)
          Equal.trans(X.mx.Mat(C, ab, 1n+q), X.mx.zcons(~C, ab, q, lw, X.mx.tr(~C, q, ab, bk.hcat(~C, q, a, b, Ls, Qs))), X.mx.zcons(~C, ab, q, lw, bk.vcat(~C, a, b, q, tL, tQ)), bk.vcat(~C, a, b, 1n+q, X.mx.zcons(~C, a, q, l, tL), X.mx.zcons(~C, b, q, w, tQ)),
            X.mx.zcons_cong(~C, ab, q, lw, lw, X.mx.tr(~C, q, ab, bk.hcat(~C, q, a, b, Ls, Qs)), bk.vcat(~C, a, b, q, tL, tQ), {==}, bk.tr_hcat(~C, q, a, b, Ls, Qs)),
            bk.zcons_vcat(~C, a, b, q, l, w, tL, tQ))

# P [L Q] = [P L, P Q]
def bk.mmul_hcat(~C: Data, ~r: R.CRing<C>, +m: Nat, +n: Nat, +c: Nat, +d: Nat, P: X.mx.Mat(C, m, n), +L: X.mx.Mat(C, n, c), +Q: X.mx.Mat(C, n, d)) -> {X.mx.mmul(~C, ~r, m, n, Nat.add(c, d), P, bk.hcat(~C, n, c, d, L, Q)) == bk.hcat(~C, m, c, d, X.mx.mmul(~C, ~r, m, n, c, P, L), X.mx.mmul(~C, ~r, m, n, d, P, Q)) : X.mx.Mat(C, m, Nat.add(c, d))}:
  match m:
    case 0n:
      {==}
    case 1n+q:
      match P:
        case V.VCon{+row, +Ps}:
          V.v.cons_eq(V.Vec(C, Nat.add(c, d)), q, X.mx.vm(~C, ~r, n, Nat.add(c, d), row, bk.hcat(~C, n, c, d, L, Q)), V.v.app(~C, c, d, X.mx.vm(~C, ~r, n, c, row, L), X.mx.vm(~C, ~r, n, d, row, Q)),
            X.mx.mmul(~C, ~r, q, n, Nat.add(c, d), Ps, bk.hcat(~C, n, c, d, L, Q)), bk.hcat(~C, q, c, d, X.mx.mmul(~C, ~r, q, n, c, Ps, L), X.mx.mmul(~C, ~r, q, n, d, Ps, Q)),
            bk.vm_hcat(~C, ~r, n, c, d, row, L, Q), bk.mmul_hcat(~C, ~r, q, n, c, d, Ps, L, Q))

# the Gram matrix of [L Q] under W, in blocks:
# ([L Q]ᵀ W) [L Q] = [[LᵀW L, LᵀW Q], [QᵀW L, QᵀW Q]]
def bk.gram_hcat(~C: Data, ~r: R.CRing<C>, +n: Nat, +a: Nat, +b: Nat, +L: X.mx.Mat(C, n, a), +Q: X.mx.Mat(C, n, b), +W: X.mx.Mat(C, n, n)) -> {X.mx.mmul(~C, ~r, Nat.add(a, b), n, Nat.add(a, b), X.mx.mmul(~C, ~r, Nat.add(a, b), n, n, X.mx.tr(~C, n, Nat.add(a, b), bk.hcat(~C, n, a, b, L, Q)), W), bk.hcat(~C, n, a, b, L, Q)) == bk.block(~C, a, b, X.mx.mmul(~C, ~r, a, n, a, X.mx.mmul(~C, ~r, a, n, n, X.mx.tr(~C, n, a, L), W), L), X.mx.mmul(~C, ~r, a, n, b, X.mx.mmul(~C, ~r, a, n, n, X.mx.tr(~C, n, a, L), W), Q), X.mx.mmul(~C, ~r, b, n, a, X.mx.mmul(~C, ~r, b, n, n, X.mx.tr(~C, n, b, Q), W), L), X.mx.mmul(~C, ~r, b, n, b, X.mx.mmul(~C, ~r, b, n, n, X.mx.tr(~C, n, b, Q), W), Q)) : X.mx.Mat(C, Nat.add(a, b), Nat.add(a, b))}:
  +ab = Nat.add(a, b)
  +H = bk.hcat(~C, n, a, b, L, Q)
  +tH = X.mx.tr(~C, n, ab, H)
  +tL = X.mx.tr(~C, n, a, L)
  +tQ = X.mx.tr(~C, n, b, Q)
  +LW = X.mx.mmul(~C, ~r, a, n, n, tL, W)
  +QW = X.mx.mmul(~C, ~r, b, n, n, tQ, W)
  +S2 = X.mx.mmul(~C, ~r, ab, n, ab, bk.vcat(~C, a, b, n, LW, QW), H)
  +S4 = bk.vcat(~C, a, b, ab, bk.hcat(~C, a, a, b, X.mx.mmul(~C, ~r, a, n, a, LW, L), X.mx.mmul(~C, ~r, a, n, b, LW, Q)), bk.hcat(~C, b, a, b, X.mx.mmul(~C, ~r, b, n, a, QW, L), X.mx.mmul(~C, ~r, b, n, b, QW, Q)))
  Equal.trans(X.mx.Mat(C, ab, ab), X.mx.mmul(~C, ~r, ab, n, ab, X.mx.mmul(~C, ~r, ab, n, n, tH, W), H), S2, S4,
    bk.mmul_cong(~C, ~r, ab, n, ab, X.mx.mmul(~C, ~r, ab, n, n, tH, W), bk.vcat(~C, a, b, n, LW, QW), H, H,
      Equal.trans(X.mx.Mat(C, ab, n), X.mx.mmul(~C, ~r, ab, n, n, tH, W), X.mx.mmul(~C, ~r, ab, n, n, bk.vcat(~C, a, b, n, tL, tQ), W), bk.vcat(~C, a, b, n, LW, QW),
        bk.mmul_cong(~C, ~r, ab, n, n, tH, bk.vcat(~C, a, b, n, tL, tQ), W, W, bk.tr_hcat(~C, n, a, b, L, Q), {==}),
        bk.mmul_vcat(~C, ~r, a, b, n, n, tL, tQ, W)),
      {==}),
    Equal.trans(X.mx.Mat(C, ab, ab), S2, bk.vcat(~C, a, b, ab, X.mx.mmul(~C, ~r, a, n, ab, LW, H), X.mx.mmul(~C, ~r, b, n, ab, QW, H)), S4,
      bk.mmul_vcat(~C, ~r, a, b, n, ab, LW, QW, H),
      bk.vcat_cong(~C, a, b, ab, X.mx.mmul(~C, ~r, a, n, ab, LW, H), bk.hcat(~C, a, a, b, X.mx.mmul(~C, ~r, a, n, a, LW, L), X.mx.mmul(~C, ~r, a, n, b, LW, Q)), X.mx.mmul(~C, ~r, b, n, ab, QW, H), bk.hcat(~C, b, a, b, X.mx.mmul(~C, ~r, b, n, a, QW, L), X.mx.mmul(~C, ~r, b, n, b, QW, Q)),
        bk.mmul_hcat(~C, ~r, a, n, a, b, LW, L, Q), bk.mmul_hcat(~C, ~r, b, n, a, b, QW, L, Q))))

# ---- the identity in blocks

# a zero column in front of zeros is zeros
def bk.pad_mz(~C: Data, ~r: R.CRing<C>, +m: Nat, +n: Nat) -> {X.mx.pad(~C, ~r, m, n, X.mx.mz(~C, ~r, m, n)) == X.mx.mz(~C, ~r, m, 1n+n) : X.mx.Mat(C, m, 1n+n)}:
  match m:
    case 0n:
      {==}
    case 1n+p:
      V.v.cons_eq(V.Vec(C, 1n+n), p, V.VCon{R.cr.zero(~C, ~r), X.mx.zv(~C, ~r, n)}, X.mx.zv(~C, ~r, 1n+n), X.mx.pad(~C, ~r, p, n, X.mx.mz(~C, ~r, p, n)), X.mx.mz(~C, ~r, p, 1n+n), {==}, bk.pad_mz(~C, ~r, p, n))

# a zero column in front of [L Q] goes in front of L
def bk.pad_hcat(~C: Data, ~r: R.CRing<C>, +m: Nat, +a: Nat, +b: Nat, L: X.mx.Mat(C, m, a), Q: X.mx.Mat(C, m, b)) -> {X.mx.pad(~C, ~r, m, Nat.add(a, b), bk.hcat(~C, m, a, b, L, Q)) == bk.hcat(~C, m, 1n+a, b, X.mx.pad(~C, ~r, m, a, L), Q) : X.mx.Mat(C, m, 1n+Nat.add(a, b))}:
  match m:
    case 0n:
      {==}
    case 1n+p:
      match L Q:
        case V.VCon{+l, +Ls} V.VCon{+q, +Qs}:
          V.v.cons_eq(V.Vec(C, 1n+Nat.add(a, b)), p, V.VCon{R.cr.zero(~C, ~r), V.v.app(~C, a, b, l, q)}, V.VCon{R.cr.zero(~C, ~r), V.v.app(~C, a, b, l, q)},
            X.mx.pad(~C, ~r, p, Nat.add(a, b), bk.hcat(~C, p, a, b, Ls, Qs)), bk.hcat(~C, p, 1n+a, b, X.mx.pad(~C, ~r, p, a, Ls), Qs),
            {==}, bk.pad_hcat(~C, ~r, p, a, b, Ls, Qs))

# ... and in front of a stack, in front of both parts
def bk.pad_vcat(~C: Data, ~r: R.CRing<C>, +m: Nat, +n: Nat, +k: Nat, T: X.mx.Mat(C, m, k), +U: X.mx.Mat(C, n, k)) -> {X.mx.pad(~C, ~r, Nat.add(m, n), k, bk.vcat(~C, m, n, k, T, U)) == bk.vcat(~C, m, n, 1n+k, X.mx.pad(~C, ~r, m, k, T), X.mx.pad(~C, ~r, n, k, U)) : X.mx.Mat(C, Nat.add(m, n), 1n+k)}:
  match m:
    case 0n:
      match T:
        case V.VNil{}:
          {==}
    case 1n+p:
      match T:
        case V.VCon{+t, +Ts}:
          V.v.cons_eq(V.Vec(C, 1n+k), Nat.add(p, n), V.VCon{R.cr.zero(~C, ~r), t}, V.VCon{R.cr.zero(~C, ~r), t},
            X.mx.pad(~C, ~r, Nat.add(p, n), k, bk.vcat(~C, p, n, k, Ts, U)), bk.vcat(~C, p, n, 1n+k, X.mx.pad(~C, ~r, p, k, Ts), X.mx.pad(~C, ~r, n, k, U)),
            {==}, bk.pad_vcat(~C, ~r, p, n, k, Ts, U))

# no columns beside M is M
def bk.hcat_nil(~C: Data, ~r: R.CRing<C>, +m: Nat, +n: Nat, M: X.mx.Mat(C, m, n)) -> {bk.hcat(~C, m, 0n, n, X.mx.mz(~C, ~r, m, 0n), M) == M : X.mx.Mat(C, m, n)}:
  match m:
    case 0n:
      match M:
        case V.VNil{}:
          {==}
    case 1n+p:
      match M:
        case V.VCon{+t, +Ts}:
          V.v.cons_eq(V.Vec(C, n), p, t, t, bk.hcat(~C, p, 0n, n, X.mx.mz(~C, ~r, p, 0n), Ts), Ts, {==}, bk.hcat_nil(~C, ~r, p, n, Ts))

# I = [[I, 0], [0, I]]: Agda's pp-I, pq-I, qp-I, qq-I at once
def bk.id_block(~C: Data, ~r: R.CRing<C>, +a: Nat, +b: Nat) -> {X.mx.id(~C, ~r, Nat.add(a, b)) == bk.block(~C, a, b, X.mx.id(~C, ~r, a), X.mx.mz(~C, ~r, a, b), X.mx.mz(~C, ~r, b, a), X.mx.id(~C, ~r, b)) : X.mx.Mat(C, Nat.add(a, b), Nat.add(a, b))}:
  match a:
    case 0n:
      Equal.sym(X.mx.Mat(C, b, b), bk.hcat(~C, b, 0n, b, X.mx.mz(~C, ~r, b, 0n), X.mx.id(~C, ~r, b)), X.mx.id(~C, ~r, b), bk.hcat_nil(~C, ~r, b, b, X.mx.id(~C, ~r, b)))
    case 1n+p:
      +n = Nat.add(p, b)
      +Ip = X.mx.id(~C, ~r, p)
      +Ib = X.mx.id(~C, ~r, b)
      +Zpb = X.mx.mz(~C, ~r, p, b)
      +Zbp = X.mx.mz(~C, ~r, b, p)
      +top = bk.hcat(~C, p, p, b, Ip, Zpb)
      +bot = bk.hcat(~C, b, p, b, Zbp, Ib)
      +top1 = bk.hcat(~C, p, 1n+p, b, X.mx.pad(~C, ~r, p, p, Ip), Zpb)
      +bot1 = bk.hcat(~C, b, 1n+p, b, X.mx.mz(~C, ~r, b, 1n+p), Ib)
      V.v.cons_eq(V.Vec(C, 1n+n), n, V.VCon{R.cr.one(~C, ~r), X.mx.zv(~C, ~r, n)}, V.VCon{R.cr.one(~C, ~r), V.v.app(~C, p, b, X.mx.zv(~C, ~r, p), X.mx.zv(~C, ~r, b))},
        X.mx.pad(~C, ~r, n, n, X.mx.id(~C, ~r, n)), bk.vcat(~C, p, b, 1n+n, top1, bot1),
        V.v.cons_eq(C, n, R.cr.one(~C, ~r), R.cr.one(~C, ~r), X.mx.zv(~C, ~r, n), V.v.app(~C, p, b, X.mx.zv(~C, ~r, p), X.mx.zv(~C, ~r, b)), {==}, V.v.rep_app(~C, p, b, R.cr.zero(~C, ~r))),
        Equal.trans(X.mx.Mat(C, n, 1n+n), X.mx.pad(~C, ~r, n, n, X.mx.id(~C, ~r, n)), X.mx.pad(~C, ~r, n, n, bk.vcat(~C, p, b, n, top, bot)), bk.vcat(~C, p, b, 1n+n, top1, bot1),
          Equal.cong(X.mx.Mat(C, n, n), X.mx.Mat(C, n, 1n+n), y => X.mx.pad(~C, ~r, n, n, y), X.mx.id(~C, ~r, n), bk.vcat(~C, p, b, n, top, bot), bk.id_block(~C, ~r, p, b)),
          Equal.trans(X.mx.Mat(C, n, 1n+n), X.mx.pad(~C, ~r, n, n, bk.vcat(~C, p, b, n, top, bot)), bk.vcat(~C, p, b, 1n+n, X.mx.pad(~C, ~r, p, n, top), X.mx.pad(~C, ~r, b, n, bot)), bk.vcat(~C, p, b, 1n+n, top1, bot1),
            bk.pad_vcat(~C, ~r, p, b, n, top, bot),
            bk.vcat_cong(~C, p, b, 1n+n, X.mx.pad(~C, ~r, p, n, top), top1, X.mx.pad(~C, ~r, b, n, bot), bot1,
              bk.pad_hcat(~C, ~r, p, p, b, Ip, Zpb),
              Equal.trans(X.mx.Mat(C, b, 1n+n), X.mx.pad(~C, ~r, b, n, bot), bk.hcat(~C, b, 1n+p, b, X.mx.pad(~C, ~r, b, p, Zbp), Ib), bot1,
                bk.pad_hcat(~C, ~r, b, p, b, Zbp, Ib),
                Equal.cong(X.mx.Mat(C, b, 1n+p), X.mx.Mat(C, b, 1n+n), y => bk.hcat(~C, b, 1n+p, b, y, Ib), X.mx.pad(~C, ~r, b, p, Zbp), X.mx.mz(~C, ~r, b, 1n+p), bk.pad_mz(~C, ~r, b, p)))))))

# Agda's pp-I, pq-I, qp-I, qq-I
def bk.pp_id(~C: Data, ~r: R.CRing<C>, +a: Nat, +b: Nat) -> {bk.pp(~C, a, b, X.mx.id(~C, ~r, Nat.add(a, b))) == X.mx.id(~C, ~r, a) : X.mx.Mat(C, a, a)}:
  +n = Nat.add(a, b)
  +BI = bk.block(~C, a, b, X.mx.id(~C, ~r, a), X.mx.mz(~C, ~r, a, b), X.mx.mz(~C, ~r, b, a), X.mx.id(~C, ~r, b))
  Equal.trans(X.mx.Mat(C, a, a), bk.pp(~C, a, b, X.mx.id(~C, ~r, n)), bk.pp(~C, a, b, BI), X.mx.id(~C, ~r, a),
    Equal.cong(X.mx.Mat(C, n, n), X.mx.Mat(C, a, a), y => bk.pp(~C, a, b, y), X.mx.id(~C, ~r, n), BI, bk.id_block(~C, ~r, a, b)),
    bk.pp_block(~C, a, b, X.mx.id(~C, ~r, a), X.mx.mz(~C, ~r, a, b), X.mx.mz(~C, ~r, b, a), X.mx.id(~C, ~r, b)))

def bk.pq_id(~C: Data, ~r: R.CRing<C>, +a: Nat, +b: Nat) -> {bk.pq(~C, a, b, X.mx.id(~C, ~r, Nat.add(a, b))) == X.mx.mz(~C, ~r, a, b) : X.mx.Mat(C, a, b)}:
  +n = Nat.add(a, b)
  +BI = bk.block(~C, a, b, X.mx.id(~C, ~r, a), X.mx.mz(~C, ~r, a, b), X.mx.mz(~C, ~r, b, a), X.mx.id(~C, ~r, b))
  Equal.trans(X.mx.Mat(C, a, b), bk.pq(~C, a, b, X.mx.id(~C, ~r, n)), bk.pq(~C, a, b, BI), X.mx.mz(~C, ~r, a, b),
    Equal.cong(X.mx.Mat(C, n, n), X.mx.Mat(C, a, b), y => bk.pq(~C, a, b, y), X.mx.id(~C, ~r, n), BI, bk.id_block(~C, ~r, a, b)),
    bk.pq_block(~C, a, b, X.mx.id(~C, ~r, a), X.mx.mz(~C, ~r, a, b), X.mx.mz(~C, ~r, b, a), X.mx.id(~C, ~r, b)))

def bk.qp_id(~C: Data, ~r: R.CRing<C>, +a: Nat, +b: Nat) -> {bk.qp(~C, a, b, X.mx.id(~C, ~r, Nat.add(a, b))) == X.mx.mz(~C, ~r, b, a) : X.mx.Mat(C, b, a)}:
  +n = Nat.add(a, b)
  +BI = bk.block(~C, a, b, X.mx.id(~C, ~r, a), X.mx.mz(~C, ~r, a, b), X.mx.mz(~C, ~r, b, a), X.mx.id(~C, ~r, b))
  Equal.trans(X.mx.Mat(C, b, a), bk.qp(~C, a, b, X.mx.id(~C, ~r, n)), bk.qp(~C, a, b, BI), X.mx.mz(~C, ~r, b, a),
    Equal.cong(X.mx.Mat(C, n, n), X.mx.Mat(C, b, a), y => bk.qp(~C, a, b, y), X.mx.id(~C, ~r, n), BI, bk.id_block(~C, ~r, a, b)),
    bk.qp_block(~C, a, b, X.mx.id(~C, ~r, a), X.mx.mz(~C, ~r, a, b), X.mx.mz(~C, ~r, b, a), X.mx.id(~C, ~r, b)))

def bk.qq_id(~C: Data, ~r: R.CRing<C>, +a: Nat, +b: Nat) -> {bk.qq(~C, a, b, X.mx.id(~C, ~r, Nat.add(a, b))) == X.mx.id(~C, ~r, b) : X.mx.Mat(C, b, b)}:
  +n = Nat.add(a, b)
  +BI = bk.block(~C, a, b, X.mx.id(~C, ~r, a), X.mx.mz(~C, ~r, a, b), X.mx.mz(~C, ~r, b, a), X.mx.id(~C, ~r, b))
  Equal.trans(X.mx.Mat(C, b, b), bk.qq(~C, a, b, X.mx.id(~C, ~r, n)), bk.qq(~C, a, b, BI), X.mx.id(~C, ~r, b),
    Equal.cong(X.mx.Mat(C, n, n), X.mx.Mat(C, b, b), y => bk.qq(~C, a, b, y), X.mx.id(~C, ~r, n), BI, bk.id_block(~C, ~r, a, b)),
    bk.qq_block(~C, a, b, X.mx.id(~C, ~r, a), X.mx.mz(~C, ~r, a, b), X.mx.mz(~C, ~r, b, a), X.mx.id(~C, ~r, b)))

# ---- the matrix algebra the Schur proof leans on

# P (- (Q G)) = - ((P Q) G)
def bk.mul_neg_assoc(~C: Data, ~r: R.CRing<C>, +m: Nat, +n: Nat, +q: Nat, +o: Nat, +P: X.mx.Mat(C, m, n), +Q: X.mx.Mat(C, n, q), +G: X.mx.Mat(C, q, o)) -> {X.mx.mmul(~C, ~r, m, n, o, P, X.mx.mneg(~C, ~r, n, o, X.mx.mmul(~C, ~r, n, q, o, Q, G))) == X.mx.mneg(~C, ~r, m, o, X.mx.mmul(~C, ~r, m, q, o, X.mx.mmul(~C, ~r, m, n, q, P, Q), G)) : X.mx.Mat(C, m, o)}:
  +QG = X.mx.mmul(~C, ~r, n, q, o, Q, G)
  +P_QG = X.mx.mmul(~C, ~r, m, n, o, P, QG)
  +PQ_G = X.mx.mmul(~C, ~r, m, q, o, X.mx.mmul(~C, ~r, m, n, q, P, Q), G)
  Equal.trans(X.mx.Mat(C, m, o), X.mx.mmul(~C, ~r, m, n, o, P, X.mx.mneg(~C, ~r, n, o, QG)), X.mx.mneg(~C, ~r, m, o, P_QG), X.mx.mneg(~C, ~r, m, o, PQ_G),
    X.mx.mmul_negr(~C, ~r, m, n, o, P, QG),
    Equal.cong(X.mx.Mat(C, m, o), X.mx.Mat(C, m, o), y => X.mx.mneg(~C, ~r, m, o, y), P_QG, PQ_G, Equal.sym(X.mx.Mat(C, m, o), PQ_G, P_QG, X.mx.mmul_assoc(~C, ~r, m, n, q, o, P, Q, G))))

# P ((Q G) K) = ((P Q) G) K
def bk.assoc3(~C: Data, ~r: R.CRing<C>, +m: Nat, +n: Nat, +q: Nat, +s: Nat, +o: Nat, +P: X.mx.Mat(C, m, n), +Q: X.mx.Mat(C, n, q), +G: X.mx.Mat(C, q, s), +K: X.mx.Mat(C, s, o)) -> {X.mx.mmul(~C, ~r, m, n, o, P, X.mx.mmul(~C, ~r, n, s, o, X.mx.mmul(~C, ~r, n, q, s, Q, G), K)) == X.mx.mmul(~C, ~r, m, s, o, X.mx.mmul(~C, ~r, m, q, s, X.mx.mmul(~C, ~r, m, n, q, P, Q), G), K) : X.mx.Mat(C, m, o)}:
  +QG = X.mx.mmul(~C, ~r, n, q, s, Q, G)
  +P_QG = X.mx.mmul(~C, ~r, m, n, s, P, QG)
  +PQ_G = X.mx.mmul(~C, ~r, m, q, s, X.mx.mmul(~C, ~r, m, n, q, P, Q), G)
  Equal.trans(X.mx.Mat(C, m, o), X.mx.mmul(~C, ~r, m, n, o, P, X.mx.mmul(~C, ~r, n, s, o, QG, K)), X.mx.mmul(~C, ~r, m, s, o, P_QG, K), X.mx.mmul(~C, ~r, m, s, o, PQ_G, K),
    Equal.sym(X.mx.Mat(C, m, o), X.mx.mmul(~C, ~r, m, s, o, P_QG, K), X.mx.mmul(~C, ~r, m, n, o, P, X.mx.mmul(~C, ~r, n, s, o, QG, K)), X.mx.mmul_assoc(~C, ~r, m, n, s, o, P, QG, K)),
    Equal.cong(X.mx.Mat(C, m, s), X.mx.Mat(C, m, o), y => X.mx.mmul(~C, ~r, m, s, o, y, K), P_QG, PQ_G, Equal.sym(X.mx.Mat(C, m, s), PQ_G, P_QG, X.mx.mmul_assoc(~C, ~r, m, n, q, s, P, Q, G))))

# D (D' G) = G when D D' = I
def bk.cancel_l(~C: Data, ~r: R.CRing<C>, +n: Nat, +o: Nat, +D: X.mx.Mat(C, n, n), +Dp: X.mx.Mat(C, n, n), +G: X.mx.Mat(C, n, o), dd: {X.mx.mmul(~C, ~r, n, n, n, D, Dp) == X.mx.id(~C, ~r, n) : X.mx.Mat(C, n, n)}) -> {X.mx.mmul(~C, ~r, n, n, o, D, X.mx.mmul(~C, ~r, n, n, o, Dp, G)) == G : X.mx.Mat(C, n, o)}:
  +DDp = X.mx.mmul(~C, ~r, n, n, n, D, Dp)
  Equal.trans(X.mx.Mat(C, n, o), X.mx.mmul(~C, ~r, n, n, o, D, X.mx.mmul(~C, ~r, n, n, o, Dp, G)), X.mx.mmul(~C, ~r, n, n, o, DDp, G), G,
    Equal.sym(X.mx.Mat(C, n, o), X.mx.mmul(~C, ~r, n, n, o, DDp, G), X.mx.mmul(~C, ~r, n, n, o, D, X.mx.mmul(~C, ~r, n, n, o, Dp, G)), X.mx.mmul_assoc(~C, ~r, n, n, n, o, D, Dp, G)),
    Equal.trans(X.mx.Mat(C, n, o), X.mx.mmul(~C, ~r, n, n, o, DDp, G), X.mx.mmul(~C, ~r, n, n, o, X.mx.id(~C, ~r, n), G), G,
      Equal.cong(X.mx.Mat(C, n, n), X.mx.Mat(C, n, o), y => X.mx.mmul(~C, ~r, n, n, o, y, G), DDp, X.mx.id(~C, ~r, n), dd),
      X.mx.mmul_idl(~C, ~r, n, o, G)))

# (P + - Q) + Q = P
def bk.sub_add(~C: Data, ~r: R.CRing<C>, +m: Nat, +n: Nat, +P: X.mx.Mat(C, m, n), +Q: X.mx.Mat(C, m, n)) -> {X.mx.madd(~C, ~r, m, n, X.mx.madd(~C, ~r, m, n, P, X.mx.mneg(~C, ~r, m, n, Q)), Q) == P : X.mx.Mat(C, m, n)}:
  +nQ = X.mx.mneg(~C, ~r, m, n, Q)
  Equal.trans(X.mx.Mat(C, m, n), X.mx.madd(~C, ~r, m, n, X.mx.madd(~C, ~r, m, n, P, nQ), Q), X.mx.madd(~C, ~r, m, n, P, X.mx.madd(~C, ~r, m, n, nQ, Q)), P,
    X.mx.madd_assoc(~C, ~r, m, n, P, nQ, Q),
    Equal.trans(X.mx.Mat(C, m, n), X.mx.madd(~C, ~r, m, n, P, X.mx.madd(~C, ~r, m, n, nQ, Q)), X.mx.madd(~C, ~r, m, n, P, X.mx.mz(~C, ~r, m, n)), P,
      Equal.cong(X.mx.Mat(C, m, n), X.mx.Mat(C, m, n), y => X.mx.madd(~C, ~r, m, n, P, y), X.mx.madd(~C, ~r, m, n, nQ, Q), X.mx.mz(~C, ~r, m, n), X.mx.mneg_invl(~C, ~r, m, n, Q)),
      X.mx.madd_idr(~C, ~r, m, n, P)))

# P + - Q = W makes - P + (W + Q) = 0
def bk.neg_cancel(~C: Data, ~r: R.CRing<C>, +m: Nat, +n: Nat, +P: X.mx.Mat(C, m, n), +Q: X.mx.Mat(C, m, n), +W: X.mx.Mat(C, m, n), e: {X.mx.madd(~C, ~r, m, n, P, X.mx.mneg(~C, ~r, m, n, Q)) == W : X.mx.Mat(C, m, n)}) -> {X.mx.madd(~C, ~r, m, n, X.mx.mneg(~C, ~r, m, n, P), X.mx.madd(~C, ~r, m, n, W, Q)) == X.mx.mz(~C, ~r, m, n) : X.mx.Mat(C, m, n)}:
  +nP = X.mx.mneg(~C, ~r, m, n, P)
  +PQ = X.mx.madd(~C, ~r, m, n, P, X.mx.mneg(~C, ~r, m, n, Q))
  Equal.trans(X.mx.Mat(C, m, n), X.mx.madd(~C, ~r, m, n, nP, X.mx.madd(~C, ~r, m, n, W, Q)), X.mx.madd(~C, ~r, m, n, nP, P), X.mx.mz(~C, ~r, m, n),
    Equal.cong(X.mx.Mat(C, m, n), X.mx.Mat(C, m, n), y => X.mx.madd(~C, ~r, m, n, nP, y), X.mx.madd(~C, ~r, m, n, W, Q), P,
      Equal.trans(X.mx.Mat(C, m, n), X.mx.madd(~C, ~r, m, n, W, Q), X.mx.madd(~C, ~r, m, n, PQ, Q), P,
        Equal.cong(X.mx.Mat(C, m, n), X.mx.Mat(C, m, n), y => X.mx.madd(~C, ~r, m, n, y, Q), W, PQ, Equal.sym(X.mx.Mat(C, m, n), PQ, W, e)),
        bk.sub_add(~C, ~r, m, n, P, Q))),
    X.mx.mneg_invl(~C, ~r, m, n, P))

# - W + (P + W) = P
def bk.neg_cancel_l(~C: Data, ~r: R.CRing<C>, +m: Nat, +n: Nat, +P: X.mx.Mat(C, m, n), +W: X.mx.Mat(C, m, n)) -> {X.mx.madd(~C, ~r, m, n, X.mx.mneg(~C, ~r, m, n, W), X.mx.madd(~C, ~r, m, n, P, W)) == P : X.mx.Mat(C, m, n)}:
  +nW = X.mx.mneg(~C, ~r, m, n, W)
  Equal.trans(X.mx.Mat(C, m, n), X.mx.madd(~C, ~r, m, n, nW, X.mx.madd(~C, ~r, m, n, P, W)), X.mx.madd(~C, ~r, m, n, nW, X.mx.madd(~C, ~r, m, n, W, P)), P,
    Equal.cong(X.mx.Mat(C, m, n), X.mx.Mat(C, m, n), y => X.mx.madd(~C, ~r, m, n, nW, y), X.mx.madd(~C, ~r, m, n, P, W), X.mx.madd(~C, ~r, m, n, W, P), X.mx.madd_comm(~C, ~r, m, n, P, W)),
    Equal.trans(X.mx.Mat(C, m, n), X.mx.madd(~C, ~r, m, n, nW, X.mx.madd(~C, ~r, m, n, W, P)), X.mx.madd(~C, ~r, m, n, X.mx.madd(~C, ~r, m, n, nW, W), P), P,
      Equal.sym(X.mx.Mat(C, m, n), X.mx.madd(~C, ~r, m, n, X.mx.madd(~C, ~r, m, n, nW, W), P), X.mx.madd(~C, ~r, m, n, nW, X.mx.madd(~C, ~r, m, n, W, P)), X.mx.madd_assoc(~C, ~r, m, n, nW, W, P)),
      Equal.trans(X.mx.Mat(C, m, n), X.mx.madd(~C, ~r, m, n, X.mx.madd(~C, ~r, m, n, nW, W), P), X.mx.madd(~C, ~r, m, n, X.mx.mz(~C, ~r, m, n), P), P,
        Equal.cong(X.mx.Mat(C, m, n), X.mx.Mat(C, m, n), y => X.mx.madd(~C, ~r, m, n, y, P), X.mx.madd(~C, ~r, m, n, nW, W), X.mx.mz(~C, ~r, m, n), X.mx.mneg_invl(~C, ~r, m, n, W)),
        X.mx.madd_idl(~C, ~r, m, n, P))))

# P K + - (Q K) = (P + - Q) K
def bk.distr_neg(~C: Data, ~r: R.CRing<C>, +m: Nat, +n: Nat, +o: Nat, +P: X.mx.Mat(C, m, n), +Q: X.mx.Mat(C, m, n), +K: X.mx.Mat(C, n, o)) -> {X.mx.madd(~C, ~r, m, o, X.mx.mmul(~C, ~r, m, n, o, P, K), X.mx.mneg(~C, ~r, m, o, X.mx.mmul(~C, ~r, m, n, o, Q, K))) == X.mx.mmul(~C, ~r, m, n, o, X.mx.madd(~C, ~r, m, n, P, X.mx.mneg(~C, ~r, m, n, Q)), K) : X.mx.Mat(C, m, o)}:
  +PK = X.mx.mmul(~C, ~r, m, n, o, P, K)
  +nQ = X.mx.mneg(~C, ~r, m, n, Q)
  +nQK = X.mx.mneg(~C, ~r, m, o, X.mx.mmul(~C, ~r, m, n, o, Q, K))
  Equal.trans(X.mx.Mat(C, m, o), X.mx.madd(~C, ~r, m, o, PK, nQK), X.mx.madd(~C, ~r, m, o, PK, X.mx.mmul(~C, ~r, m, n, o, nQ, K)), X.mx.mmul(~C, ~r, m, n, o, X.mx.madd(~C, ~r, m, n, P, nQ), K),
    Equal.cong(X.mx.Mat(C, m, o), X.mx.Mat(C, m, o), y => X.mx.madd(~C, ~r, m, o, PK, y), nQK, X.mx.mmul(~C, ~r, m, n, o, nQ, K), Equal.sym(X.mx.Mat(C, m, o), X.mx.mmul(~C, ~r, m, n, o, nQ, K), nQK, X.mx.mmul_negl(~C, ~r, m, n, o, Q, K))),
    Equal.sym(X.mx.Mat(C, m, o), X.mx.mmul(~C, ~r, m, n, o, X.mx.madd(~C, ~r, m, n, P, nQ), K), X.mx.madd(~C, ~r, m, o, PK, X.mx.mmul(~C, ~r, m, n, o, nQ, K)), X.mx.mmul_distr(~C, ~r, m, n, o, P, nQ, K)))

# (P - Q) - (Q - Q) = P - Q
def bk.sub_sub_self(~C: Data, ~r: R.CRing<C>, +m: Nat, +n: Nat, +P: X.mx.Mat(C, m, n), +Q: X.mx.Mat(C, m, n)) -> {X.mx.madd(~C, ~r, m, n, X.mx.madd(~C, ~r, m, n, P, X.mx.mneg(~C, ~r, m, n, Q)), X.mx.mneg(~C, ~r, m, n, X.mx.madd(~C, ~r, m, n, Q, X.mx.mneg(~C, ~r, m, n, Q)))) == X.mx.madd(~C, ~r, m, n, P, X.mx.mneg(~C, ~r, m, n, Q)) : X.mx.Mat(C, m, n)}:
  +PQ = X.mx.madd(~C, ~r, m, n, P, X.mx.mneg(~C, ~r, m, n, Q))
  +QQ = X.mx.madd(~C, ~r, m, n, Q, X.mx.mneg(~C, ~r, m, n, Q))
  +Z = X.mx.mz(~C, ~r, m, n)
  Equal.trans(X.mx.Mat(C, m, n), X.mx.madd(~C, ~r, m, n, PQ, X.mx.mneg(~C, ~r, m, n, QQ)), X.mx.madd(~C, ~r, m, n, PQ, Z), PQ,
    Equal.cong(X.mx.Mat(C, m, n), X.mx.Mat(C, m, n), y => X.mx.madd(~C, ~r, m, n, PQ, y), X.mx.mneg(~C, ~r, m, n, QQ), Z,
      Equal.trans(X.mx.Mat(C, m, n), X.mx.mneg(~C, ~r, m, n, QQ), X.mx.mneg(~C, ~r, m, n, Z), Z,
        bk.mneg_cong(~C, ~r, m, n, QQ, Z, X.mx.mneg_invr(~C, ~r, m, n, Q)),
        X.mx.mneg_mz(~C, ~r, m, n))),
    X.mx.madd_idr(~C, ~r, m, n, PQ))

# ---- the Schur complement

# The blocks of Agda's schurInverse, from B, Cm, D' (D's inverse) and S'
# (the Schur complement's): [[S', - (S' B D')], [- (D' Cm S'), D' + (D' Cm) S' (B D')]]
def bk.s_pq(~C: Data, ~r: R.CRing<C>, +a: Nat, +b: Nat, +B: X.mx.Mat(C, a, b), +Dp: X.mx.Mat(C, b, b), +Sp: X.mx.Mat(C, a, a)) -> X.mx.Mat(C, a, b):
  X.mx.mneg(~C, ~r, a, b, X.mx.mmul(~C, ~r, a, a, b, Sp, X.mx.mmul(~C, ~r, a, b, b, B, Dp)))

def bk.s_qp(~C: Data, ~r: R.CRing<C>, +a: Nat, +b: Nat, +Cm: X.mx.Mat(C, b, a), +Dp: X.mx.Mat(C, b, b), +Sp: X.mx.Mat(C, a, a)) -> X.mx.Mat(C, b, a):
  X.mx.mneg(~C, ~r, b, a, X.mx.mmul(~C, ~r, b, a, a, X.mx.mmul(~C, ~r, b, b, a, Dp, Cm), Sp))

def bk.s_qq(~C: Data, ~r: R.CRing<C>, +a: Nat, +b: Nat, +B: X.mx.Mat(C, a, b), +Cm: X.mx.Mat(C, b, a), +Dp: X.mx.Mat(C, b, b), +Sp: X.mx.Mat(C, a, a)) -> X.mx.Mat(C, b, b):
  X.mx.madd(~C, ~r, b, b, Dp, X.mx.mmul(~C, ~r, b, a, b, X.mx.mmul(~C, ~r, b, a, a, X.mx.mmul(~C, ~r, b, b, a, Dp, Cm), Sp), X.mx.mmul(~C, ~r, a, b, b, B, Dp)))

def bk.sinv_block(~C: Data, ~r: R.CRing<C>, +a: Nat, +b: Nat, +B: X.mx.Mat(C, a, b), +Cm: X.mx.Mat(C, b, a), +Dp: X.mx.Mat(C, b, b), +Sp: X.mx.Mat(C, a, a)) -> X.mx.Mat(C, Nat.add(a, b), Nat.add(a, b)):
  bk.block(~C, a, b, Sp, bk.s_pq(~C, ~r, a, b, B, Dp, Sp), bk.s_qp(~C, ~r, a, b, Cm, Dp, Sp), bk.s_qq(~C, ~r, a, b, B, Cm, Dp, Sp))

# Agda's ppPart: A S' + B (- (D' Cm S')) = I, from (A - B D' Cm) S' = I
def bk.part_pp(~C: Data, ~r: R.CRing<C>, +a: Nat, +b: Nat, +A: X.mx.Mat(C, a, a), +B: X.mx.Mat(C, a, b), +Cm: X.mx.Mat(C, b, a), +Dp: X.mx.Mat(C, b, b), +Sp: X.mx.Mat(C, a, a), ss: {X.mx.mmul(~C, ~r, a, a, a, X.mx.madd(~C, ~r, a, a, A, X.mx.mneg(~C, ~r, a, a, X.mx.mmul(~C, ~r, a, b, a, X.mx.mmul(~C, ~r, a, b, b, B, Dp), Cm))), Sp) == X.mx.id(~C, ~r, a) : X.mx.Mat(C, a, a)}) -> {X.mx.madd(~C, ~r, a, a, X.mx.mmul(~C, ~r, a, a, a, A, Sp), X.mx.mmul(~C, ~r, a, b, a, B, bk.s_qp(~C, ~r, a, b, Cm, Dp, Sp))) == X.mx.id(~C, ~r, a) : X.mx.Mat(C, a, a)}:
  +BD = X.mx.mmul(~C, ~r, a, b, b, B, Dp)
  +DC = X.mx.mmul(~C, ~r, b, b, a, Dp, Cm)
  +BDC = X.mx.mmul(~C, ~r, a, b, a, BD, Cm)
  +AS = X.mx.mmul(~C, ~r, a, a, a, A, Sp)
  +BY = X.mx.mmul(~C, ~r, a, b, a, B, X.mx.mneg(~C, ~r, b, a, X.mx.mmul(~C, ~r, b, a, a, DC, Sp)))
  +nBDCS = X.mx.mneg(~C, ~r, a, a, X.mx.mmul(~C, ~r, a, a, a, BDC, Sp))
  Equal.trans(X.mx.Mat(C, a, a), X.mx.madd(~C, ~r, a, a, AS, BY), X.mx.madd(~C, ~r, a, a, AS, nBDCS), X.mx.id(~C, ~r, a),
    Equal.cong(X.mx.Mat(C, a, a), X.mx.Mat(C, a, a), y => X.mx.madd(~C, ~r, a, a, AS, y), BY, nBDCS,
      Equal.trans(X.mx.Mat(C, a, a), BY, X.mx.mneg(~C, ~r, a, a, X.mx.mmul(~C, ~r, a, a, a, X.mx.mmul(~C, ~r, a, b, a, B, DC), Sp)), nBDCS,
        bk.mul_neg_assoc(~C, ~r, a, b, a, a, B, DC, Sp),
        Equal.cong(X.mx.Mat(C, a, a), X.mx.Mat(C, a, a), y => X.mx.mneg(~C, ~r, a, a, X.mx.mmul(~C, ~r, a, a, a, y, Sp)), X.mx.mmul(~C, ~r, a, b, a, B, DC), BDC,
          Equal.sym(X.mx.Mat(C, a, a), BDC, X.mx.mmul(~C, ~r, a, b, a, B, DC), X.mx.mmul_assoc(~C, ~r, a, b, b, a, B, Dp, Cm))))),
    Equal.trans(X.mx.Mat(C, a, a), X.mx.madd(~C, ~r, a, a, AS, nBDCS), X.mx.mmul(~C, ~r, a, a, a, X.mx.madd(~C, ~r, a, a, A, X.mx.mneg(~C, ~r, a, a, BDC)), Sp), X.mx.id(~C, ~r, a),
      bk.distr_neg(~C, ~r, a, a, a, A, BDC, Sp),
      ss))

# Agda's qpPart: Cm S' + D (- (D' Cm S')) = 0, from D D' = I
def bk.part_qp(~C: Data, ~r: R.CRing<C>, +a: Nat, +b: Nat, +Cm: X.mx.Mat(C, b, a), +D: X.mx.Mat(C, b, b), +Dp: X.mx.Mat(C, b, b), +Sp: X.mx.Mat(C, a, a), dd: {X.mx.mmul(~C, ~r, b, b, b, D, Dp) == X.mx.id(~C, ~r, b) : X.mx.Mat(C, b, b)}) -> {X.mx.madd(~C, ~r, b, a, X.mx.mmul(~C, ~r, b, a, a, Cm, Sp), X.mx.mmul(~C, ~r, b, b, a, D, bk.s_qp(~C, ~r, a, b, Cm, Dp, Sp))) == X.mx.mz(~C, ~r, b, a) : X.mx.Mat(C, b, a)}:
  +DC = X.mx.mmul(~C, ~r, b, b, a, Dp, Cm)
  +CS = X.mx.mmul(~C, ~r, b, a, a, Cm, Sp)
  +DY = X.mx.mmul(~C, ~r, b, b, a, D, X.mx.mneg(~C, ~r, b, a, X.mx.mmul(~C, ~r, b, a, a, DC, Sp)))
  Equal.trans(X.mx.Mat(C, b, a), X.mx.madd(~C, ~r, b, a, CS, DY), X.mx.madd(~C, ~r, b, a, CS, X.mx.mneg(~C, ~r, b, a, CS)), X.mx.mz(~C, ~r, b, a),
    Equal.cong(X.mx.Mat(C, b, a), X.mx.Mat(C, b, a), y => X.mx.madd(~C, ~r, b, a, CS, y), DY, X.mx.mneg(~C, ~r, b, a, CS),
      Equal.trans(X.mx.Mat(C, b, a), DY, X.mx.mneg(~C, ~r, b, a, X.mx.mmul(~C, ~r, b, a, a, X.mx.mmul(~C, ~r, b, b, a, D, DC), Sp)), X.mx.mneg(~C, ~r, b, a, CS),
        bk.mul_neg_assoc(~C, ~r, b, b, a, a, D, DC, Sp),
        Equal.cong(X.mx.Mat(C, b, a), X.mx.Mat(C, b, a), y => X.mx.mneg(~C, ~r, b, a, X.mx.mmul(~C, ~r, b, a, a, y, Sp)), X.mx.mmul(~C, ~r, b, b, a, D, DC), Cm, bk.cancel_l(~C, ~r, b, a, D, Dp, Cm, dd)))),
    X.mx.mneg_invr(~C, ~r, b, a, CS))

# Agda's pqPart: A (- (S' B D')) + B (D' + (D' Cm) S' (B D')) = 0
def bk.part_pq(~C: Data, ~r: R.CRing<C>, +a: Nat, +b: Nat, +A: X.mx.Mat(C, a, a), +B: X.mx.Mat(C, a, b), +Cm: X.mx.Mat(C, b, a), +Dp: X.mx.Mat(C, b, b), +Sp: X.mx.Mat(C, a, a), ss: {X.mx.mmul(~C, ~r, a, a, a, X.mx.madd(~C, ~r, a, a, A, X.mx.mneg(~C, ~r, a, a, X.mx.mmul(~C, ~r, a, b, a, X.mx.mmul(~C, ~r, a, b, b, B, Dp), Cm))), Sp) == X.mx.id(~C, ~r, a) : X.mx.Mat(C, a, a)}) -> {X.mx.madd(~C, ~r, a, b, X.mx.mmul(~C, ~r, a, a, b, A, bk.s_pq(~C, ~r, a, b, B, Dp, Sp)), X.mx.mmul(~C, ~r, a, b, b, B, bk.s_qq(~C, ~r, a, b, B, Cm, Dp, Sp))) == X.mx.mz(~C, ~r, a, b) : X.mx.Mat(C, a, b)}:
  +BD = X.mx.mmul(~C, ~r, a, b, b, B, Dp)
  +DC = X.mx.mmul(~C, ~r, b, b, a, Dp, Cm)
  +BDC = X.mx.mmul(~C, ~r, a, b, a, BD, Cm)
  +AS = X.mx.mmul(~C, ~r, a, a, a, A, Sp)
  +BDCS = X.mx.mmul(~C, ~r, a, a, a, BDC, Sp)
  +U = X.mx.mmul(~C, ~r, a, a, b, AS, BD)
  +W = X.mx.mmul(~C, ~r, a, a, b, BDCS, BD)
  +DCSB = X.mx.mmul(~C, ~r, b, a, b, X.mx.mmul(~C, ~r, b, a, a, DC, Sp), BD)
  +AX = X.mx.mmul(~C, ~r, a, a, b, A, X.mx.mneg(~C, ~r, a, b, X.mx.mmul(~C, ~r, a, a, b, Sp, BD)))
  +BZ = X.mx.mmul(~C, ~r, a, b, b, B, X.mx.madd(~C, ~r, b, b, Dp, DCSB))
  +AS_BDCS = X.mx.madd(~C, ~r, a, a, AS, X.mx.mneg(~C, ~r, a, a, BDCS))
  Equal.trans(X.mx.Mat(C, a, b), X.mx.madd(~C, ~r, a, b, AX, BZ), X.mx.madd(~C, ~r, a, b, X.mx.mneg(~C, ~r, a, b, U), X.mx.madd(~C, ~r, a, b, BD, W)), X.mx.mz(~C, ~r, a, b),
    bk.madd_cong(~C, ~r, a, b, AX, X.mx.mneg(~C, ~r, a, b, U), BZ, X.mx.madd(~C, ~r, a, b, BD, W),
      bk.mul_neg_assoc(~C, ~r, a, a, a, b, A, Sp, BD),
      Equal.trans(X.mx.Mat(C, a, b), BZ, X.mx.madd(~C, ~r, a, b, BD, X.mx.mmul(~C, ~r, a, b, b, B, DCSB)), X.mx.madd(~C, ~r, a, b, BD, W),
        X.mx.mmul_distl(~C, ~r, a, b, b, B, Dp, DCSB),
        Equal.cong(X.mx.Mat(C, a, b), X.mx.Mat(C, a, b), y => X.mx.madd(~C, ~r, a, b, BD, y), X.mx.mmul(~C, ~r, a, b, b, B, DCSB), W,
          Equal.trans(X.mx.Mat(C, a, b), X.mx.mmul(~C, ~r, a, b, b, B, DCSB), X.mx.mmul(~C, ~r, a, a, b, X.mx.mmul(~C, ~r, a, a, a, X.mx.mmul(~C, ~r, a, b, a, B, DC), Sp), BD), W,
            bk.assoc3(~C, ~r, a, b, a, a, b, B, DC, Sp, BD),
            Equal.cong(X.mx.Mat(C, a, a), X.mx.Mat(C, a, b), y => X.mx.mmul(~C, ~r, a, a, b, X.mx.mmul(~C, ~r, a, a, a, y, Sp), BD), X.mx.mmul(~C, ~r, a, b, a, B, DC), BDC,
              Equal.sym(X.mx.Mat(C, a, a), BDC, X.mx.mmul(~C, ~r, a, b, a, B, DC), X.mx.mmul_assoc(~C, ~r, a, b, b, a, B, Dp, Cm))))))),
    bk.neg_cancel(~C, ~r, a, b, U, W, BD,
      Equal.trans(X.mx.Mat(C, a, b), X.mx.madd(~C, ~r, a, b, U, X.mx.mneg(~C, ~r, a, b, W)), X.mx.mmul(~C, ~r, a, a, b, AS_BDCS, BD), BD,
        bk.distr_neg(~C, ~r, a, a, b, AS, BDCS, BD),
        Equal.trans(X.mx.Mat(C, a, b), X.mx.mmul(~C, ~r, a, a, b, AS_BDCS, BD), X.mx.mmul(~C, ~r, a, a, b, X.mx.id(~C, ~r, a), BD), BD,
          Equal.cong(X.mx.Mat(C, a, a), X.mx.Mat(C, a, b), y => X.mx.mmul(~C, ~r, a, a, b, y, BD), AS_BDCS, X.mx.id(~C, ~r, a),
            Equal.trans(X.mx.Mat(C, a, a), AS_BDCS, X.mx.mmul(~C, ~r, a, a, a, X.mx.madd(~C, ~r, a, a, A, X.mx.mneg(~C, ~r, a, a, BDC)), Sp), X.mx.id(~C, ~r, a),
              bk.distr_neg(~C, ~r, a, a, a, A, BDC, Sp),
              ss)),
          X.mx.mmul_idl(~C, ~r, a, b, BD)))))

# Agda's qqPart: Cm (- (S' B D')) + D (D' + (D' Cm) S' (B D')) = I
def bk.part_qq(~C: Data, ~r: R.CRing<C>, +a: Nat, +b: Nat, +B: X.mx.Mat(C, a, b), +Cm: X.mx.Mat(C, b, a), +D: X.mx.Mat(C, b, b), +Dp: X.mx.Mat(C, b, b), +Sp: X.mx.Mat(C, a, a), +dd: {X.mx.mmul(~C, ~r, b, b, b, D, Dp) == X.mx.id(~C, ~r, b) : X.mx.Mat(C, b, b)}) -> {X.mx.madd(~C, ~r, b, b, X.mx.mmul(~C, ~r, b, a, b, Cm, bk.s_pq(~C, ~r, a, b, B, Dp, Sp)), X.mx.mmul(~C, ~r, b, b, b, D, bk.s_qq(~C, ~r, a, b, B, Cm, Dp, Sp))) == X.mx.id(~C, ~r, b) : X.mx.Mat(C, b, b)}:
  +BD = X.mx.mmul(~C, ~r, a, b, b, B, Dp)
  +DC = X.mx.mmul(~C, ~r, b, b, a, Dp, Cm)
  +W = X.mx.mmul(~C, ~r, b, a, b, X.mx.mmul(~C, ~r, b, a, a, Cm, Sp), BD)
  +DCSB = X.mx.mmul(~C, ~r, b, a, b, X.mx.mmul(~C, ~r, b, a, a, DC, Sp), BD)
  +CX = X.mx.mmul(~C, ~r, b, a, b, Cm, X.mx.mneg(~C, ~r, a, b, X.mx.mmul(~C, ~r, a, a, b, Sp, BD)))
  +DZ = X.mx.mmul(~C, ~r, b, b, b, D, X.mx.madd(~C, ~r, b, b, Dp, DCSB))
  +Ib = X.mx.id(~C, ~r, b)
  Equal.trans(X.mx.Mat(C, b, b), X.mx.madd(~C, ~r, b, b, CX, DZ), X.mx.madd(~C, ~r, b, b, X.mx.mneg(~C, ~r, b, b, W), X.mx.madd(~C, ~r, b, b, Ib, W)), Ib,
    bk.madd_cong(~C, ~r, b, b, CX, X.mx.mneg(~C, ~r, b, b, W), DZ, X.mx.madd(~C, ~r, b, b, Ib, W),
      bk.mul_neg_assoc(~C, ~r, b, a, a, b, Cm, Sp, BD),
      Equal.trans(X.mx.Mat(C, b, b), DZ, X.mx.madd(~C, ~r, b, b, X.mx.mmul(~C, ~r, b, b, b, D, Dp), X.mx.mmul(~C, ~r, b, b, b, D, DCSB)), X.mx.madd(~C, ~r, b, b, Ib, W),
        X.mx.mmul_distl(~C, ~r, b, b, b, D, Dp, DCSB),
        bk.madd_cong(~C, ~r, b, b, X.mx.mmul(~C, ~r, b, b, b, D, Dp), Ib, X.mx.mmul(~C, ~r, b, b, b, D, DCSB), W,
          dd,
          Equal.trans(X.mx.Mat(C, b, b), X.mx.mmul(~C, ~r, b, b, b, D, DCSB), X.mx.mmul(~C, ~r, b, a, b, X.mx.mmul(~C, ~r, b, a, a, X.mx.mmul(~C, ~r, b, b, a, D, DC), Sp), BD), W,
            bk.assoc3(~C, ~r, b, b, a, a, b, D, DC, Sp, BD),
            Equal.cong(X.mx.Mat(C, b, a), X.mx.Mat(C, b, b), y => X.mx.mmul(~C, ~r, b, a, b, X.mx.mmul(~C, ~r, b, a, a, y, Sp), BD), X.mx.mmul(~C, ~r, b, b, a, D, DC), Cm, bk.cancel_l(~C, ~r, b, a, D, Dp, Cm, dd)))))),
    bk.neg_cancel_l(~C, ~r, b, b, Ib, W))

# Agda's schur-right-inverse, on the four blocks: if D D' = I and
# (A - B D' Cm) S' = I, then [[A, B], [Cm, D]] times the Schur inverse is I
def bk.schur_core(~C: Data, ~r: R.CRing<C>, +a: Nat, +b: Nat, +A: X.mx.Mat(C, a, a), +B: X.mx.Mat(C, a, b), +Cm: X.mx.Mat(C, b, a), +D: X.mx.Mat(C, b, b), +Dp: X.mx.Mat(C, b, b), +Sp: X.mx.Mat(C, a, a), +dd: {X.mx.mmul(~C, ~r, b, b, b, D, Dp) == X.mx.id(~C, ~r, b) : X.mx.Mat(C, b, b)}, +ss: {X.mx.mmul(~C, ~r, a, a, a, X.mx.madd(~C, ~r, a, a, A, X.mx.mneg(~C, ~r, a, a, X.mx.mmul(~C, ~r, a, b, a, X.mx.mmul(~C, ~r, a, b, b, B, Dp), Cm))), Sp) == X.mx.id(~C, ~r, a) : X.mx.Mat(C, a, a)}) -> {X.mx.mmul(~C, ~r, Nat.add(a, b), Nat.add(a, b), Nat.add(a, b), bk.block(~C, a, b, A, B, Cm, D), bk.sinv_block(~C, ~r, a, b, B, Cm, Dp, Sp)) == X.mx.id(~C, ~r, Nat.add(a, b)) : X.mx.Mat(C, Nat.add(a, b), Nat.add(a, b))}:
  +n = Nat.add(a, b)
  +X2 = bk.s_pq(~C, ~r, a, b, B, Dp, Sp)
  +Y2 = bk.s_qp(~C, ~r, a, b, Cm, Dp, Sp)
  +Z2 = bk.s_qq(~C, ~r, a, b, B, Cm, Dp, Sp)
  +P1 = X.mx.madd(~C, ~r, a, a, X.mx.mmul(~C, ~r, a, a, a, A, Sp), X.mx.mmul(~C, ~r, a, b, a, B, Y2))
  +P2 = X.mx.madd(~C, ~r, a, b, X.mx.mmul(~C, ~r, a, a, b, A, X2), X.mx.mmul(~C, ~r, a, b, b, B, Z2))
  +P3 = X.mx.madd(~C, ~r, b, a, X.mx.mmul(~C, ~r, b, a, a, Cm, Sp), X.mx.mmul(~C, ~r, b, b, a, D, Y2))
  +P4 = X.mx.madd(~C, ~r, b, b, X.mx.mmul(~C, ~r, b, a, b, Cm, X2), X.mx.mmul(~C, ~r, b, b, b, D, Z2))
  +BI = bk.block(~C, a, b, X.mx.id(~C, ~r, a), X.mx.mz(~C, ~r, a, b), X.mx.mz(~C, ~r, b, a), X.mx.id(~C, ~r, b))
  Equal.trans(X.mx.Mat(C, n, n), X.mx.mmul(~C, ~r, n, n, n, bk.block(~C, a, b, A, B, Cm, D), bk.block(~C, a, b, Sp, X2, Y2, Z2)), bk.block(~C, a, b, P1, P2, P3, P4), X.mx.id(~C, ~r, n),
    bk.block_mul(~C, ~r, a, b, A, B, Cm, D, Sp, X2, Y2, Z2),
    Equal.trans(X.mx.Mat(C, n, n), bk.block(~C, a, b, P1, P2, P3, P4), BI, X.mx.id(~C, ~r, n),
      bk.block_cong(~C, a, b, P1, X.mx.id(~C, ~r, a), P2, X.mx.mz(~C, ~r, a, b), P3, X.mx.mz(~C, ~r, b, a), P4, X.mx.id(~C, ~r, b),
        bk.part_pp(~C, ~r, a, b, A, B, Cm, Dp, Sp, ss), bk.part_pq(~C, ~r, a, b, A, B, Cm, Dp, Sp, ss),
        bk.part_qp(~C, ~r, a, b, Cm, D, Dp, Sp, dd), bk.part_qq(~C, ~r, a, b, B, Cm, D, Dp, Sp, dd)),
      Equal.sym(X.mx.Mat(C, n, n), X.mx.id(~C, ~r, n), BI, bk.id_block(~C, ~r, a, b))))

# Agda's schur M D⁻¹ = pp M -ᴹ pq M ·ᴹ inv D⁻¹ ·ᴹ qp M
def bk.schur(~C: Data, ~r: R.CRing<C>, +a: Nat, +b: Nat, +M: X.mx.Mat(C, Nat.add(a, b), Nat.add(a, b)), dinv: X.mx.Inverse(~C, ~r, b, bk.qq(~C, a, b, M))) -> X.mx.Mat(C, a, a):
  X.mx.msub(~C, ~r, a, a, bk.pp(~C, a, b, M), X.mx.mmul(~C, ~r, a, b, a, X.mx.mmul(~C, ~r, a, b, b, bk.pq(~C, a, b, M), X.mx.inv(~C, ~r, b, bk.qq(~C, a, b, M), dinv)), bk.qp(~C, a, b, M)))

# Agda's schurInverse M D⁻¹ S⁻¹
def bk.schur_inverse(~C: Data, ~r: R.CRing<C>, +a: Nat, +b: Nat, +M: X.mx.Mat(C, Nat.add(a, b), Nat.add(a, b)), +dinv: X.mx.Inverse(~C, ~r, b, bk.qq(~C, a, b, M)), sinv: X.mx.Inverse(~C, ~r, a, bk.schur(~C, ~r, a, b, M, dinv))) -> X.mx.Mat(C, Nat.add(a, b), Nat.add(a, b)):
  bk.sinv_block(~C, ~r, a, b, bk.pq(~C, a, b, M), bk.qp(~C, a, b, M), X.mx.inv(~C, ~r, b, bk.qq(~C, a, b, M), dinv), X.mx.inv(~C, ~r, a, bk.schur(~C, ~r, a, b, M, dinv), sinv))

# Agda's schur-right-inverse: M (schurInverse M D⁻¹ S⁻¹) = I
def bk.schur_right_inverse(~C: Data, ~r: R.CRing<C>, +a: Nat, +b: Nat, +M: X.mx.Mat(C, Nat.add(a, b), Nat.add(a, b)), +dinv: X.mx.Inverse(~C, ~r, b, bk.qq(~C, a, b, M)), +sinv: X.mx.Inverse(~C, ~r, a, bk.schur(~C, ~r, a, b, M, dinv))) -> {X.mx.mmul(~C, ~r, Nat.add(a, b), Nat.add(a, b), Nat.add(a, b), M, bk.schur_inverse(~C, ~r, a, b, M, dinv, sinv)) == X.mx.id(~C, ~r, Nat.add(a, b)) : X.mx.Mat(C, Nat.add(a, b), Nat.add(a, b))}:
  match dinv:
    case Tuple{+Dp, Tuple{+dd, _}}:
      match sinv:
        case Tuple{+Sp, Tuple{+ss, _}}:
          +n = Nat.add(a, b)
          +A = bk.pp(~C, a, b, M)
          +B = bk.pq(~C, a, b, M)
          +Cm = bk.qp(~C, a, b, M)
          +D = bk.qq(~C, a, b, M)
          +BDC = X.mx.mmul(~C, ~r, a, b, a, X.mx.mmul(~C, ~r, a, b, b, B, Dp), Cm)
          +BM = bk.block(~C, a, b, A, B, Cm, D)
          +N = bk.sinv_block(~C, ~r, a, b, B, Cm, Dp, Sp)
          Equal.trans(X.mx.Mat(C, n, n), X.mx.mmul(~C, ~r, n, n, n, M, N), X.mx.mmul(~C, ~r, n, n, n, BM, N), X.mx.id(~C, ~r, n),
            Equal.cong(X.mx.Mat(C, n, n), X.mx.Mat(C, n, n), y => X.mx.mmul(~C, ~r, n, n, n, y, N), M, BM, Equal.sym(X.mx.Mat(C, n, n), BM, M, bk.block_eta(~C, a, b, M))),
            bk.schur_core(~C, ~r, a, b, A, B, Cm, D, Dp, Sp, dd,
              Equal.trans(X.mx.Mat(C, a, a), X.mx.mmul(~C, ~r, a, a, a, X.mx.madd(~C, ~r, a, a, A, X.mx.mneg(~C, ~r, a, a, BDC)), Sp), X.mx.mmul(~C, ~r, a, a, a, X.mx.msub(~C, ~r, a, a, A, BDC), Sp), X.mx.id(~C, ~r, a),
                Equal.cong(X.mx.Mat(C, a, a), X.mx.Mat(C, a, a), y => X.mx.mmul(~C, ~r, a, a, a, y, Sp), X.mx.madd(~C, ~r, a, a, A, X.mx.mneg(~C, ~r, a, a, BDC)), X.mx.msub(~C, ~r, a, a, A, BDC),
                  Equal.sym(X.mx.Mat(C, a, a), X.mx.msub(~C, ~r, a, a, A, BDC), X.mx.madd(~C, ~r, a, a, A, X.mx.mneg(~C, ~r, a, a, BDC)), X.mx.msub_def(~C, ~r, a, a, A, BDC))),
                ss)))

# Agda's full≈schurInverse: when M has an inverse, it is schurInverse
def bk.full_schur(~C: Data, ~r: R.CRing<C>, +a: Nat, +b: Nat, +M: X.mx.Mat(C, Nat.add(a, b), Nat.add(a, b)), minv: X.mx.Inverse(~C, ~r, Nat.add(a, b), M), +dinv: X.mx.Inverse(~C, ~r, b, bk.qq(~C, a, b, M)), +sinv: X.mx.Inverse(~C, ~r, a, bk.schur(~C, ~r, a, b, M, dinv))) -> {X.mx.inv(~C, ~r, Nat.add(a, b), M, minv) == bk.schur_inverse(~C, ~r, a, b, M, dinv, sinv) : X.mx.Mat(C, Nat.add(a, b), Nat.add(a, b))}:
  match minv:
    case Tuple{+Mi, Tuple{_, left}}:
      X.mx.left_right_unique(~C, ~r, Nat.add(a, b), M, Mi, bk.schur_inverse(~C, ~r, a, b, M, dinv, sinv), left, bk.schur_right_inverse(~C, ~r, a, b, M, dinv, sinv))

# Agda's full-pp, Theorem 4.1 of Herrera-Gómez and Porter: the upper-left
# block of M⁻¹ is the inverse of the Schur complement
def bk.full_pp(~C: Data, ~r: R.CRing<C>, +a: Nat, +b: Nat, +M: X.mx.Mat(C, Nat.add(a, b), Nat.add(a, b)), +minv: X.mx.Inverse(~C, ~r, Nat.add(a, b), M), +dinv: X.mx.Inverse(~C, ~r, b, bk.qq(~C, a, b, M)), +sinv: X.mx.Inverse(~C, ~r, a, bk.schur(~C, ~r, a, b, M, dinv))) -> {bk.pp(~C, a, b, X.mx.inv(~C, ~r, Nat.add(a, b), M, minv)) == X.mx.inv(~C, ~r, a, bk.schur(~C, ~r, a, b, M, dinv), sinv) : X.mx.Mat(C, a, a)}:
  +n = Nat.add(a, b)
  +B = bk.pq(~C, a, b, M)
  +Cm = bk.qp(~C, a, b, M)
  +Dp = X.mx.inv(~C, ~r, b, bk.qq(~C, a, b, M), dinv)
  +Sp = X.mx.inv(~C, ~r, a, bk.schur(~C, ~r, a, b, M, dinv), sinv)
  +SI = bk.schur_inverse(~C, ~r, a, b, M, dinv, sinv)
  Equal.trans(X.mx.Mat(C, a, a), bk.pp(~C, a, b, X.mx.inv(~C, ~r, n, M, minv)), bk.pp(~C, a, b, SI), Sp,
    Equal.cong(X.mx.Mat(C, n, n), X.mx.Mat(C, a, a), y => bk.pp(~C, a, b, y), X.mx.inv(~C, ~r, n, M, minv), SI, bk.full_schur(~C, ~r, a, b, M, minv, dinv, sinv)),
    bk.pp_block(~C, a, b, Sp, bk.s_pq(~C, ~r, a, b, B, Dp, Sp), bk.s_qp(~C, ~r, a, b, Cm, Dp, Sp), bk.s_qq(~C, ~r, a, b, B, Cm, Dp, Sp)))

# Agda's full-qq: the lower-right block of M⁻¹ is D' + (D' qp M) S' (pq M D'),
# the regression covariance D' plus a correction
def bk.full_qq(~C: Data, ~r: R.CRing<C>, +a: Nat, +b: Nat, +M: X.mx.Mat(C, Nat.add(a, b), Nat.add(a, b)), +minv: X.mx.Inverse(~C, ~r, Nat.add(a, b), M), +dinv: X.mx.Inverse(~C, ~r, b, bk.qq(~C, a, b, M)), +sinv: X.mx.Inverse(~C, ~r, a, bk.schur(~C, ~r, a, b, M, dinv))) -> {bk.qq(~C, a, b, X.mx.inv(~C, ~r, Nat.add(a, b), M, minv)) == X.mx.madd(~C, ~r, b, b, X.mx.inv(~C, ~r, b, bk.qq(~C, a, b, M), dinv), X.mx.mmul(~C, ~r, b, a, b, X.mx.mmul(~C, ~r, b, a, a, X.mx.mmul(~C, ~r, b, b, a, X.mx.inv(~C, ~r, b, bk.qq(~C, a, b, M), dinv), bk.qp(~C, a, b, M)), X.mx.inv(~C, ~r, a, bk.schur(~C, ~r, a, b, M, dinv), sinv)), X.mx.mmul(~C, ~r, a, b, b, bk.pq(~C, a, b, M), X.mx.inv(~C, ~r, b, bk.qq(~C, a, b, M), dinv)))) : X.mx.Mat(C, b, b)}:
  +n = Nat.add(a, b)
  +B = bk.pq(~C, a, b, M)
  +Cm = bk.qp(~C, a, b, M)
  +Dp = X.mx.inv(~C, ~r, b, bk.qq(~C, a, b, M), dinv)
  +Sp = X.mx.inv(~C, ~r, a, bk.schur(~C, ~r, a, b, M, dinv), sinv)
  +SI = bk.schur_inverse(~C, ~r, a, b, M, dinv, sinv)
  Equal.trans(X.mx.Mat(C, b, b), bk.qq(~C, a, b, X.mx.inv(~C, ~r, n, M, minv)), bk.qq(~C, a, b, SI), bk.s_qq(~C, ~r, a, b, B, Cm, Dp, Sp),
    Equal.cong(X.mx.Mat(C, n, n), X.mx.Mat(C, b, b), y => bk.qq(~C, a, b, y), X.mx.inv(~C, ~r, n, M, minv), SI, bk.full_schur(~C, ~r, a, b, M, minv, dinv, sinv)),
    bk.qq_block(~C, a, b, Sp, bk.s_pq(~C, ~r, a, b, B, Dp, Sp), bk.s_qp(~C, ~r, a, b, Cm, Dp, Sp), bk.s_qq(~C, ~r, a, b, B, Cm, Dp, Sp)))

# every template above, at the one-element ring (the kernel wants a model)
def model.m1() -> X.mx.Mat(Unit, 1n, 1n):
  V.VCon{V.VCon{Unit{}, V.VNil{}}, V.VNil{}}

def model.m2() -> X.mx.Mat(Unit, 2n, 2n):
  V.VCon{V.VCon{Unit{}, V.VCon{Unit{}, V.VNil{}}}, V.VCon{V.VCon{Unit{}, V.VCon{Unit{}, V.VNil{}}}, V.VNil{}}}

def model.minv() -> X.mx.Inverse(~Unit, ~R.model.ring(), 2n, model.m2()):
  (model.m2(), ({==}, {==}))

def model.dinv() -> X.mx.Inverse(~Unit, ~R.model.ring(), 1n, bk.qq(~Unit, 1n, 1n, model.m2())):
  (model.m1(), ({==}, {==}))

def model.sinv() -> X.mx.Inverse(~Unit, ~R.model.ring(), 1n, bk.schur(~Unit, ~R.model.ring(), 1n, 1n, model.m2(), model.dinv())):
  (model.m1(), ({==}, {==}))

def model.laws() -> Unit:
  +M = model.m1()
  +M2 = model.m2()
  +u = {V.VCon{Unit{}, V.VNil{}} : V.Vec(Unit, 1n)}
  +M21 = bk.vcat(~Unit, 1n, 1n, 1n, M, M)
  +M12 = bk.hcat(~Unit, 1n, 1n, 1n, M, M)
  +minv = model.minv()
  +dinv = model.dinv()
  +sinv = model.sinv()
  o1 = bk.vtake(~Unit, 1n, 1n, 1n, M21)
  o2 = bk.vdrop(~Unit, 1n, 1n, 1n, M21)
  o3 = bk.ltake(~Unit, 1n, 1n, 1n, M12)
  o4 = bk.ldrop(~Unit, 1n, 1n, 1n, M12)
  o5 = bk.pp(~Unit, 1n, 1n, M2)
  o6 = bk.pq(~Unit, 1n, 1n, M2)
  o7 = bk.qp(~Unit, 1n, 1n, M2)
  o8 = bk.qq(~Unit, 1n, 1n, M2)
  o9 = bk.block(~Unit, 1n, 1n, M, M, M, M)
  a1 = bk.vtake_vcat(~Unit, 1n, 1n, 1n, M, M)
  a2 = bk.vdrop_vcat(~Unit, 1n, 1n, 1n, M, M)
  a3 = bk.vcat_eta(~Unit, 1n, 1n, 1n, M21)
  a4 = bk.ltake_hcat(~Unit, 1n, 1n, 1n, M, M)
  a5 = bk.ldrop_hcat(~Unit, 1n, 1n, 1n, M, M)
  a6 = bk.hcat_eta(~Unit, 1n, 1n, 1n, M12)
  a7 = bk.vcat_cong(~Unit, 1n, 1n, 1n, M, M, M, M, {==}, {==})
  a8 = bk.madd_cong(~Unit, ~R.model.ring(), 1n, 1n, M, M, M, M, {==}, {==})
  a9 = bk.mmul_cong(~Unit, ~R.model.ring(), 1n, 1n, 1n, M, M, M, M, {==}, {==})
  b1 = bk.block_cong(~Unit, 1n, 1n, M, M, M, M, M, M, M, M, {==}, {==}, {==}, {==})
  b2 = bk.pp_block(~Unit, 1n, 1n, M, M, M, M)
  b3 = bk.pq_block(~Unit, 1n, 1n, M, M, M, M)
  b4 = bk.qp_block(~Unit, 1n, 1n, M, M, M, M)
  b5 = bk.qq_block(~Unit, 1n, 1n, M, M, M, M)
  b6 = bk.block_eta(~Unit, 1n, 1n, M2)
  b7 = bk.blocks_ext(~Unit, 1n, 1n, M2, M2, {==}, {==}, {==}, {==})
  c1 = bk.mmul_vcat(~Unit, ~R.model.ring(), 1n, 1n, 1n, 1n, M, M, M)
  c2 = bk.vm_hcat(~Unit, ~R.model.ring(), 1n, 1n, 1n, u, M, M)
  c3 = bk.vm_vcat(~Unit, ~R.model.ring(), 1n, 1n, 1n, u, u, M, M)
  c4 = bk.hmul(~Unit, ~R.model.ring(), 1n, 1n, 1n, 1n, 1n, M, M, M, M, M, M)
  c5 = bk.block_mul(~Unit, ~R.model.ring(), 1n, 1n, M, M, M, M, M, M, M, M)
  c6 = bk.mul_blocks(~Unit, ~R.model.ring(), 1n, 1n, M2, M2)
  c7 = bk.pp_mul(~Unit, ~R.model.ring(), 1n, 1n, M2, M2)
  c8 = bk.pq_mul(~Unit, ~R.model.ring(), 1n, 1n, M2, M2)
  c9 = bk.qp_mul(~Unit, ~R.model.ring(), 1n, 1n, M2, M2)
  d1 = bk.qq_mul(~Unit, ~R.model.ring(), 1n, 1n, M2, M2)
  d2 = bk.pad_mz(~Unit, ~R.model.ring(), 1n, 1n)
  d3 = bk.pad_hcat(~Unit, ~R.model.ring(), 1n, 1n, 1n, M, M)
  d4 = bk.pad_vcat(~Unit, ~R.model.ring(), 1n, 1n, 1n, M, M)
  d5 = bk.hcat_nil(~Unit, ~R.model.ring(), 1n, 1n, M)
  d6 = bk.id_block(~Unit, ~R.model.ring(), 1n, 1n)
  d7 = bk.pp_id(~Unit, ~R.model.ring(), 1n, 1n)
  d8 = bk.pq_id(~Unit, ~R.model.ring(), 1n, 1n)
  d9 = bk.qp_id(~Unit, ~R.model.ring(), 1n, 1n)
  e1 = bk.qq_id(~Unit, ~R.model.ring(), 1n, 1n)
  e2 = bk.mul_neg_assoc(~Unit, ~R.model.ring(), 1n, 1n, 1n, 1n, M, M, M)
  e3 = bk.assoc3(~Unit, ~R.model.ring(), 1n, 1n, 1n, 1n, 1n, M, M, M, M)
  e4 = bk.cancel_l(~Unit, ~R.model.ring(), 1n, 1n, M, M, M, {==})
  e5 = bk.sub_add(~Unit, ~R.model.ring(), 1n, 1n, M, M)
  e6 = bk.neg_cancel(~Unit, ~R.model.ring(), 1n, 1n, M, M, M, {==})
  e7 = bk.neg_cancel_l(~Unit, ~R.model.ring(), 1n, 1n, M, M)
  e8 = bk.distr_neg(~Unit, ~R.model.ring(), 1n, 1n, 1n, M, M, M)
  e9 = bk.sinv_block(~Unit, ~R.model.ring(), 1n, 1n, M, M, M, M)
  f1 = bk.part_pp(~Unit, ~R.model.ring(), 1n, 1n, M, M, M, M, M, {==})
  f2 = bk.part_qp(~Unit, ~R.model.ring(), 1n, 1n, M, M, M, M, {==})
  f3 = bk.part_pq(~Unit, ~R.model.ring(), 1n, 1n, M, M, M, M, M, {==})
  f4 = bk.part_qq(~Unit, ~R.model.ring(), 1n, 1n, M, M, M, M, M, {==})
  f5 = bk.schur_core(~Unit, ~R.model.ring(), 1n, 1n, M, M, M, M, M, M, {==}, {==})
  f6 = bk.schur(~Unit, ~R.model.ring(), 1n, 1n, M2, dinv)
  f7 = bk.schur_inverse(~Unit, ~R.model.ring(), 1n, 1n, M2, dinv, sinv)
  f8 = bk.schur_right_inverse(~Unit, ~R.model.ring(), 1n, 1n, M2, dinv, sinv)
  f9 = bk.full_schur(~Unit, ~R.model.ring(), 1n, 1n, M2, minv, dinv, sinv)
  g1 = bk.full_pp(~Unit, ~R.model.ring(), 1n, 1n, M2, minv, dinv, sinv)
  g2 = bk.full_qq(~Unit, ~R.model.ring(), 1n, 1n, M2, minv, dinv, sinv)
  h1 = bk.vcat_nils(~Unit, 1n, 1n)
  h2 = bk.zcons_vcat(~Unit, 1n, 1n, 1n, u, u, M, M)
  h3 = bk.tr_hcat(~Unit, 1n, 1n, 1n, M, M)
  h4 = bk.mmul_hcat(~Unit, ~R.model.ring(), 1n, 1n, 1n, 1n, M, M, M)
  h5 = bk.gram_hcat(~Unit, ~R.model.ring(), 1n, 1n, 1n, M, M, M)
  h6 = bk.mneg_cong(~Unit, ~R.model.ring(), 1n, 1n, M, M, {==})
  h7 = bk.sub_sub_self(~Unit, ~R.model.ring(), 1n, 1n, M, M)
  Unit{}

def main() -> Unit:
  model.laws()
