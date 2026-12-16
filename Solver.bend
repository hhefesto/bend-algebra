import Base
import ./Ring.bend as R
import ./Semiring.bend as SR

# A commutative-semiring solver by reflection, in the manner of Agda's
# Algebra.Solver.CommutativeSemiring, much simplified. An identity between
# two polynomial expressions in variables x0, x1, ... holds in every
# commutative semiring when the two expressions have the same normal form.
# The normal form is computed, so the side condition is closed-term
# computation and is discharged by {==}.
#
# To prove {lhs == rhs : C}, write lhs and rhs as SExp trees over the
# variables in an environment env, and call
#   sv.solve(~C, ~s, env, e1, e2, {==})
# The checker unfolds sv.eval(env, e1) to lhs itself. Variables look up a
# literal ECons list, and the operations reduce through the record to the
# carrier's own add and mul, so the claim is lhs == rhs as written.
#
# The normal form is a sum of monomials, a monomial a product of variables,
# both kept as lists: no coefficients and no exponents (a repeated
# monomial or variable stands for them). Expansion distributes products
# over sums. Then each monomial is sorted by variable, and the sum by
# monomial, both by insertion. Each step is proved to preserve the value
# using only the semiring laws, so soundness needs no proof that the
# sorting sorts: any deterministic order serves.

# expressions: variables, numerals, sums, products
type SExp is Data:
  SVar{i: Nat}
  SCst{n: Nat}
  SAdd{a: SExp, b: SExp}
  SMul{a: SExp, b: SExp}

# a product of variables (MOne is the empty product)
type Mono is Data:
  MOne{}
  MCon{i: Nat, t: Mono}

# a sum of monomials (PZero is the empty sum)
type Poly is Data:
  PZero{}
  PCon{m: Mono, t: Poly}

# the values of the variables x0, x1, ...
type Env<-C: Kind(&2)> is Data:
  ENil{}
  ECons{h: C, t: Env<C>}

# --- meaning ----------------------------------------------------------------

# variable i (zero past the end)
def sv.at(~C: Kind(&2), ~s: SR.CSemiring<C>, env: Env<C>, i: Nat) -> C:
  match env:
    case ENil{}:
      SR.sr.zero(~C, ~s)
    case ECons{h, t}:
      match i:
        case 0n:
          h
        case 1n+j:
          sv.at(~C, ~s, t, j)

def sv.evalM(~C: Kind(&2), ~s: SR.CSemiring<C>, +env: Env<C>, m: Mono) -> C:
  match m:
    case MOne{}:
      SR.sr.one(~C, ~s)
    case MCon{i, t}:
      SR.sr.mul(~C, ~s, sv.at(~C, ~s, env, i), sv.evalM(~C, ~s, env, t))

def sv.evalP(~C: Kind(&2), ~s: SR.CSemiring<C>, +env: Env<C>, p: Poly) -> C:
  match p:
    case PZero{}:
      SR.sr.zero(~C, ~s)
    case PCon{m, t}:
      SR.sr.add(~C, ~s, sv.evalM(~C, ~s, env, m), sv.evalP(~C, ~s, env, t))

# the numeral n, as n empty monomials: 1 + (1 + ... 0)
def sv.cst(n: Nat) -> Poly:
  match n:
    case 0n:
      PZero{}
    case 1n+k:
      PCon{MOne{}, sv.cst(k)}

def sv.eval(~C: Kind(&2), ~s: SR.CSemiring<C>, +env: Env<C>, e: SExp) -> C:
  match e:
    case SVar{i}:
      sv.at(~C, ~s, env, i)
    case SCst{n}:
      sv.evalP(~C, ~s, env, sv.cst(n))
    case SAdd{a, b}:
      SR.sr.add(~C, ~s, sv.eval(~C, ~s, env, a), sv.eval(~C, ~s, env, b))
    case SMul{a, b}:
      SR.sr.mul(~C, ~s, sv.eval(~C, ~s, env, a), sv.eval(~C, ~s, env, b))

# --- the normal form --------------------------------------------------------

def sv.appM(a: Mono, b: Mono) -> Mono:
  match a:
    case MOne{}:
      b
    case MCon{i, t}:
      MCon{i, sv.appM(t, b)}

def sv.appP(p: Poly, q: Poly) -> Poly:
  match p:
    case PZero{}:
      q
    case PCon{m, t}:
      PCon{m, sv.appP(t, q)}

# m times each monomial of q
def sv.mulMP(+m: Mono, q: Poly) -> Poly:
  match q:
    case PZero{}:
      PZero{}
    case PCon{x, t}:
      PCon{sv.appM(m, x), sv.mulMP(m, t)}

def sv.mulP(p: Poly, +q: Poly) -> Poly:
  match p:
    case PZero{}:
      PZero{}
    case PCon{m, t}:
      sv.appP(sv.mulMP(m, q), sv.mulP(t, q))

def sv.expand(e: SExp) -> Poly:
  match e:
    case SVar{i}:
      PCon{MCon{i, MOne{}}, PZero{}}
    case SCst{n}:
      sv.cst(n)
    case SAdd{a, b}:
      sv.appP(sv.expand(a), sv.expand(b))
    case SMul{a, b}:
      sv.mulP(sv.expand(a), sv.expand(b))

# one insertion step: i before h, or h before i inserted into t (rec)
def sv.pick_ins(c: Bool, +i: Nat, +h: Nat, +t: Mono, rec: Mono) -> Mono:
  match c:
    case True{}:
      MCon{i, MCon{h, t}}
    case False{}:
      MCon{h, rec}

def sv.insM(+i: Nat, m: Mono) -> Mono:
  match m:
    case MOne{}:
      MCon{i, MOne{}}
    case MCon{+h, +t}:
      sv.pick_ins(Nat.is_le(i, h), i, h, t, sv.insM(i, t))

def sv.sortM(m: Mono) -> Mono:
  match m:
    case MOne{}:
      MOne{}
    case MCon{+i, t}:
      sv.insM(i, sv.sortM(t))

# lexicographic order on monomials
def sv.pick_le(lt: Bool, gt: Bool, rec: Bool) -> Bool:
  match lt:
    case True{}:
      True{}
    case False{}:
      match gt:
        case True{}:
          False{}
        case False{}:
          rec

def sv.leM(a: Mono, b: Mono) -> Bool:
  match a b:
    case MOne{} _:
      True{}
    case MCon{_, _} MOne{}:
      False{}
    case MCon{+i, t} MCon{+j, u}:
      sv.pick_le(Nat.is_lt(i, j), Nat.is_lt(j, i), sv.leM(t, u))

def sv.pick_insP(c: Bool, +m: Mono, +x: Mono, +t: Poly, rec: Poly) -> Poly:
  match c:
    case True{}:
      PCon{m, PCon{x, t}}
    case False{}:
      PCon{x, rec}

def sv.insP(+m: Mono, p: Poly) -> Poly:
  match p:
    case PZero{}:
      PCon{m, PZero{}}
    case PCon{+x, +t}:
      sv.pick_insP(sv.leM(m, x), m, x, t, sv.insP(m, t))

# sort each monomial, then the sum
def sv.sortP(p: Poly) -> Poly:
  match p:
    case PZero{}:
      PZero{}
    case PCon{m, t}:
      sv.insP(sv.sortM(m), sv.sortP(t))

def sv.norm(e: SExp) -> Poly:
  sv.sortP(sv.expand(e))

# --- soundness --------------------------------------------------------------

def sv.evalP_app(~C: Kind(&2), ~s: SR.CSemiring<C>, +env: Env<C>, +p: Poly, +q: Poly) -> {sv.evalP(~C, ~s, env, sv.appP(p, q)) == SR.sr.add(~C, ~s, sv.evalP(~C, ~s, env, p), sv.evalP(~C, ~s, env, q)) : C}:
  match p:
    case PZero{}:
      Equal.sym(C, SR.sr.add(~C, ~s, SR.sr.zero(~C, ~s), sv.evalP(~C, ~s, env, q)), sv.evalP(~C, ~s, env, q), SR.sr.add_idl(~C, ~s, sv.evalP(~C, ~s, env, q)))
    case PCon{+m, +t}:
      +M = sv.evalM(~C, ~s, env, m)
      +T = sv.evalP(~C, ~s, env, t)
      +Q = sv.evalP(~C, ~s, env, q)
      Equal.trans(C, SR.sr.add(~C, ~s, M, sv.evalP(~C, ~s, env, sv.appP(t, q))), SR.sr.add(~C, ~s, M, SR.sr.add(~C, ~s, T, Q)), SR.sr.add(~C, ~s, SR.sr.add(~C, ~s, M, T), Q),
        Equal.cong(C, C, y => SR.sr.add(~C, ~s, M, y), sv.evalP(~C, ~s, env, sv.appP(t, q)), SR.sr.add(~C, ~s, T, Q), sv.evalP_app(~C, ~s, env, t, q)),
        Equal.sym(C, SR.sr.add(~C, ~s, SR.sr.add(~C, ~s, M, T), Q), SR.sr.add(~C, ~s, M, SR.sr.add(~C, ~s, T, Q)), SR.sr.add_assoc(~C, ~s, M, T, Q)))

def sv.evalM_app(~C: Kind(&2), ~s: SR.CSemiring<C>, +env: Env<C>, +a: Mono, +b: Mono) -> {sv.evalM(~C, ~s, env, sv.appM(a, b)) == SR.sr.mul(~C, ~s, sv.evalM(~C, ~s, env, a), sv.evalM(~C, ~s, env, b)) : C}:
  match a:
    case MOne{}:
      Equal.sym(C, SR.sr.mul(~C, ~s, SR.sr.one(~C, ~s), sv.evalM(~C, ~s, env, b)), sv.evalM(~C, ~s, env, b), SR.sr.mul_idl(~C, ~s, sv.evalM(~C, ~s, env, b)))
    case MCon{+i, +t}:
      +X = sv.at(~C, ~s, env, i)
      +T = sv.evalM(~C, ~s, env, t)
      +B = sv.evalM(~C, ~s, env, b)
      Equal.trans(C, SR.sr.mul(~C, ~s, X, sv.evalM(~C, ~s, env, sv.appM(t, b))), SR.sr.mul(~C, ~s, X, SR.sr.mul(~C, ~s, T, B)), SR.sr.mul(~C, ~s, SR.sr.mul(~C, ~s, X, T), B),
        Equal.cong(C, C, y => SR.sr.mul(~C, ~s, X, y), sv.evalM(~C, ~s, env, sv.appM(t, b)), SR.sr.mul(~C, ~s, T, B), sv.evalM_app(~C, ~s, env, t, b)),
        Equal.sym(C, SR.sr.mul(~C, ~s, SR.sr.mul(~C, ~s, X, T), B), SR.sr.mul(~C, ~s, X, SR.sr.mul(~C, ~s, T, B)), SR.sr.mul_assoc(~C, ~s, X, T, B)))

def sv.evalP_mulMP(~C: Kind(&2), ~s: SR.CSemiring<C>, +env: Env<C>, +m: Mono, +q: Poly) -> {sv.evalP(~C, ~s, env, sv.mulMP(m, q)) == SR.sr.mul(~C, ~s, sv.evalM(~C, ~s, env, m), sv.evalP(~C, ~s, env, q)) : C}:
  match q:
    case PZero{}:
      +M = sv.evalM(~C, ~s, env, m)
      Equal.sym(C, SR.sr.mul(~C, ~s, M, SR.sr.zero(~C, ~s)), SR.sr.zero(~C, ~s), SR.sr.mul_zeror(~C, ~s, M))
    case PCon{+x, +t}:
      +M = sv.evalM(~C, ~s, env, m)
      +X = sv.evalM(~C, ~s, env, x)
      +T = sv.evalP(~C, ~s, env, t)
      Equal.trans(C, SR.sr.add(~C, ~s, sv.evalM(~C, ~s, env, sv.appM(m, x)), sv.evalP(~C, ~s, env, sv.mulMP(m, t))), SR.sr.add(~C, ~s, SR.sr.mul(~C, ~s, M, X), SR.sr.mul(~C, ~s, M, T)), SR.sr.mul(~C, ~s, M, SR.sr.add(~C, ~s, X, T)),
        Equal.trans(C, SR.sr.add(~C, ~s, sv.evalM(~C, ~s, env, sv.appM(m, x)), sv.evalP(~C, ~s, env, sv.mulMP(m, t))), SR.sr.add(~C, ~s, SR.sr.mul(~C, ~s, M, X), sv.evalP(~C, ~s, env, sv.mulMP(m, t))), SR.sr.add(~C, ~s, SR.sr.mul(~C, ~s, M, X), SR.sr.mul(~C, ~s, M, T)),
          Equal.cong(C, C, y => SR.sr.add(~C, ~s, y, sv.evalP(~C, ~s, env, sv.mulMP(m, t))), sv.evalM(~C, ~s, env, sv.appM(m, x)), SR.sr.mul(~C, ~s, M, X), sv.evalM_app(~C, ~s, env, m, x)),
          Equal.cong(C, C, y => SR.sr.add(~C, ~s, SR.sr.mul(~C, ~s, M, X), y), sv.evalP(~C, ~s, env, sv.mulMP(m, t)), SR.sr.mul(~C, ~s, M, T), sv.evalP_mulMP(~C, ~s, env, m, t))),
        Equal.sym(C, SR.sr.mul(~C, ~s, M, SR.sr.add(~C, ~s, X, T)), SR.sr.add(~C, ~s, SR.sr.mul(~C, ~s, M, X), SR.sr.mul(~C, ~s, M, T)), SR.sr.distl(~C, ~s, M, X, T)))

def sv.evalP_mulP(~C: Kind(&2), ~s: SR.CSemiring<C>, +env: Env<C>, +p: Poly, +q: Poly) -> {sv.evalP(~C, ~s, env, sv.mulP(p, q)) == SR.sr.mul(~C, ~s, sv.evalP(~C, ~s, env, p), sv.evalP(~C, ~s, env, q)) : C}:
  match p:
    case PZero{}:
      +Q = sv.evalP(~C, ~s, env, q)
      Equal.sym(C, SR.sr.mul(~C, ~s, SR.sr.zero(~C, ~s), Q), SR.sr.zero(~C, ~s), SR.sr.mul_zerol(~C, ~s, Q))
    case PCon{+m, +t}:
      +Q = sv.evalP(~C, ~s, env, q)
      +M = sv.evalM(~C, ~s, env, m)
      +T = sv.evalP(~C, ~s, env, t)
      Equal.trans(C, sv.evalP(~C, ~s, env, sv.appP(sv.mulMP(m, q), sv.mulP(t, q))), SR.sr.add(~C, ~s, sv.evalP(~C, ~s, env, sv.mulMP(m, q)), sv.evalP(~C, ~s, env, sv.mulP(t, q))), SR.sr.mul(~C, ~s, SR.sr.add(~C, ~s, M, T), Q),
        sv.evalP_app(~C, ~s, env, sv.mulMP(m, q), sv.mulP(t, q)),
        Equal.trans(C, SR.sr.add(~C, ~s, sv.evalP(~C, ~s, env, sv.mulMP(m, q)), sv.evalP(~C, ~s, env, sv.mulP(t, q))), SR.sr.add(~C, ~s, SR.sr.mul(~C, ~s, M, Q), SR.sr.mul(~C, ~s, T, Q)), SR.sr.mul(~C, ~s, SR.sr.add(~C, ~s, M, T), Q),
          Equal.trans(C, SR.sr.add(~C, ~s, sv.evalP(~C, ~s, env, sv.mulMP(m, q)), sv.evalP(~C, ~s, env, sv.mulP(t, q))), SR.sr.add(~C, ~s, SR.sr.mul(~C, ~s, M, Q), sv.evalP(~C, ~s, env, sv.mulP(t, q))), SR.sr.add(~C, ~s, SR.sr.mul(~C, ~s, M, Q), SR.sr.mul(~C, ~s, T, Q)),
            Equal.cong(C, C, y => SR.sr.add(~C, ~s, y, sv.evalP(~C, ~s, env, sv.mulP(t, q))), sv.evalP(~C, ~s, env, sv.mulMP(m, q)), SR.sr.mul(~C, ~s, M, Q), sv.evalP_mulMP(~C, ~s, env, m, q)),
            Equal.cong(C, C, y => SR.sr.add(~C, ~s, SR.sr.mul(~C, ~s, M, Q), y), sv.evalP(~C, ~s, env, sv.mulP(t, q)), SR.sr.mul(~C, ~s, T, Q), sv.evalP_mulP(~C, ~s, env, t, q))),
          Equal.sym(C, SR.sr.mul(~C, ~s, SR.sr.add(~C, ~s, M, T), Q), SR.sr.add(~C, ~s, SR.sr.mul(~C, ~s, M, Q), SR.sr.mul(~C, ~s, T, Q)), SR.sr.distr(~C, ~s, Q, M, T))))

def sv.expand_ok(~C: Kind(&2), ~s: SR.CSemiring<C>, +env: Env<C>, +e: SExp) -> {sv.evalP(~C, ~s, env, sv.expand(e)) == sv.eval(~C, ~s, env, e) : C}:
  match e:
    case SVar{+i}:
      +X = sv.at(~C, ~s, env, i)
      Equal.trans(C, SR.sr.add(~C, ~s, SR.sr.mul(~C, ~s, X, SR.sr.one(~C, ~s)), SR.sr.zero(~C, ~s)), SR.sr.mul(~C, ~s, X, SR.sr.one(~C, ~s)), X,
        SR.sr.add_idr(~C, ~s, SR.sr.mul(~C, ~s, X, SR.sr.one(~C, ~s))), SR.sr.mul_idr(~C, ~s, X))
    case SCst{+n}:
      {==}
    case SAdd{+a, +b}:
      Equal.trans(C, sv.evalP(~C, ~s, env, sv.appP(sv.expand(a), sv.expand(b))), SR.sr.add(~C, ~s, sv.evalP(~C, ~s, env, sv.expand(a)), sv.evalP(~C, ~s, env, sv.expand(b))), SR.sr.add(~C, ~s, sv.eval(~C, ~s, env, a), sv.eval(~C, ~s, env, b)),
        sv.evalP_app(~C, ~s, env, sv.expand(a), sv.expand(b)),
        Equal.trans(C, SR.sr.add(~C, ~s, sv.evalP(~C, ~s, env, sv.expand(a)), sv.evalP(~C, ~s, env, sv.expand(b))), SR.sr.add(~C, ~s, sv.eval(~C, ~s, env, a), sv.evalP(~C, ~s, env, sv.expand(b))), SR.sr.add(~C, ~s, sv.eval(~C, ~s, env, a), sv.eval(~C, ~s, env, b)),
          Equal.cong(C, C, y => SR.sr.add(~C, ~s, y, sv.evalP(~C, ~s, env, sv.expand(b))), sv.evalP(~C, ~s, env, sv.expand(a)), sv.eval(~C, ~s, env, a), sv.expand_ok(~C, ~s, env, a)),
          Equal.cong(C, C, y => SR.sr.add(~C, ~s, sv.eval(~C, ~s, env, a), y), sv.evalP(~C, ~s, env, sv.expand(b)), sv.eval(~C, ~s, env, b), sv.expand_ok(~C, ~s, env, b))))
    case SMul{+a, +b}:
      Equal.trans(C, sv.evalP(~C, ~s, env, sv.mulP(sv.expand(a), sv.expand(b))), SR.sr.mul(~C, ~s, sv.evalP(~C, ~s, env, sv.expand(a)), sv.evalP(~C, ~s, env, sv.expand(b))), SR.sr.mul(~C, ~s, sv.eval(~C, ~s, env, a), sv.eval(~C, ~s, env, b)),
        sv.evalP_mulP(~C, ~s, env, sv.expand(a), sv.expand(b)),
        Equal.trans(C, SR.sr.mul(~C, ~s, sv.evalP(~C, ~s, env, sv.expand(a)), sv.evalP(~C, ~s, env, sv.expand(b))), SR.sr.mul(~C, ~s, sv.eval(~C, ~s, env, a), sv.evalP(~C, ~s, env, sv.expand(b))), SR.sr.mul(~C, ~s, sv.eval(~C, ~s, env, a), sv.eval(~C, ~s, env, b)),
          Equal.cong(C, C, y => SR.sr.mul(~C, ~s, y, sv.evalP(~C, ~s, env, sv.expand(b))), sv.evalP(~C, ~s, env, sv.expand(a)), sv.eval(~C, ~s, env, a), sv.expand_ok(~C, ~s, env, a)),
          Equal.cong(C, C, y => SR.sr.mul(~C, ~s, sv.eval(~C, ~s, env, a), y), sv.evalP(~C, ~s, env, sv.expand(b)), sv.eval(~C, ~s, env, b), sv.expand_ok(~C, ~s, env, b))))

# an insertion step keeps the product, whichever way the comparison went
def sv.pick_ins_ok(~C: Kind(&2), ~s: SR.CSemiring<C>, +env: Env<C>, c: Bool, +i: Nat, +h: Nat, +t: Mono, +rec: Mono, hyp: {sv.evalM(~C, ~s, env, rec) == SR.sr.mul(~C, ~s, sv.at(~C, ~s, env, i), sv.evalM(~C, ~s, env, t)) : C}) -> {sv.evalM(~C, ~s, env, sv.pick_ins(c, i, h, t, rec)) == SR.sr.mul(~C, ~s, sv.at(~C, ~s, env, i), SR.sr.mul(~C, ~s, sv.at(~C, ~s, env, h), sv.evalM(~C, ~s, env, t))) : C}:
  match c:
    case True{}:
      {==}
    case False{}:
      +X = sv.at(~C, ~s, env, i)
      +H = sv.at(~C, ~s, env, h)
      +T = sv.evalM(~C, ~s, env, t)
      Equal.trans(C, SR.sr.mul(~C, ~s, H, sv.evalM(~C, ~s, env, rec)), SR.sr.mul(~C, ~s, H, SR.sr.mul(~C, ~s, X, T)), SR.sr.mul(~C, ~s, X, SR.sr.mul(~C, ~s, H, T)),
        Equal.cong(C, C, y => SR.sr.mul(~C, ~s, H, y), sv.evalM(~C, ~s, env, rec), SR.sr.mul(~C, ~s, X, T), hyp),
        SR.sr.mul_swap(~C, ~s, H, X, T))

def sv.insM_ok(~C: Kind(&2), ~s: SR.CSemiring<C>, +env: Env<C>, +i: Nat, +m: Mono) -> {sv.evalM(~C, ~s, env, sv.insM(i, m)) == SR.sr.mul(~C, ~s, sv.at(~C, ~s, env, i), sv.evalM(~C, ~s, env, m)) : C}:
  match m:
    case MOne{}:
      {==}
    case MCon{+h, +t}:
      sv.pick_ins_ok(~C, ~s, env, Nat.is_le(i, h), i, h, t, sv.insM(i, t), sv.insM_ok(~C, ~s, env, i, t))

def sv.sortM_ok(~C: Kind(&2), ~s: SR.CSemiring<C>, +env: Env<C>, +m: Mono) -> {sv.evalM(~C, ~s, env, sv.sortM(m)) == sv.evalM(~C, ~s, env, m) : C}:
  match m:
    case MOne{}:
      {==}
    case MCon{+i, +t}:
      +X = sv.at(~C, ~s, env, i)
      Equal.trans(C, sv.evalM(~C, ~s, env, sv.insM(i, sv.sortM(t))), SR.sr.mul(~C, ~s, X, sv.evalM(~C, ~s, env, sv.sortM(t))), SR.sr.mul(~C, ~s, X, sv.evalM(~C, ~s, env, t)),
        sv.insM_ok(~C, ~s, env, i, sv.sortM(t)),
        Equal.cong(C, C, y => SR.sr.mul(~C, ~s, X, y), sv.evalM(~C, ~s, env, sv.sortM(t)), sv.evalM(~C, ~s, env, t), sv.sortM_ok(~C, ~s, env, t)))

def sv.pick_insP_ok(~C: Kind(&2), ~s: SR.CSemiring<C>, +env: Env<C>, c: Bool, +m: Mono, +x: Mono, +t: Poly, +rec: Poly, hyp: {sv.evalP(~C, ~s, env, rec) == SR.sr.add(~C, ~s, sv.evalM(~C, ~s, env, m), sv.evalP(~C, ~s, env, t)) : C}) -> {sv.evalP(~C, ~s, env, sv.pick_insP(c, m, x, t, rec)) == SR.sr.add(~C, ~s, sv.evalM(~C, ~s, env, m), SR.sr.add(~C, ~s, sv.evalM(~C, ~s, env, x), sv.evalP(~C, ~s, env, t))) : C}:
  match c:
    case True{}:
      {==}
    case False{}:
      +M = sv.evalM(~C, ~s, env, m)
      +X = sv.evalM(~C, ~s, env, x)
      +T = sv.evalP(~C, ~s, env, t)
      Equal.trans(C, SR.sr.add(~C, ~s, X, sv.evalP(~C, ~s, env, rec)), SR.sr.add(~C, ~s, X, SR.sr.add(~C, ~s, M, T)), SR.sr.add(~C, ~s, M, SR.sr.add(~C, ~s, X, T)),
        Equal.cong(C, C, y => SR.sr.add(~C, ~s, X, y), sv.evalP(~C, ~s, env, rec), SR.sr.add(~C, ~s, M, T), hyp),
        SR.sr.add_swap(~C, ~s, X, M, T))

def sv.insP_ok(~C: Kind(&2), ~s: SR.CSemiring<C>, +env: Env<C>, +m: Mono, +p: Poly) -> {sv.evalP(~C, ~s, env, sv.insP(m, p)) == SR.sr.add(~C, ~s, sv.evalM(~C, ~s, env, m), sv.evalP(~C, ~s, env, p)) : C}:
  match p:
    case PZero{}:
      {==}
    case PCon{+x, +t}:
      sv.pick_insP_ok(~C, ~s, env, sv.leM(m, x), m, x, t, sv.insP(m, t), sv.insP_ok(~C, ~s, env, m, t))

def sv.sortP_ok(~C: Kind(&2), ~s: SR.CSemiring<C>, +env: Env<C>, +p: Poly) -> {sv.evalP(~C, ~s, env, sv.sortP(p)) == sv.evalP(~C, ~s, env, p) : C}:
  match p:
    case PZero{}:
      {==}
    case PCon{+m, +t}:
      +T = sv.evalP(~C, ~s, env, t)
      Equal.trans(C, sv.evalP(~C, ~s, env, sv.insP(sv.sortM(m), sv.sortP(t))), SR.sr.add(~C, ~s, sv.evalM(~C, ~s, env, sv.sortM(m)), sv.evalP(~C, ~s, env, sv.sortP(t))), SR.sr.add(~C, ~s, sv.evalM(~C, ~s, env, m), T),
        sv.insP_ok(~C, ~s, env, sv.sortM(m), sv.sortP(t)),
        Equal.trans(C, SR.sr.add(~C, ~s, sv.evalM(~C, ~s, env, sv.sortM(m)), sv.evalP(~C, ~s, env, sv.sortP(t))), SR.sr.add(~C, ~s, sv.evalM(~C, ~s, env, m), sv.evalP(~C, ~s, env, sv.sortP(t))), SR.sr.add(~C, ~s, sv.evalM(~C, ~s, env, m), T),
          Equal.cong(C, C, y => SR.sr.add(~C, ~s, y, sv.evalP(~C, ~s, env, sv.sortP(t))), sv.evalM(~C, ~s, env, sv.sortM(m)), sv.evalM(~C, ~s, env, m), sv.sortM_ok(~C, ~s, env, m)),
          Equal.cong(C, C, y => SR.sr.add(~C, ~s, sv.evalM(~C, ~s, env, m), y), sv.evalP(~C, ~s, env, sv.sortP(t)), T, sv.sortP_ok(~C, ~s, env, t))))

# an expression has the value of its normal form
def sv.norm_ok(~C: Kind(&2), ~s: SR.CSemiring<C>, +env: Env<C>, +e: SExp) -> {sv.evalP(~C, ~s, env, sv.norm(e)) == sv.eval(~C, ~s, env, e) : C}:
  Equal.trans(C, sv.evalP(~C, ~s, env, sv.sortP(sv.expand(e))), sv.evalP(~C, ~s, env, sv.expand(e)), sv.eval(~C, ~s, env, e),
    sv.sortP_ok(~C, ~s, env, sv.expand(e)), sv.expand_ok(~C, ~s, env, e))

# the solver: expressions with one normal form have one value
def sv.solve(~C: Kind(&2), ~s: SR.CSemiring<C>, +env: Env<C>, +e1: SExp, +e2: SExp, h: {sv.norm(e1) == sv.norm(e2) : Poly}) -> {sv.eval(~C, ~s, env, e1) == sv.eval(~C, ~s, env, e2) : C}:
  Equal.trans(C, sv.eval(~C, ~s, env, e1), sv.evalP(~C, ~s, env, sv.norm(e1)), sv.eval(~C, ~s, env, e2),
    Equal.sym(C, sv.evalP(~C, ~s, env, sv.norm(e1)), sv.eval(~C, ~s, env, e1), sv.norm_ok(~C, ~s, env, e1)),
    Equal.trans(C, sv.evalP(~C, ~s, env, sv.norm(e1)), sv.evalP(~C, ~s, env, sv.norm(e2)), sv.eval(~C, ~s, env, e2),
      Equal.cong(Poly, C, p => sv.evalP(~C, ~s, env, p), sv.norm(e1), sv.norm(e2), h),
      sv.norm_ok(~C, ~s, env, e2)))

# every template above at the one-element semiring, and the solver on a
# commutative ring through sr.of_ring
def model.env() -> Env<Unit>:
  ECons{Unit{}, ECons{Unit{}, ENil{}}}

def model.laws() -> Unit:
  +env = model.env()
  +e = {SAdd{SMul{SVar{0n}, SVar{1n}}, SCst{2n}} : SExp}
  +m = {MCon{1n, MCon{0n, MOne{}}} : Mono}
  +p = {PCon{m, PCon{MOne{}, PZero{}}} : Poly}
  o1 = sv.at(~Unit, ~SR.model.semiring(), env, 1n)
  o2 = sv.evalM(~Unit, ~SR.model.semiring(), env, m)
  o3 = sv.evalP(~Unit, ~SR.model.semiring(), env, p)
  o4 = sv.eval(~Unit, ~SR.model.semiring(), env, e)
  o5 = sv.norm(e)
  a1 = sv.evalP_app(~Unit, ~SR.model.semiring(), env, p, p)
  a2 = sv.evalM_app(~Unit, ~SR.model.semiring(), env, m, m)
  a3 = sv.evalP_mulMP(~Unit, ~SR.model.semiring(), env, m, p)
  a4 = sv.evalP_mulP(~Unit, ~SR.model.semiring(), env, p, p)
  a5 = sv.expand_ok(~Unit, ~SR.model.semiring(), env, e)
  a6 = sv.pick_ins_ok(~Unit, ~SR.model.semiring(), env, True{}, 0n, 1n, m, m, {==})
  a7 = sv.insM_ok(~Unit, ~SR.model.semiring(), env, 0n, m)
  a8 = sv.sortM_ok(~Unit, ~SR.model.semiring(), env, m)
  a9 = sv.pick_insP_ok(~Unit, ~SR.model.semiring(), env, True{}, m, m, p, p, {==})
  a10 = sv.insP_ok(~Unit, ~SR.model.semiring(), env, m, p)
  a11 = sv.sortP_ok(~Unit, ~SR.model.semiring(), env, p)
  a12 = sv.norm_ok(~Unit, ~SR.model.semiring(), env, e)
  a13 = sv.solve(~Unit, ~SR.model.semiring(), env, SMul{SVar{0n}, SVar{1n}}, SMul{SVar{1n}, SVar{0n}}, {==})
  a14 = sv.solve(~Unit, ~SR.sr.of_ring(~Unit, ~R.model.ring()), env, SMul{SVar{0n}, SVar{1n}}, SMul{SVar{1n}, SVar{0n}}, {==})
  Unit{}

def main() -> Unit:
  model.laws()
