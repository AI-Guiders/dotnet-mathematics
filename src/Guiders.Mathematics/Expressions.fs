namespace Guiders.Mathematics

open System
open System.Numerics
open Guiders.Mathematics.ManifoldCalculus

/// Unified mathematical object and expression type on the external T-layer (ADR-0001 §2).
/// Supports arbitrary rational powers x ^ (m / n) (e.g. 2 ^ (1 / 2)), imaginary unit I,
/// projective Infinity = [1 : 0], and automatic lifting to the infinite-dimensional manifold M_inf.
type Expr =
    | Rat of Q
    | ImagUnit
    | InfPoint
    | Sym of string
    | Add of Expr * Expr
    | Sub of Expr * Expr
    | Neg of Expr
    | Mul of Expr * Expr
    | Div of Expr * Expr
    | Pow of Expr * Expr
    | IntOf of string * Expr

    static member FromInt(n: int) = Rat(qFromInt (int64 n))
    static member FromInt64(n: int64) = Rat(qFromInt n)

    // Expr op Expr
    static member (+) (a: Expr, b: Expr) = Add(a, b)
    static member (-) (a: Expr, b: Expr) = Sub(a, b)
    static member (~-) (a: Expr) = Neg(a)
    static member (*) (a: Expr, b: Expr) = Mul(a, b)
    static member (/) (a: Expr, b: Expr) = Div(a, b)

    // int op Expr and Expr op int (so 2 * (x ^ 2) - x + 5 works without casts!)
    static member (+) (a: int, b: Expr) = Add(Expr.FromInt a, b)
    static member (+) (a: Expr, b: int) = Add(a, Expr.FromInt b)
    static member (-) (a: int, b: Expr) = Sub(Expr.FromInt a, b)
    static member (-) (a: Expr, b: int) = Sub(a, Expr.FromInt b)
    static member (*) (a: int, b: Expr) = Mul(Expr.FromInt a, b)
    static member (*) (a: Expr, b: int) = Mul(a, Expr.FromInt b)
    static member (/) (a: int, b: Expr) = Div(Expr.FromInt a, b)
    static member (/) (a: Expr, b: int) = Div(a, Expr.FromInt b)

/// Natural mathematical operators implementing ADR-0001:
///   let f = ((x ^ 3) + 2 * (x ^ 2) - x + 5) / (((x ^ 2) + 1) ^ 3)
///   let z = (3 + 2 * (2 ^ (1 / 2)) + 4 * I) / (1 - I)
///   let d3 = D 3 x f
///   let q = Project<Q> expr
///   let r = Project<R> (2 ^ (1 / 2))
///   let c = Project<C> z
[<AutoOpen>]
module Operators =

    /// Default symbolic variables and mathematical constants.
    let x = Sym "x"
    let y = Sym "y"
    let z = Sym "z"
    let I = ImagUnit
    let Infinity = InfPoint

    /// Exact rational division on integer literals: 1 / 2 produces Expr.Rat(1/2) instead of integer 0!
    type DivHelper = DivHelper with
        static member inline Divide(a: Expr, b: Expr) = Expr.op_Division(a, b)
        static member inline Divide(a: int, b: Expr) = Expr.op_Division(a, b)
        static member inline Divide(a: Expr, b: int) = Expr.op_Division(a, b)
        static member inline Divide(a: int, b: int) = Rat(Q(BigInteger(a), BigInteger(b)))

    let inline (/) a b : ^r =
        ((^a or ^b or DivHelper) : (static member Divide: ^a * ^b -> ^r) (a, b))

    /// Unified power operator ^ supporting Expr ^ Expr, Expr ^ int, int ^ Expr (e.g. 2 ^ (1 / 2)), and int ^ int!
    type PowHelper = PowHelper with
        static member inline Power(a: Expr, b: Expr) = Pow(a, b)
        static member inline Power(a: Expr, b: int) = Pow(a, Expr.FromInt b)
        static member inline Power(a: int, b: Expr) = Pow(Expr.FromInt a, b)
        static member inline Power(a: int, b: int) = Pow(Expr.FromInt a, Expr.FromInt b)

    let inline (^) a b =
        ((^a or ^b or PowHelper) : (static member Power: ^a * ^b -> Expr) (a, b))

    /// Algebraic simplifier on the manifold expression tree.
    let rec simplify (expr: Expr) : Expr =
        match expr with
        | Rat _ | ImagUnit | InfPoint | Sym _ -> expr
        | Neg e ->
            match simplify e with
            | Rat q -> Rat(qNeg q)
            | Neg inner -> inner
            | s -> Neg s
        | Add(a, b) ->
            match simplify a, simplify b with
            | Rat qa, Rat qb -> Rat(qAdd qa qb)
            | Rat qa, r when qIsZero qa -> r
            | l, Rat qb when qIsZero qb -> l
            | l, r -> Add(l, r)
        | Sub(a, b) ->
            match simplify a, simplify b with
            | Rat qa, Rat qb -> Rat(qSub qa qb)
            | Rat qa, r when qIsZero qa -> simplify (Neg r)
            | l, Rat qb when qIsZero qb -> l
            | l, r when l = r -> Rat qZero
            | l, r -> Sub(l, r)
        | Mul(a, b) ->
            match simplify a, simplify b with
            | Rat qa, _ when qIsZero qa -> Rat qZero
            | _, Rat qb when qIsZero qb -> Rat qZero
            | Rat qa, Rat qb -> Rat(qMul qa qb)
            | Rat qa, r when qEq qa qOne -> r
            | l, Rat qb when qEq qb qOne -> l
            | ImagUnit, ImagUnit -> Rat(qNeg qOne)
            | l, r -> Mul(l, r)
        | Div(a, b) ->
            match simplify a, simplify b with
            | _, Rat qb when qIsZero qb -> InfPoint
            | Rat qa, _ when qIsZero qa -> Rat qZero
            | Rat qa, Rat qb -> Rat(qDiv qa qb)
            | l, Rat qb when qEq qb qOne -> l
            | l, r when l = r -> Rat qOne
            | l, r -> Div(l, r)
        | Pow(a, b) ->
            match simplify a, simplify b with
            | _, Rat qb when qIsZero qb -> Rat qOne
            | l, Rat qb when qEq qb qOne -> l
            | Rat qa, Rat qb ->
                let mExp = int qb.Num
                let nRoot = int qb.Den
                let numPow = if mExp >= 0 then BigInteger.Pow(qa.Num, mExp) else BigInteger.Pow(qa.Den, -mExp)
                let denPow = if mExp >= 0 then BigInteger.Pow(qa.Den, mExp) else BigInteger.Pow(qa.Num, -mExp)
                match ManifoldCore.tryExactNthRoot numPow nRoot, ManifoldCore.tryExactNthRoot denPow nRoot with
                | Some rNum, Some rDen -> Rat(Q(rNum, rDen))
                | _ -> Pow(Rat qa, Rat qb)
            | l, r -> Pow(l, r)
        | IntOf(v, g) ->
            match simplify g with
            | Rat q when qIsZero q -> Rat qZero
            | sg -> IntOf(v, sg)

    /// Substitutes variable varSym with replacement in expr.
    let rec substitute (varSym: Expr) (replacement: Expr) (expr: Expr) : Expr =
        let vName = match varSym with Sym s -> s | _ -> "x"
        let rec walk e =
            match e with
            | Sym s when s = vName -> replacement
            | Rat _ | ImagUnit | InfPoint | Sym _ -> e
            | Neg u -> Neg(walk u)
            | Add(a, b) -> Add(walk a, walk b)
            | Sub(a, b) -> Sub(walk a, walk b)
            | Mul(a, b) -> Mul(walk a, walk b)
            | Div(a, b) -> Div(walk a, walk b)
            | Pow(a, b) -> Pow(walk a, walk b)
            | IntOf(v, g) -> if v = vName then IntOf(v, g) else IntOf(v, walk g)
        simplify (walk expr)

    /// First algebraic derivative D^1 with respect to varSym (supporting fractional powers u^(m/n) and Newton-Leibniz D_x(IntOf(x, g)) = g).
    let rec private diff1 (vName: string) (expr: Expr) : Expr =
        match expr with
        | Rat _ | ImagUnit | InfPoint -> Rat qZero
        | Sym s -> if s = vName then Rat qOne else Rat qZero
        | Neg u -> simplify (Neg(diff1 vName u))
        | Add(a, b) -> simplify (Add(diff1 vName a, diff1 vName b))
        | Sub(a, b) -> simplify (Sub(diff1 vName a, diff1 vName b))
        | Mul(a, b) ->
            simplify (Add(Mul(diff1 vName a, b), Mul(a, diff1 vName b)))
        | Div(a, b) ->
            let da = diff1 vName a
            let db = diff1 vName b
            simplify (Div(Sub(Mul(da, b), Mul(a, db)), Mul(b, b)))
        | Pow(u, expExpr) ->
            let du = diff1 vName u
            simplify (Mul(Mul(expExpr, Pow(u, simplify (Sub(expExpr, Rat qOne)))), du))
        | IntOf(v, g) ->
            if v = vName then simplify g
            else simplify (IntOf(v, diff1 vName g))

    /// Embedding functor iota_{T -> M}: converts a rational Expr in varSym into a canonical polynomial pair (P(x), Q(x)) over Q[x].
    let rec toRatFuncPoly (vName: string) (expr: Expr) : Q array * Q array =
        match simplify expr with
        | Rat q -> (polyConst q, polyOne)
        | Sym s when s = vName -> (polyX, polyOne)
        | Neg u ->
            let (n, d) = toRatFuncPoly vName u
            (polyNeg n, d)
        | Add(a, b) ->
            ratFuncAdd (toRatFuncPoly vName a) (toRatFuncPoly vName b)
        | Sub(a, b) ->
            let (nb, db) = toRatFuncPoly vName b
            ratFuncAdd (toRatFuncPoly vName a) (polyNeg nb, db)
        | Mul(a, b) ->
            let (na, da) = toRatFuncPoly vName a
            let (nb, db) = toRatFuncPoly vName b
            ratFuncReduce (polyMul na nb, polyMul da db)
        | Div(a, b) ->
            let (na, da) = toRatFuncPoly vName a
            let (nb, db) = toRatFuncPoly vName b
            ratFuncReduce (polyMul na db, polyMul da nb)
        | Pow(a, Rat q) when q.Den = BigInteger.One ->
            let (na, da) = toRatFuncPoly vName a
            let e = int q.Num
            let mutable pn = polyOne
            let mutable pd = polyOne
            for _ in 1 .. abs e do
                pn <- polyMul pn na
                pd <- polyMul pd da
            if e >= 0 then ratFuncReduce (pn, pd) else ratFuncReduce (pd, pn)
        | other ->
            invalidOp $"Expression '{other}' is not a univariate rational function in '{vName}'."

    /// Converts a polynomial Q array [a_0; a_1; ...] back into an Expr in varSym.
    let polyToExpr (varSym: Expr) (coeffs: Q array) : Expr =
        if coeffs.Length = 0 then Rat qZero
        else
            let mutable acc = Rat qZero
            for i in 0 .. coeffs.Length - 1 do
                if not (qIsZero coeffs.[i]) then
                    let term =
                        if i = 0 then Rat coeffs.[i]
                        elif i = 1 then Mul(Rat coeffs.[i], varSym)
                        else Mul(Rat coeffs.[i], Pow(varSym, Expr.FromInt i))
                    acc <- Add(acc, term)
            simplify acc

    /// Canonically reduces a rational expression in varSym by cancelling common polynomial GCD factors in Q(x).
    let canonicalRatExpr (varSym: Expr) (expr: Expr) : Expr =
        let vName = match varSym with Sym s -> s | _ -> "x"
        try
            let (n, d) = toRatFuncPoly vName expr
            simplify (Div(polyToExpr varSym n, polyToExpr varSym d))
        with _ ->
            simplify expr

    /// Prefix n-th order derivative operator D n varSym expr (ADR-0001 §3.2).
    let D (n: int) (varSym: Expr) (expr: Expr) : Expr =
        if n < 0 then invalidArg (nameof n) "Derivative order n must be >= 0."
        let vName = match varSym with Sym s -> s | _ -> "x"
        let rec loop k cur =
            if k = 0 then canonicalRatExpr varSym cur
            else loop (k - 1) (diff1 vName cur)
        loop n expr

    /// Indefinite integral (antiderivative) int f(x) dx on the manifold:
    /// decomposes rational and polynomial expressions via Ostrogradsky-Hermite reduction into
    /// ExactRationalAntiderivative + RemainingSquareFreeLogPart.
    let IntegrateIndefinite (varSym: Expr) (expr: Expr) : Expr * Expr =
        let vName = match varSym with Sym s -> s | _ -> "x"
        let (num, den) = toRatFuncPoly vName expr
        let ((rNum, rDen), (sNum, sDen)) = hermiteReduce (num, den)
        (simplify (Div(polyToExpr varSym rNum, polyToExpr varSym rDen)),
         simplify (Div(polyToExpr varSym sNum, polyToExpr varSym sDen)))

    /// Unified Integrate operator (ADR-0001 §3.2):
    /// - Integrate x f           -> indefinite antiderivative F(x) = int f(x) dx (satisfying D 1 x (Integrate x f) == canonicalRatExpr x f!)
    /// - Integrate (x, a, b) f   -> definite integral int_a^b f(x) dx = F(b) - F(a) on P^1 (including Infinity = [1 : 0])
    type IntegrateHelper = IntegrateHelper with
        static member inline Run(varSym: Expr, expr: Expr) : Expr =
            let vName = match varSym with Sym s -> s | _ -> "x"
            let (ratPart, sqFreePart) = IntegrateIndefinite varSym expr
            match sqFreePart with
            | Rat q when qIsZero q -> ratPart
            | _ -> simplify (Add(ratPart, IntOf(vName, sqFreePart)))

        static member inline Run((varSym: Expr, a: Expr, b: Expr), expr: Expr) : Expr =
            let (ratPart, _) = IntegrateIndefinite varSym expr
            let evalLim pt =
                match pt with
                | InfPoint ->
                    // At projective infinity [1 : 0] in P^1, a proper rational antiderivative P(x)/Q(x) with deg P < deg Q vanishes
                    let vName = match varSym with Sym s -> s | _ -> "x"
                    let (n, d) = toRatFuncPoly vName ratPart
                    if n.Length < d.Length then Rat qZero
                    elif n.Length = d.Length && n.Length > 0 then Rat(qDiv n.[n.Length - 1] d.[d.Length - 1])
                    else InfPoint
                | finitePt -> substitute varSym finitePt ratPart
            simplify (Sub(evalLim b, evalLim a))

        static member inline Run((varSym: Expr, a: int, b: int), expr: Expr) : Expr =
            IntegrateHelper.Run((varSym, Expr.FromInt a, Expr.FromInt b), expr)

        static member inline Run((varSym: Expr, a: int, b: Expr), expr: Expr) : Expr =
            IntegrateHelper.Run((varSym, Expr.FromInt a, b), expr)

    let inline Integrate spec expr : Expr =
        ((^spec or IntegrateHelper) : (static member Run: ^spec * Expr -> Expr) (spec, expr))

    // =========================================================================
    // Output Functor pi_{M -> T}: Project<Q>, Project<R>, Project<C> (ADR-0001 §3.3)
    // =========================================================================

    /// Evaluates a constant/numeric Expr on the division-free Gaussian/Radical manifold into C = Q(i) and R brackets.
    let rec private evalToComplexBracket (expr: Expr) : (R * R) =
        let rFromQ (q: Q) = R(q.Num, q.Den, q.Num, q.Den)
        let rAdd (a: R) (b: R) = R(a.PL * b.QL + b.PL * a.QL, a.QL * b.QL, a.PR * b.QR + b.PR * a.QR, a.QR * b.QR)
        let rSub (a: R) (b: R) = R(a.PL * b.QR - b.PR * a.QL, a.QL * b.QR, a.PR * b.QL - b.PL * a.QR, a.QR * b.QL)
        let rNeg (a: R) = R(-a.PR, a.QR, -a.PL, a.QL)
        let rMul (a: R) (b: R) =
            let p1 = Q(a.PL * b.PL, a.QL * b.QL)
            let p2 = Q(a.PL * b.PR, a.QL * b.QR)
            let p3 = Q(a.PR * b.PL, a.QR * b.QL)
            let p4 = Q(a.PR * b.PR, a.QR * b.QR)
            let qLe (u: Q) (v: Q) = u.Num * v.Den <= v.Num * u.Den
            let ps = [ p1; p2; p3; p4 ]
            let minP = ps |> List.reduce (fun u v -> if qLe u v then u else v)
            let maxP = ps |> List.reduce (fun u v -> if qLe u v then v else u)
            R(minP.Num, minP.Den, maxP.Num, maxP.Den)
        let rZero = rFromQ qZero
        match simplify expr with
        | Rat q -> (rFromQ q, rZero)
        | ImagUnit -> (rZero, rFromQ qOne)
        | Neg u ->
            let (re, im) = evalToComplexBracket u
            (rNeg re, rNeg im)
        | Add(a, b) ->
            let (reA, imA) = evalToComplexBracket a
            let (reB, imB) = evalToComplexBracket b
            (rAdd reA reB, rAdd imA imB)
        | Sub(a, b) ->
            let (reA, imA) = evalToComplexBracket a
            let (reB, imB) = evalToComplexBracket b
            (rSub reA reB, rSub imA imB)
        | Mul(a, b) ->
            let (reA, imA) = evalToComplexBracket a
            let (reB, imB) = evalToComplexBracket b
            (rSub (rMul reA reB) (rMul imA imB), rAdd (rMul reA imB) (rMul imA reB))
        | Div(a, b) ->
            // Division on the manifold via ProjectiveInverse: (a * conj(b)) / |b|^2
            let (reA, imA) = evalToComplexBracket a
            let (reB, imB) = evalToComplexBracket b
            let normSq = rAdd (rMul reB reB) (rMul imB imB)
            let invNorm = R(normSq.QR, normSq.PR, normSq.QL, normSq.PL)
            let numRe = rAdd (rMul reA reB) (rMul imA imB)
            let numIm = rSub (rMul imA reB) (rMul reA imB)
            (rMul numRe invNorm, rMul numIm invNorm)
        | Pow(Rat baseQ, Rat expQ) ->
            let br = ManifoldCore.rationalPowerBracket baseQ.Num baseQ.Den (int expQ.Num) (int expQ.Den) 6
            (br, rZero)
        | other ->
            invalidOp $"Cannot project symbolic expression '{other}' without substituting free variables."

    /// Output functor Project<'TTarget> (with a single target sort parameter: Project<Q>, Project<R>, or Project<C>) (ADR-0001 §3.3).
    let Project<'TTarget> (expr: Expr) : 'TTarget =
        let t = typeof<'TTarget>
        if t = typeof<Q> then
            match simplify expr with
            | Rat q -> box q :?> 'TTarget
            | other ->
                let (re, _) = evalToComplexBracket other
                box re.Upper :?> 'TTarget
        elif t = typeof<R> then
            let (re, _) = evalToComplexBracket expr
            box re :?> 'TTarget
        elif t = typeof<C> then
            let (re, im) = evalToComplexBracket expr
            box (C(re.Upper, im.Upper)) :?> 'TTarget
        else
            invalidArg "TTarget" $"Unsupported projection target type '{t.Name}'. Expected Q, R, or C."
