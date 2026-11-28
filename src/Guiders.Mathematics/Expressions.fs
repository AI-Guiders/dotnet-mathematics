namespace Guiders.Mathematics

open System
open System.Numerics
open Guiders.Mathematics.ManifoldCalculus

/// Unified mathematical object and expression type on the external T-layer (ADR-0001 & ADR-0002).
/// Supports arbitrary variables (x_1, ..., x_d), rational powers x ^ (m / n) (e.g. 2 ^ (1 / 2)),
/// imaginary unit I, projective Infinity = [1 : 0], and automatic lifting to the manifold M_inf.
type Expr =
    | Rat of Q
    | PiConst
    | EulerEConst
    | ImagUnit
    | InfPoint
    | Sym of string
    | Add of Expr * Expr
    | Sub of Expr * Expr
    | Neg of Expr
    | Mul of Expr * Expr
    | Div of Expr * Expr
    | Pow of Expr * Expr
    | Func1 of string * Expr
    | Func2 of string * Expr * Expr
    | IntOf of string * Expr

    static member FromInt(n: int) = Rat(qFromInt (int64 n))
    static member FromInt64(n: int64) = Rat(qFromInt n)

    // Expr op Expr
    static member (+) (a: Expr, b: Expr) = Add(a, b)
    static member (-) (a: Expr, b: Expr) = Sub(a, b)
    static member (~-) (a: Expr) = Neg(a)
    static member (*) (a: Expr, b: Expr) = Mul(a, b)
    static member (/) (a: Expr, b: Expr) = Div(a, b)

    // int op Expr and Expr op int
    static member (+) (a: int, b: Expr) = Add(Expr.FromInt a, b)
    static member (+) (a: Expr, b: int) = Add(a, Expr.FromInt b)
    static member (-) (a: int, b: Expr) = Sub(Expr.FromInt a, b)
    static member (-) (a: Expr, b: int) = Sub(a, Expr.FromInt b)
    static member (*) (a: int, b: Expr) = Mul(Expr.FromInt a, b)
    static member (*) (a: Expr, b: int) = Mul(a, Expr.FromInt b)
    static member (/) (a: int, b: Expr) = Div(Expr.FromInt a, b)
    static member (/) (a: Expr, b: int) = Div(a, Expr.FromInt b)

/// Sparse multivariate polynomial ring Q[x_1, ..., x_d] for arbitrary number of variables (ADR-0002 §2).
module MultiPoly =

    /// A monomial x_{i_1}^{a_1} ... x_{i_k}^{a_k} represented as a map of variable names to positive exponents.
    type Monomial = Map<string, int>

    /// A sparse multivariate polynomial sum c_alpha * x^alpha over Q.
    type PolyN = Map<Monomial, Q>

    let emptyMono : Monomial = Map.empty
    let zeroPoly : PolyN = Map.empty
    let constPoly (c: Q) : PolyN = if qIsZero c then Map.empty else Map.ofList [ (emptyMono, c) ]
    let onePoly : PolyN = constPoly qOne
    let varPoly (name: string) : PolyN = Map.ofList [ (Map.ofList [ (name, 1) ], qOne) ]

    let monoMul (m1: Monomial) (m2: Monomial) : Monomial =
        (m1, m2)
        ||> Map.fold (fun acc k v ->
            let nv = (Map.tryFind k acc |> Option.defaultValue 0) + v
            if nv = 0 then Map.remove k acc else Map.add k nv acc)

    let monoGcd (m1: Monomial) (m2: Monomial) : Monomial =
        m1
        |> Map.fold (fun acc k v1 ->
            match Map.tryFind k m2 with
            | Some v2 ->
                let mv = min v1 v2
                if mv > 0 then Map.add k mv acc else acc
            | None -> acc) Map.empty

    let monoDiv (m1: Monomial) (m2: Monomial) : Monomial =
        m2
        |> Map.fold (fun acc k v2 ->
            let v1 = Map.tryFind k acc |> Option.defaultValue 0
            let dv = v1 - v2
            if dv <= 0 then Map.remove k acc else Map.add k dv acc) m1

    let add (p1: PolyN) (p2: PolyN) : PolyN =
        (p1, p2)
        ||> Map.fold (fun acc m c ->
            let cur = Map.tryFind m acc |> Option.defaultValue qZero
            let s = qAdd cur c
            if qIsZero s then Map.remove m acc else Map.add m s acc)

    let neg (p: PolyN) : PolyN =
        p |> Map.map (fun _ c -> qNeg c)

    let sub (p1: PolyN) (p2: PolyN) : PolyN =
        add p1 (neg p2)

    let mul (p1: PolyN) (p2: PolyN) : PolyN =
        let mutable res = zeroPoly
        for KeyValue(m1, c1) in p1 do
            for KeyValue(m2, c2) in p2 do
                let m = monoMul m1 m2
                let c = qMul c1 c2
                let cur = Map.tryFind m res |> Option.defaultValue qZero
                let s = qAdd cur c
                res <- if qIsZero s then Map.remove m res else Map.add m s res
        res

    let pow (p: PolyN) (n: int) : PolyN =
        let mutable acc = onePoly
        for _ in 1 .. n do
            acc <- mul acc p
        acc

    /// Factors out the common monomial GCD across all terms of num and den, and normalizes constant polynomials.
    let reduceCommonMonomial (num: PolyN, den: PolyN) : PolyN * PolyN =
        if Map.isEmpty den then raise (DivideByZeroException("Multivariate denominator is zero."))
        elif Map.isEmpty num then (zeroPoly, onePoly)
        else
            let allMonos =
                seq {
                    for KeyValue(m, _) in num do yield m
                    for KeyValue(m, _) in den do yield m
                }
                |> Seq.toList
            let commonM =
                match allMonos with
                | [] -> emptyMono
                | h :: tl -> tl |> List.fold monoGcd h
            let stripMono (p: PolyN) =
                p |> Map.toList |> List.map (fun (m, c) -> (monoDiv m commonM, c)) |> Map.ofList
            let nStripped = stripMono num
            let dStripped = stripMono den
            // If denominator is a single monomial term c * x^alpha, divide coefficients by c
            if dStripped.Count = 1 then
                let (dm, dc) = dStripped |> Map.toSeq |> Seq.head
                if Map.isEmpty dm then
                    (nStripped |> Map.map (fun _ c -> qDiv c dc), onePoly)
                else
                    (nStripped |> Map.map (fun _ c -> qDiv c dc), Map.ofList [ (dm, qOne) ])
            elif nStripped = dStripped then
                (onePoly, onePoly)
            else
                (nStripped, dStripped)

[<AutoOpen>]
module Operators =

    /// Default symbolic variables and constructor for arbitrary variables x_1, ..., x_d (ADR-0002 §2.1).
    let var (name: string) = Sym name
    let vars (prefix: string) (count: int) = [ for i in 1 .. count -> Sym $"{prefix}{i}" ]

    let x = Sym "x"
    let y = Sym "y"
    let z = Sym "z"
    let t = Sym "t"
    let pi = PiConst
    let Pi = PiConst
    let e = EulerEConst
    let E = EulerEConst
    let I = ImagUnit
    let Infinity = InfPoint

    // Trigonometric, inverse trigonometric, hyperbolic, exponential, and logarithmic operators on the manifold
    let sin (u: Expr) = Func1("sin", u)
    let cos (u: Expr) = Func1("cos", u)
    let tan (u: Expr) = Func1("tan", u)
    let tg (u: Expr)  = Func1("tan", u)
    let cot (u: Expr) = Func1("cot", u)
    let ctg (u: Expr) = Func1("cot", u)
    let atan (u: Expr) = Func1("atan", u)
    let arctg (u: Expr) = Func1("atan", u)
    let acot (u: Expr) = Func1("acot", u)
    let arcctg (u: Expr) = Func1("acot", u)
    let atan2 (yVal: Expr) (xVal: Expr) = Func2("atan2", yVal, xVal)

    let sh (u: Expr) = Func1("sh", u)
    let sinh (u: Expr) = Func1("sh", u)
    let ch (u: Expr) = Func1("ch", u)
    let cosh (u: Expr) = Func1("ch", u)
    let th (u: Expr) = Func1("th", u)
    let tanh (u: Expr) = Func1("th", u)
    let cth (u: Expr) = Func1("cth", u)
    let coth (u: Expr) = Func1("cth", u)
    let atanh (u: Expr) = Func1("atanh", u)
    let acoth (u: Expr) = Func1("acoth", u)

    let exp (u: Expr) = Func1("exp", u)
    let ln (u: Expr) = Func1("ln", u)
    let lg (u: Expr) = Func1("lg", u)
    let log (baseExpr: Expr) (argExpr: Expr) = Func2("log", baseExpr, argExpr)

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
        | Rat _ | PiConst | EulerEConst | ImagUnit | InfPoint | Sym _ -> expr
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
        | Func1(name, arg) ->
            let sArg = simplify arg
            match name, sArg with
            | ("sin" | "tan" | "sh" | "th" | "atan" | "atanh"), Rat q when qIsZero q -> Rat qZero
            | ("cos" | "ch" | "exp"), Rat q when qIsZero q -> Rat qOne
            | "ln", Rat q when qEq q qOne -> Rat qZero
            | "ln", EulerEConst -> Rat qOne
            | "ln", Pow(EulerEConst, p) -> p
            | "ln", Func1("exp", u) -> u
            | "exp", Func1("ln", u) -> u
            | "lg", Rat q when qEq q qOne -> Rat qZero
            | "lg", Rat q when q.Den = BigInteger.One && q.Num = 10I -> Rat qOne
            | "lg", Rat q when q.Den = BigInteger.One && q.Num = 100I -> Expr.FromInt 2
            | "lg", Rat q when q.Den = BigInteger.One && q.Num = 1000I -> Expr.FromInt 3
            | "lg", Pow(Rat b, p) when b.Den = BigInteger.One && b.Num = 10I -> p
            | _ -> Func1(name, sArg)
        | Func2(name, a, b) ->
            let sa, sb = simplify a, simplify b
            match name, sa, sb with
            | "log", _, Rat qb when qEq qb qOne -> Rat qZero
            | "log", ba, bb when ba = bb -> Rat qOne
            | "log", ba, Pow(bb, p) when ba = bb -> p
            | "log", Rat ba, Rat bb when ba.Den = BigInteger.One && bb.Den = BigInteger.One && ba.Num > BigInteger.One ->
                // Check if bb.Num is an exact integer power of ba.Num
                let mutable cur = BigInteger.One
                let mutable k = 0
                while cur < bb.Num do
                    cur <- cur * ba.Num
                    k <- k + 1
                if cur = bb.Num then Expr.FromInt k else Func2(name, sa, sb)
            | "atan2", Rat yq, Rat xq ->
                Rat(Q(ManifoldCore.atan2L1RingQ 128I yq.Num xq.Num, BigInteger.One))
            | _ -> Func2(name, sa, sb)
        | IntOf(v, g) ->
            match simplify g with
            | Rat q when qIsZero q -> Rat qZero
            | sg -> IntOf(v, sg)

    /// Converts a multivariate expression into a pair of sparse multivariate polynomials (Num, Den) in Q[x_1, ..., x_d].
    let rec toMultiRatPoly (expr: Expr) : MultiPoly.PolyN * MultiPoly.PolyN =
        match simplify expr with
        | Rat q -> (MultiPoly.constPoly q, MultiPoly.onePoly)
        | Sym s -> (MultiPoly.varPoly s, MultiPoly.onePoly)
        | Neg u ->
            let (n, d) = toMultiRatPoly u
            (MultiPoly.neg n, d)
        | Add(a, b) ->
            let (na, da) = toMultiRatPoly a
            let (nb, db) = toMultiRatPoly b
            MultiPoly.reduceCommonMonomial (MultiPoly.add (MultiPoly.mul na db) (MultiPoly.mul nb da), MultiPoly.mul da db)
        | Sub(a, b) ->
            let (na, da) = toMultiRatPoly a
            let (nb, db) = toMultiRatPoly b
            MultiPoly.reduceCommonMonomial (MultiPoly.sub (MultiPoly.mul na db) (MultiPoly.mul nb da), MultiPoly.mul da db)
        | Mul(a, b) ->
            let (na, da) = toMultiRatPoly a
            let (nb, db) = toMultiRatPoly b
            MultiPoly.reduceCommonMonomial (MultiPoly.mul na nb, MultiPoly.mul da db)
        | Div(a, b) ->
            let (na, da) = toMultiRatPoly a
            let (nb, db) = toMultiRatPoly b
            MultiPoly.reduceCommonMonomial (MultiPoly.mul na db, MultiPoly.mul da nb)
        | Pow(a, Rat q) when q.Den = BigInteger.One ->
            let (na, da) = toMultiRatPoly a
            let e = int q.Num
            if e >= 0 then
                MultiPoly.reduceCommonMonomial (MultiPoly.pow na e, MultiPoly.pow da e)
            else
                MultiPoly.reduceCommonMonomial (MultiPoly.pow da (-e), MultiPoly.pow na (-e))
        | Func1(fname, Sym s) ->
            // Projective Weierstrass & Gudermann-Minkowski lift onto homogeneous (c_s, s_s) in Q[c_s, s_s]:
            let cP = MultiPoly.varPoly $"__c_{s}"
            let sP = MultiPoly.varPoly $"__s_{s}"
            let c2 = MultiPoly.mul cP cP
            let s2 = MultiPoly.mul sP sP
            let twoCS = MultiPoly.mul (MultiPoly.constPoly (qFromInt 2L)) (MultiPoly.mul cP sP)
            let c2PlusS2 = MultiPoly.add c2 s2
            let c2MinusS2 = MultiPoly.sub c2 s2
            match fname with
            | "cos" -> (c2MinusS2, c2PlusS2)
            | "sin" -> (twoCS, c2PlusS2)
            | "tan" -> (sP, cP)
            | "cot" -> (cP, sP)
            | "ch"  -> (c2PlusS2, c2MinusS2)
            | "sh"  -> (twoCS, c2MinusS2)
            | "th"  -> (twoCS, c2PlusS2)
            | "cth" -> (c2PlusS2, twoCS)
            | _ -> invalidOp $"Function '{fname}' is not a rational Weierstrass/Gudermann lift."
        | other ->
            invalidOp $"Expression '{other}' contains non-polynomial radical/transcendental nodes."

    let multiPolyToExpr (p: MultiPoly.PolyN) : Expr =
        if Map.isEmpty p then Rat qZero
        else
            let mutable acc = Rat qZero
            for KeyValue(mono, coeff) in p do
                let mutable term = Rat coeff
                for KeyValue(vName, expVal) in mono do
                    let vFactor = if expVal = 1 then Sym vName else Pow(Sym vName, Expr.FromInt expVal)
                    term <- simplify (Mul(term, vFactor))
                acc <- simplify (Add(acc, term))
            acc

    let private hasInternalLiftVars (p: MultiPoly.PolyN) : bool =
        p |> Map.exists (fun mono _ -> mono |> Map.exists (fun k _ -> k.StartsWith("__c_") || k.StartsWith("__s_")))

    /// Canonically simplifies a multivariate rational expression in Q(x_1, ..., x_d)
    /// (including automatic Weierstrass/Gudermann-Minkowski invariant reduction ch^2 - sh^2 = 1, cos^2 + sin^2 = 1, tg*ctg = 1, th*cth = 1!).
    let canonicalMultiExpr (expr: Expr) : Expr =
        try
            let (n, d) = toMultiRatPoly expr
            if hasInternalLiftVars n || hasInternalLiftVars d then
                simplify expr
            else
                simplify (Div(multiPolyToExpr n, multiPolyToExpr d))
        with _ ->
            simplify expr

    /// Substitutes variable varSym with replacement in expr (with automatic multivariate monomial cancellation, e.g. -y^5 / y^4 -> -y).
    let rec substitute (varSym: Expr) (replacement: Expr) (expr: Expr) : Expr =
        let vName = match varSym with Sym s -> s | _ -> "x"
        let rec walk e =
            match e with
            | Sym s when s = vName -> replacement
            | Rat _ | PiConst | EulerEConst | ImagUnit | InfPoint | Sym _ -> e
            | Neg u -> Neg(walk u)
            | Add(a, b) -> Add(walk a, walk b)
            | Sub(a, b) -> Sub(walk a, walk b)
            | Mul(a, b) -> Mul(walk a, walk b)
            | Div(a, b) -> Div(walk a, walk b)
            | Pow(a, b) -> Pow(walk a, walk b)
            | Func1(fn, u) -> Func1(fn, walk u)
            | Func2(fn, a, b) -> Func2(fn, walk a, walk b)
            | IntOf(v, g) -> if v = vName then IntOf(v, g) else IntOf(v, walk g)
        canonicalMultiExpr (walk expr)

    /// Substitutes multiple variables [(x_1, v_1); (x_2, v_2); ...] simultaneously.
    let substituteAll (bindings: (Expr * Expr) list) (expr: Expr) : Expr =
        bindings |> List.fold (fun cur (v, rep) -> substitute v rep cur) expr

    /// First algebraic derivative D^1 with respect to vName.
    let rec private diff1 (vName: string) (expr: Expr) : Expr =
        match expr with
        | Rat _ | PiConst | EulerEConst | ImagUnit | InfPoint -> Rat qZero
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
        | Pow(EulerEConst, u) ->
            simplify (Mul(Pow(EulerEConst, u), diff1 vName u))
        | Pow(u, expExpr) ->
            let du = diff1 vName u
            simplify (Mul(Mul(expExpr, Pow(u, simplify (Sub(expExpr, Rat qOne)))), du))
        | Func1(fname, u) ->
            let du = diff1 vName u
            let dOuter =
                match fname with
                | "sin"   -> Func1("cos", u)
                | "cos"   -> Neg(Func1("sin", u))
                | "tan"   -> Div(Rat qOne, Pow(Func1("cos", u), Expr.FromInt 2))
                | "cot"   -> Neg(Div(Rat qOne, Pow(Func1("sin", u), Expr.FromInt 2)))
                | "atan"  -> Div(Rat qOne, Add(Rat qOne, Pow(u, Expr.FromInt 2)))
                | "acot"  -> Neg(Div(Rat qOne, Add(Rat qOne, Pow(u, Expr.FromInt 2))))
                | "sh"    -> Func1("ch", u)
                | "ch"    -> Func1("sh", u)
                | "th"    -> Div(Rat qOne, Pow(Func1("ch", u), Expr.FromInt 2))
                | "cth"   -> Neg(Div(Rat qOne, Pow(Func1("sh", u), Expr.FromInt 2)))
                | "atanh" -> Div(Rat qOne, Sub(Rat qOne, Pow(u, Expr.FromInt 2)))
                | "acoth" -> Div(Rat qOne, Sub(Rat qOne, Pow(u, Expr.FromInt 2)))
                | "exp"   -> Func1("exp", u)
                | "ln"    -> Div(Rat qOne, u)
                | "lg"    -> Div(Rat qOne, Mul(u, Func1("ln", Expr.FromInt 10)))
                | _       -> Rat qZero
            simplify (Mul(dOuter, du))
        | Func2("log", baseExpr, u) ->
            let du = diff1 vName u
            simplify (Div(du, Mul(u, Func1("ln", baseExpr))))
        | Func2("atan2", yVal, xVal) ->
            let dy = diff1 vName yVal
            let dx = diff1 vName xVal
            simplify (Div(Sub(Mul(xVal, dy), Mul(yVal, dx)), Add(Pow(xVal, Expr.FromInt 2), Pow(yVal, Expr.FromInt 2))))
        | Func2 _ -> Rat qZero
        | IntOf(v, g) ->
            if v = vName then simplify g
            else simplify (IntOf(v, diff1 vName g))

    /// Embedding functor iota_{T -> M}: converts a univariate rational Expr in varSym into (P(x), Q(x)) over Q[x].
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

    let canonicalRatExpr (varSym: Expr) (expr: Expr) : Expr =
        let vName = match varSym with Sym s -> s | _ -> "x"
        try
            let (n, d) = toRatFuncPoly vName expr
            simplify (Div(polyToExpr varSym n, polyToExpr varSym d))
        with _ ->
            canonicalMultiExpr expr

    /// Prefix n-th order partial derivative operator D n varSym expr (ADR-0001 & ADR-0002).
    let D (n: int) (varSym: Expr) (expr: Expr) : Expr =
        if n < 0 then invalidArg (nameof n) "Derivative order n must be >= 0."
        let vName = match varSym with Sym s -> s | _ -> "x"
        let rec loop k cur =
            if k = 0 then canonicalRatExpr varSym cur
            else loop (k - 1) (diff1 vName cur)
        loop n expr

    /// Sequential partial derivative operator DSeq [(x, n1); (y, n2); ...] expr
    /// applying partial derivatives strictly in the specified left-to-right order without sorting variables (ADR-0002 §2.3).
    let DSeq (steps: (Expr * int) list) (expr: Expr) : Expr =
        steps |> List.fold (fun cur (v, ord) -> D ord v cur) expr

    /// Mixed partial derivative commutator [D_x, D_y] f = D_x(D_y f) - D_y(D_x f).
    let CommutatorD (varX: Expr) (varY: Expr) (expr: Expr) : Expr =
        canonicalMultiExpr (Sub(D 1 varX (D 1 varY expr), D 1 varY (D 1 varX expr)))

    /// Directional mixed partial derivative at origin (0, 0) for singular rational functions like Peano's counterexample
    /// f(x, y) = x*y*(x^2 - y^2)/(x^2 + y^2):
    /// first differentiates with respect to firstVar, restricts along firstVar = 0, then differentiates with respect to secondVar at secondVar = 0.
    let DirectionalMixedDAtOrigin (firstVar: Expr) (secondVar: Expr) (expr: Expr) : Expr =
        let dFirst = D 1 firstVar expr
        let restricted = substitute firstVar (Expr.FromInt 0) dFirst
        let dSecond = D 1 secondVar restricted
        substitute secondVar (Expr.FromInt 0) dSecond

    let IntegrateIndefinite (varSym: Expr) (expr: Expr) : Expr * Expr =
        let vName = match varSym with Sym s -> s | _ -> "x"
        let (num, den) = toRatFuncPoly vName expr
        let ((rNum, rDen), (sNum, sDen)) = hermiteReduce (num, den)
        (simplify (Div(polyToExpr varSym rNum, polyToExpr varSym rDen)),
         simplify (Div(polyToExpr varSym sNum, polyToExpr varSym sDen)))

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
        match canonicalMultiExpr expr with
        | Rat q -> (rFromQ q, rZero)
        | PiConst -> (ManifoldCore.piBracketQ 128I 32, rZero)
        | EulerEConst -> (R(193I, 71I, 2721I, 1001I), rZero)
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
        | Func1(fname, Rat q) ->
            let qPer = 128I
            let phi = q.Num / q.Den
            let w = ManifoldCore.toWeierstrassQ qPer 1I phi
            match fname with
            | "cos" -> (rFromQ (Q(w.X, w.R)), rZero)
            | "sin" -> (rFromQ (Q(w.Y, w.R)), rZero)
            | "tan" ->
                let p = ManifoldCore.tanPairQ qPer phi
                (rFromQ (Q(p.U, p.V)), rZero)
            | "cot" ->
                let p = ManifoldCore.cotPairQ qPer phi
                (rFromQ (Q(p.U, p.V)), rZero)
            | "ch" ->
                let p = ManifoldCore.chPairQ qPer phi
                (rFromQ (Q(p.U, p.V)), rZero)
            | "sh" ->
                let p = ManifoldCore.shPairQ qPer phi
                (rFromQ (Q(p.U, p.V)), rZero)
            | "th" ->
                let p = ManifoldCore.thPairQ qPer phi
                (rFromQ (Q(p.U, p.V)), rZero)
            | "cth" ->
                let p = ManifoldCore.cthPairQ qPer phi
                (rFromQ (Q(p.U, p.V)), rZero)
            | "atan" ->
                (rFromQ (Q(ManifoldCore.atanL1Q qPer q.Num q.Den, BigInteger.One)), rZero)
            | "acot" ->
                (rFromQ (Q(ManifoldCore.acotL1Q qPer q.Num q.Den, BigInteger.One)), rZero)
            | "atanh" ->
                let p = ManifoldCore.atanhCayley q.Num q.Den
                (rFromQ (Q(p.U, p.V)), rZero)
            | "acoth" ->
                let p = ManifoldCore.acothCayley q.Num q.Den
                (rFromQ (Q(p.U, p.V)), rZero)
            | _ -> invalidOp $"Cannot project function '{fname}({q})'."
        | other ->
            invalidOp $"Cannot project symbolic expression '{other}' without substituting free variables."

    let Project<'TTarget> (expr: Expr) : 'TTarget =
        let t = typeof<'TTarget>
        if t = typeof<Q> then
            match canonicalMultiExpr expr with
            | Rat q -> box q :?> 'TTarget
            | PiConst -> box (ManifoldCore.piHuygensSnelliusRatQ 3 128I 16) :?> 'TTarget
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
