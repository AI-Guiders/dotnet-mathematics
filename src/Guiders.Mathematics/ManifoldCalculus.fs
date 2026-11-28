namespace Guiders.Mathematics

open System
open System.Numerics

/// Pole-free quotient derivative towers, Stirling-Pochhammer basis conversion,
/// Cavalieri-Lagrange dual-ring differentiation, Ostrogradsky-Hermite reduction,
/// and Infinite-Dimensional Hilbert Space Stieltjes-Padé Operator Resolvents (ADR-0001).
module ManifoldCalculus =

    /// Exact rational arithmetic helpers on Q.
    let qZero = Q(BigInteger.Zero, BigInteger.One)
    let qOne  = Q(BigInteger.One, BigInteger.One)
    let qFromInt (n: int64) = Q(BigInteger(n), BigInteger.One)
    let qAdd (a: Q) (b: Q) = Q(a.Num * b.Den + b.Num * a.Den, a.Den * b.Den)
    let qSub (a: Q) (b: Q) = Q(a.Num * b.Den - b.Num * a.Den, a.Den * b.Den)
    let qNeg (a: Q) = Q(-a.Num, a.Den)
    let qMul (a: Q) (b: Q) = Q(a.Num * b.Num, a.Den * b.Den)
    let qDiv (a: Q) (b: Q) = Q(a.Num * b.Den, a.Den * b.Num)
    let qIsZero (a: Q) = a.Num.IsZero
    let qEq (a: Q) (b: Q) = (a.Num * b.Den) = (b.Num * a.Den)

    /// Pole-free quotient derivative tower D^n(f / g)(x) = (N_n(x) : G_n(x)) (Theorems 38 & 39 in ProjectiveFieldCalculus.lean):
    /// N_0(x) = f(x), N_{k+1}(x) = N_k(x+1)*g(x) - N_k(x)*g(x+k+1), G_n(x) = prod_{j=0}^n g(x+j).
    let quotientDerivTower (f: int64 -> BigInteger) (g: int64 -> BigInteger) (order: int) : (int64 -> BigInteger) * (int64 -> BigInteger) =
        if order < 0 then invalidArg (nameof order) "Order must be >= 0."
        let mutable curNum = f
        for k in 0 .. order - 1 do
            let prev = curNum
            let shift = int64 (k + 1)
            curNum <- fun x -> prev (x + 1L) * g x - prev x * g (x + shift)
        let curDen (x: int64) =
            let mutable prod = BigInteger.One
            for j in 0 .. order do
                prod <- prod * g (x + int64 j)
            prod
        (curNum, curDen)

    /// Falling factorial x^{\underline{k}} = x(x-1)...(x-k+1).
    let fallingFactorial (x: BigInteger) (k: int) : BigInteger =
        let mutable prod = BigInteger.One
        for j in 0 .. k - 1 do
            prod <- prod * (x - BigInteger(j))
        prod

    /// Stirling numbers of the second kind S(n, k) converting standard powers x^n = sum_{k=0}^n S(n, k) x^{\underline{k}}
    /// automatically under the hood into the Pochhammer falling-factorial basis!
    let rec stirling2 (n: int) (k: int) : BigInteger =
        if n = 0 && k = 0 then BigInteger.One
        elif n <= 0 || k <= 0 || k > n then BigInteger.Zero
        elif k = 1 || k = n then BigInteger.One
        else BigInteger(k) * stirling2 (n - 1) k + stirling2 (n - 1) (k - 1)

    /// Converts standard monomial coefficients [a_0; a_1; ...; a_m] (sum a_n x^n)
    /// into Pochhammer falling-factorial coefficients [c_0; c_1; ...; c_m] (sum c_k x^{\underline{k}}).
    let monomialToPochhammer (monoCoeffs: Q array) : Q array =
        let m = monoCoeffs.Length
        let poch = Array.create m qZero
        for n in 0 .. m - 1 do
            if not (qIsZero monoCoeffs.[n]) then
                for k in 0 .. n do
                    let s = Q(stirling2 n k, BigInteger.One)
                    poch.[k] <- qAdd poch.[k] (qMul monoCoeffs.[n] s)
        poch

    /// Exact discrete sum sum_{x=0}^{upper-1} P(x) of a polynomial P(x) = sum a_n x^n
    /// via automatic Stirling-Pochhammer basis conversion and sum_{x=0}^{N-1} x^{\underline{k}} = N^{\underline{k+1}} / (k + 1).
    let discreteIntegratePoly (monoCoeffs: Q array) (upper: BigInteger) : Q =
        let poch = monomialToPochhammer monoCoeffs
        let mutable acc = qZero
        for k in 0 .. poch.Length - 1 do
            if not (qIsZero poch.[k]) then
                let term = Q(fallingFactorial upper (k + 1), BigInteger(k + 1))
                acc <- qAdd acc (qMul poch.[k] term)
        acc

    // =========================================================================
    // Polynomial Algebra over Q[x] for Cavalieri-Lagrange Dual-Ring Calculus,
    // Ostrogradsky-Hermite Reduction, and Stieltjes-Padé Operator Resolvents
    // =========================================================================

    let trimPoly (coeffs: Q array) : Q array =
        let mutable last = coeffs.Length - 1
        while last >= 0 && qIsZero coeffs.[last] do
            last <- last - 1
        if last < 0 then [||] else coeffs.[0 .. last]

    let polyZero : Q array = [||]
    let polyOne  : Q array = [| qOne |]
    let polyX    : Q array = [| qZero; qOne |]
    let polyConst (c: Q) : Q array = if qIsZero c then [||] else [| c |]

    let polyDeg (p: Q array) : int = p.Length - 1

    let polyAdd (a: Q array) (b: Q array) : Q array =
        let len = max a.Length b.Length
        let res = Array.init len (fun i ->
            let ca = if i < a.Length then a.[i] else qZero
            let cb = if i < b.Length then b.[i] else qZero
            qAdd ca cb)
        trimPoly res

    let polySub (a: Q array) (b: Q array) : Q array =
        let len = max a.Length b.Length
        let res = Array.init len (fun i ->
            let ca = if i < a.Length then a.[i] else qZero
            let cb = if i < b.Length then b.[i] else qZero
            qSub ca cb)
        trimPoly res

    let polyNeg (a: Q array) : Q array =
        a |> Array.map qNeg

    let polyMul (a: Q array) (b: Q array) : Q array =
        if a.Length = 0 || b.Length = 0 then [||]
        else
            let res = Array.create (a.Length + b.Length - 1) qZero
            for i in 0 .. a.Length - 1 do
                if not (qIsZero a.[i]) then
                    for j in 0 .. b.Length - 1 do
                        res.[i + j] <- qAdd res.[i + j] (qMul a.[i] b.[j])
            trimPoly res

    /// Cavalieri-Lagrange dual-ring derivative in Q[x][eps]/(eps^2) without limits h -> 0.
    let polyDeriv (p: Q array) : Q array =
        if p.Length <= 1 then [||]
        else
            Array.init (p.Length - 1) (fun i -> qMul p.[i + 1] (qFromInt (int64 (i + 1))))
            |> trimPoly

    let polyMonic (p: Q array) : Q array =
        let t = trimPoly p
        if t.Length = 0 then [||]
        else
            let lead = t.[t.Length - 1]
            t |> Array.map (fun c -> qDiv c lead)

    let polyDivRem (a: Q array) (b: Q array) : Q array * Q array =
        let tb = trimPoly b
        if tb.Length = 0 then raise (DivideByZeroException("Polynomial division by zero."))
        let ta = trimPoly a
        if ta.Length < tb.Length then ([||], ta)
        else
            let rem = Array.copy ta
            let qLen = ta.Length - tb.Length + 1
            let quot = Array.create qLen qZero
            let leadB = tb.[tb.Length - 1]
            let rDeg = tb.Length - 1
            for i = ta.Length - 1 downto rDeg do
                if not (qIsZero rem.[i]) then
                    let factor = qDiv rem.[i] leadB
                    let shift = i - rDeg
                    quot.[shift] <- factor
                    for j in 0 .. rDeg do
                        rem.[shift + j] <- qSub rem.[shift + j] (qMul factor tb.[j])
            (trimPoly quot, trimPoly rem)

    let polyGcd (a: Q array) (b: Q array) : Q array =
        let mutable u = trimPoly a
        let mutable v = trimPoly b
        while v.Length > 0 do
            let (_, r) = polyDivRem u v
            u <- v
            v <- r
        polyMonic u

    let polyExtGcd (a: Q array) (b: Q array) : Q array * Q array * Q array =
        let mutable oldR = trimPoly a
        let mutable r    = trimPoly b
        let mutable oldS = polyOne
        let mutable s    = polyZero
        let mutable oldT = polyZero
        let mutable t    = polyOne
        while r.Length > 0 do
            let (q, rem) = polyDivRem oldR r
            oldR <- r
            r <- rem
            let nextS = polySub oldS (polyMul q s)
            oldS <- s
            s <- nextS
            let nextT = polySub oldT (polyMul q t)
            oldT <- t
            t <- nextT
        if oldR.Length = 0 then ([||], [||], [||])
        else
            let lead = oldR.[oldR.Length - 1]
            let scale (p: Q array) = p |> Array.map (fun c -> qDiv c lead) |> trimPoly
            (scale oldR, scale oldS, scale oldT)

    let ratFuncReduce (num: Q array, den: Q array) : Q array * Q array =
        let tn = trimPoly num
        let td = trimPoly den
        if td.Length = 0 then raise (DivideByZeroException("Rational function denominator is zero."))
        if tn.Length = 0 then ([||], polyOne)
        else
            let g = polyGcd tn td
            let (nn, _) = if g.Length > 1 then polyDivRem tn g else (tn, [||])
            let (dd, _) = if g.Length > 1 then polyDivRem td g else (td, [||])
            let lead = dd.[dd.Length - 1]
            (nn |> Array.map (fun c -> qDiv c lead) |> trimPoly,
             dd |> Array.map (fun c -> qDiv c lead) |> trimPoly)

    let ratFuncAdd (n1: Q array, d1: Q array) (n2: Q array, d2: Q array) =
        ratFuncReduce (polyAdd (polyMul n1 d2) (polyMul n2 d1), polyMul d1 d2)

    let ratFuncDeriv (num: Q array, den: Q array) =
        ratFuncReduce (polySub (polyMul (polyDeriv num) den) (polyMul num (polyDeriv den)), polyMul den den)

    /// Ostrogradsky-Hermite algebraic reduction: decomposes int (A / D) dx = RationalPart + int (SqFreeNum / SqFreeDen) dx
    /// purely via polynomial GCD and Extended Bézout ExtGcd without numerical root-finding.
    let hermiteReduce (num: Q array, den: Q array) : (Q array * Q array) * (Q array * Q array) =
        let (n0, d0) = ratFuncReduce (num, den)
        let (polyQuot, remA) = polyDivRem n0 d0
        let polyInt =
            if polyQuot.Length = 0 then [||]
            else
                Array.init (polyQuot.Length + 1) (fun i ->
                    if i = 0 then qZero else qDiv polyQuot.[i - 1] (qFromInt (int64 i)))
                |> trimPoly
        let mutable ratPart = (polyInt, polyOne)
        let mutable a = remA
        let mutable d = d0
        let mutable keepLooping = true
        while keepLooping do
            let dMinus = polyGcd d (polyDeriv d)
            if dMinus.Length <= 1 then
                keepLooping <- false
            else
                let (dStar, _) = polyDivRem d dMinus
                let mutable m = 1
                let mutable cur = dMinus
                let mutable prev = dStar
                while cur.Length > 1 do
                    m <- m + 1
                    let next = polyGcd cur (polyDeriv cur)
                    let (pQuot, _) = polyDivRem cur next
                    prev <- pQuot
                    cur <- next
                let v = prev
                let mutable vPowM = polyOne
                for _ in 1 .. m do vPowM <- polyMul vPowM v
                let (vPowMMinus1, _) = polyDivRem vPowM v
                let (u, _) = polyDivRem d vPowM
                let coeffB = polyMul (polyConst (qFromInt (int64 (-(m - 1))))) (polyMul u (polyDeriv v))
                let (g, s, _) = polyExtGcd coeffB v
                let (asQuot, _) = polyDivRem (polyMul a s) g
                let (_, b) = polyDivRem asQuot v
                let (c, _) = polyDivRem (polySub a (polyMul b coeffB)) v
                ratPart <- ratFuncAdd ratPart (b, vPowMMinus1)
                a <- polySub c (polyMul (polyDeriv b) u)
                d <- polyMul u vPowMMinus1
        (ratPart, ratFuncReduce (a, d))

    /// Infinite-Dimensional Hilbert Space Stieltjes-Padé Projective Resolvent G_N(z) = (P_{N-1}(z) : Q_N(z)) on P^1(C)
    /// constructed from the first 2N operator power moments mu_k = <psi_0 | L^k | psi_0> (k = 0, ..., 2N-1) (ADR-0001 §1.3).
    /// Returns (P_{N-1}(z), Q_N(z), TotalSpectralWeightAtInfinity = mu_0).
    let stieltjesPadeResolvent (moments: Q array) : (Q array * Q array) * Q =
        if moments.Length < 2 || moments.Length % 2 <> 0 then
            invalidArg (nameof moments) "Expected 2N operator moments [mu_0; ...; mu_{2N-1}] with N >= 1."
        let n = moments.Length / 2
        // Solve Hankel system for denominator Q_N(z) = z^N + c_{N-1} z^{N-1} + ... + c_0:
        // sum_{j=0}^{N-1} mu_{i + j} * c_j = -mu_{i + N} for i = 0 .. N-1 via exact Gaussian elimination over Q
        let mat = Array.init n (fun i ->
            Array.init (n + 1) (fun j ->
                if j < n then moments.[i + j] else qNeg moments.[i + n]))
        for col in 0 .. n - 1 do
            let pivRow =
                [ col .. n - 1 ]
                |> List.tryFind (fun r -> not (qIsZero mat.[r].[col]))
                |> Option.defaultWith (fun () -> invalidOp "Singular Hankel moment matrix in Stieltjes-Padé resolvent.")
            if pivRow <> col then
                let tmp = mat.[col]
                mat.[col] <- mat.[pivRow]
                mat.[pivRow] <- tmp
            let piv = mat.[col].[col]
            for j in col .. n do
                mat.[col].[j] <- qDiv mat.[col].[j] piv
            for r in 0 .. n - 1 do
                if r <> col && not (qIsZero mat.[r].[col]) then
                    let factor = mat.[r].[col]
                    for j in col .. n do
                        mat.[r].[j] <- qSub mat.[r].[j] (qMul factor mat.[col].[j])
        let qCoeffs = Array.init (n + 1) (fun j -> if j < n then mat.[j].[n] else qOne)
        // Numerator P_{N-1}(z) = sum_{k=0}^{N-1} p_k z^k where p_k = sum_{m=0}^{N - 1 - k} c_{k + 1 + m} * mu_m
        let pCoeffs = Array.init n (fun k ->
            let mutable s = qZero
            for m in 0 .. n - 1 - k do
                s <- qAdd s (qMul qCoeffs.[k + 1 + m] moments.[m])
            s)
        // Total spectral weight -Res_{z=oo} G_N(z) = leading(P_{N-1}) / leading(Q_N) === mu_0
        let totalWeightAtInfinity = if n >= 1 then pCoeffs.[n - 1] else qZero
        (ratFuncReduce (pCoeffs, qCoeffs), totalWeightAtInfinity)
