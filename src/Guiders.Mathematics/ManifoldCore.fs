namespace Guiders.Mathematics

open System
open System.Numerics

/// Target rational value p / q in Q produced by projecting a homogeneous pair [U : V] from the manifold.
[<Struct>]
type Q =
    val Num: BigInteger
    val Den: BigInteger
    new(num: BigInteger, den: BigInteger) =
        let g = BigInteger.GreatestCommonDivisor(BigInteger.Abs(num), BigInteger.Abs(den))
        let sgn = if den.Sign < 0 then -BigInteger.One else BigInteger.One
        let d = if g.IsZero then BigInteger.One else g
        { Num = (num / d) * sgn; Den = (den / d) * sgn }
    override this.ToString() =
        if this.Den = BigInteger.One then $"{this.Num}" else $"{this.Num}/{this.Den}"

/// Target real interval [pL / qL, pR / qR] in R with integer Stern-Brocot / SL2(Z) Wronskian Delta = pR*qL - pL*qR >= 0.
[<Struct>]
type R =
    val PL: BigInteger
    val QL: BigInteger
    val PR: BigInteger
    val QR: BigInteger
    new(pL: BigInteger, qL: BigInteger, pR: BigInteger, qR: BigInteger) =
        { PL = pL; QL = qL; PR = pR; QR = qR }
    member this.Wronskian = this.PR * this.QL - this.PL * this.QR
    member this.Mediant = (this.PL + this.PR, this.QL + this.QR)
    member this.SubdivideMediant() =
        let (pm, qm) = this.Mediant
        (R(this.PL, this.QL, pm, qm), R(pm, qm, this.PR, this.QR))
    member this.TransformSl2(a: BigInteger, b: BigInteger, c: BigInteger, d: BigInteger) =
        R(a * this.PL + b * this.QL, c * this.PL + d * this.QL,
          a * this.PR + b * this.QR, c * this.PR + d * this.QR)
    member this.Lower = Q(this.PL, this.QL)
    member this.Upper = Q(this.PR, this.QR)
    override this.ToString() = $"[{this.Lower}, {this.Upper}]"

/// Target complex value Re + i Im in C produced by projecting a Gaussian manifold triple (X : Y : R).
[<Struct>]
type C =
    val Re: Q
    val Im: Q
    new(re: Q, im: Q) = { Re = re; Im = im }
    override this.ToString() = $"{this.Re} + ({this.Im})i"

/// Homogeneous point [U : V] on the Riemann sphere P^1 (where Infinity = [1 : 0] and Zero = [0 : 1]).
[<Struct>]
type P1Point =
    val U: BigInteger
    val V: BigInteger
    new(u: BigInteger, v: BigInteger) = { U = u; V = v }
    static member Zero = P1Point(BigInteger.Zero, BigInteger.One)
    static member One = P1Point(BigInteger.One, BigInteger.One)
    static member Infinity = P1Point(BigInteger.One, BigInteger.Zero)
    member this.IsInfinity = this.V.IsZero && not this.U.IsZero
    member this.Invert() = P1Point(this.V, this.U)
    member this.StereographicCircle() =
        let u2 = this.U * this.U
        let v2 = this.V * this.V
        let r = v2 + u2
        (P1Point(v2 - u2, r), P1Point(2I * this.U * this.V, r))

/// Division-free homogeneous Gaussian Manifold triple (X : Y : R) in Z^3 representing (X + i Y) / R.
[<Struct>]
type GaussTriple =
    val X: BigInteger
    val Y: BigInteger
    val R: BigInteger
    new(x: BigInteger, y: BigInteger, r: BigInteger) = { X = x; Y = y; R = r }
    static member One = GaussTriple(BigInteger.One, BigInteger.Zero, BigInteger.One)
    static member I = GaussTriple(BigInteger.Zero, BigInteger.One, BigInteger.One)
    member this.IsProjectiveIdentity = (this.X = this.R) && this.Y.IsZero && not this.R.IsZero
    /// Division-free multiplicative inverse gaussFieldInv(X, Y, R) = (R*X, -R*Y, X^2 + Y^2) (Theorem 34).
    member this.ProjectiveInverse() =
        GaussTriple(this.R * this.X, -(this.R * this.Y), this.X * this.X + this.Y * this.Y)
    static member (+) (a: GaussTriple, b: GaussTriple) =
        GaussTriple(a.X * b.R + b.X * a.R, a.Y * b.R + b.Y * a.R, a.R * b.R)
    static member (-) (a: GaussTriple, b: GaussTriple) =
        GaussTriple(a.X * b.R - b.X * a.R, a.Y * b.R - b.Y * a.R, a.R * b.R)
    static member (~-) (a: GaussTriple) =
        GaussTriple(-a.X, -a.Y, a.R)
    static member (*) (a: GaussTriple, b: GaussTriple) =
        GaussTriple(a.X * b.X - a.Y * b.Y, a.X * b.Y + a.Y * b.X, a.R * b.R)
    static member (/) (a: GaussTriple, b: GaussTriple) =
        a * b.ProjectiveInverse()

/// Infinite-dimensional Polar-Projective Manifold M_inf core operations (ADR-0001, Book V).
module ManifoldCore =

    let modPos (x: BigInteger) (m: BigInteger) : BigInteger =
        let r = x % m
        if r.Sign < 0 then r + m else r

    /// Quarter-period Q(m) = 2^(m-2) and full ring period 4Q = 2^m for arbitrary rank m >= 3 (m -> infinity).
    let quarterPeriodOfRank (m: int) : BigInteger =
        if m < 2 then invalidArg (nameof m) "Rank m must be >= 2."
        BigInteger.One <<< (m - 2)

    let ringPeriodOfRank (m: int) : BigInteger =
        BigInteger.One <<< m

    /// Scale-invariant projective tower lift (m, phi) -> (m + 1, 2 * phi) preserving S^1(Q) coordinates.
    let liftTowerRank (m: int, phi: BigInteger) : int * BigInteger =
        (m + 1, 2I * phi)

    let wrapRingQ (q: BigInteger) (phi: BigInteger) : BigInteger =
        let twoQ = 2I * q
        let fourQ = 4I * q
        twoQ - modPos (twoQ - phi) fourQ

    let projCQ (q: BigInteger) (phi: BigInteger) : BigInteger =
        q - BigInteger.Abs(wrapRingQ q phi)

    let projSQ (q: BigInteger) (phi: BigInteger) : BigInteger =
        projCQ q (phi - q)

    /// Identically constant difference Wronskian W_Q(phi) = C_Q(phi) S_Q(phi+1) - S_Q(phi) C_Q(phi+1) === Q.
    let wronskianQ (q: BigInteger) (phi: BigInteger) : BigInteger =
        projCQ q phi * projSQ q (phi + BigInteger.One) - projSQ q phi * projCQ q (phi + BigInteger.One)

    /// Exact Polar-to-Cartesian projection (M, phi) -> (X, Y) = (M * C_Q(phi), M * S_Q(phi)).
    let polarToCartQ (q: BigInteger) (mRad: BigInteger) (phi: BigInteger) : BigInteger * BigInteger =
        (mRad * projCQ q phi, mRad * projSQ q phi)

    /// Root-free Cartesian-to-Polar radius M = (|X| + |Y|) / Q.
    let cartToPolarRadiusQ (q: BigInteger) (x: BigInteger) (y: BigInteger) : BigInteger =
        (BigInteger.Abs(x) + BigInteger.Abs(y)) / q

    /// Series-free L^1 inverse tangent atan2_L1(Q, Y, X) in [0, 4Q) and acot2_L1(Q, X, Y).
    let atan2L1RingQ (q: BigInteger) (y: BigInteger) (x: BigInteger) : BigInteger =
        let l1 = BigInteger.Abs(x) + BigInteger.Abs(y)
        if l1.IsZero then BigInteger.Zero
        else
            let yAbs = BigInteger.Abs(y)
            if y.Sign >= 0 then
                if x.Sign >= 0 then (q * yAbs) / l1 else 2I * q - (q * yAbs) / l1
            else
                if x.Sign < 0 then 2I * q + (q * yAbs) / l1 else 4I * q - (q * yAbs) / l1

    let acot2L1RingQ (q: BigInteger) (x: BigInteger) (y: BigInteger) : BigInteger =
        atan2L1RingQ q y x

    /// Exact root-free and series-free Cartesian-to-Polar bijection (X, Y) -> (M, phi).
    let cartToPolarQ (q: BigInteger) (x: BigInteger) (y: BigInteger) : BigInteger * BigInteger =
        (cartToPolarRadiusQ q x y, atan2L1RingQ q y x)

    /// Brahmagupta-Weierstrass lift (M, phi) -> GaussTriple(M*(C^2 - S^2), 2*M*C*S, C^2 + S^2).
    let toWeierstrassQ (q: BigInteger) (mRad: BigInteger) (phi: BigInteger) : GaussTriple =
        let c = projCQ q phi
        let s = projSQ q phi
        GaussTriple(mRad * (c * c - s * s), mRad * (2I * c * s), c * c + s * s)

    /// Root-free inverse stereographic descent from Weierstrass X = C^2 - S^2 back to (C, S) via 2QC = Q^2 + X, 2QS = Q^2 - X.
    let fromWeierstrassFirstQuadQ (q: BigInteger) (weierstrassX: BigInteger) : BigInteger * BigInteger =
        let q2 = q * q
        let twoQ = 2I * q
        ((q2 + weierstrassX) / twoQ, (q2 - weierstrassX) / twoQ)

    /// Projective tangent pair tanPairQ(Q, phi) = [S_Q(phi) : C_Q(phi)] and cotangent pair cotPairQ(Q, phi) = [C_Q(phi) : S_Q(phi)]
    /// (InverseTrigHyperbolic.lean lines 45-56).
    let tanPairQ (q: BigInteger) (phi: BigInteger) : P1Point =
        P1Point(projSQ q phi, projCQ q phi)

    let cotPairQ (q: BigInteger) (phi: BigInteger) : P1Point =
        P1Point(projCQ q phi, projSQ q phi)

    let atanL1Q (q: BigInteger) (yVal: BigInteger) (xVal: BigInteger) : BigInteger =
        let l1 = BigInteger.Abs(xVal) + BigInteger.Abs(yVal)
        if l1.IsZero then BigInteger.Zero else (q * BigInteger.Abs(yVal)) / l1

    let acotL1Q (q: BigInteger) (xVal: BigInteger) (yVal: BigInteger) : BigInteger =
        let l1 = BigInteger.Abs(xVal) + BigInteger.Abs(yVal)
        if l1.IsZero then BigInteger.Zero else (q * BigInteger.Abs(xVal)) / l1

    /// Gudermann-Minkowski hyperbolic functions without exponentials (InverseTrigHyperbolic.lean lines 70-94):
    /// Ch_Q(phi) = C_Q(phi)^2 + S_Q(phi)^2, Sh_Q(phi) = 2*C_Q(phi)*S_Q(phi), D_hyp(phi) = C_Q(phi)^2 - S_Q(phi)^2.
    let hypCoshQ (q: BigInteger) (phi: BigInteger) : BigInteger =
        let c = projCQ q phi
        let s = projSQ q phi
        c * c + s * s

    let hypSinhQ (q: BigInteger) (phi: BigInteger) : BigInteger =
        let c = projCQ q phi
        let s = projSQ q phi
        2I * c * s

    let hypDenomQ (q: BigInteger) (phi: BigInteger) : BigInteger =
        let c = projCQ q phi
        let s = projSQ q phi
        c * c - s * s

    let hyperbolicTripleQ (q: BigInteger) (phi: BigInteger) : BigInteger * BigInteger * BigInteger =
        (hypCoshQ q phi, hypSinhQ q phi, hypDenomQ q phi)

    /// Projective hyperbolic ratios ch (cosh), sh (sinh), th (tanh), cth (coth) on P^1 without exponentials.
    let chPairQ (q: BigInteger) (phi: BigInteger) : P1Point = P1Point(hypCoshQ q phi, hypDenomQ q phi)
    let shPairQ (q: BigInteger) (phi: BigInteger) : P1Point = P1Point(hypSinhQ q phi, hypDenomQ q phi)
    let thPairQ (q: BigInteger) (phi: BigInteger) : P1Point = P1Point(hypSinhQ q phi, hypCoshQ q phi)
    let cthPairQ (q: BigInteger) (phi: BigInteger) : P1Point = P1Point(hypCoshQ q phi, hypSinhQ q phi)

    /// Root-free and logarithm-free inverse hyperbolic operator invHyp_Q(Ch, Sh, D_hyp) = (Ch + Sh - D_hyp) / (2Q) === phi.
    let invHypQ (q: BigInteger) (ch: BigInteger) (sh: BigInteger) (dHyp: BigInteger) : BigInteger =
        (ch + sh - dHyp) / (2I * q)

    /// Cayley light-cone hyperbolic functions (coshLightCone, sinhLightCone, tanhCayley, cothCayley)
    /// and their logarithm-free linear inverses (atanhCayley, acothCayley) on (U, V) (InverseTrigHyperbolic.lean lines 88-94).
    let coshLightCone (u: BigInteger) (v: BigInteger) : BigInteger = u + v
    let sinhLightCone (u: BigInteger) (v: BigInteger) : BigInteger = u - v
    let tanhCayley (u: BigInteger) (v: BigInteger) : P1Point = P1Point(u - v, u + v)
    let cothCayley (u: BigInteger) (v: BigInteger) : P1Point = P1Point(u + v, u - v)
    let atanhCayley (shVal: BigInteger) (chVal: BigInteger) : P1Point = P1Point(chVal + shVal, chVal - shVal)
    let acothCayley (chVal: BigInteger) (shVal: BigInteger) : P1Point = P1Point(chVal + shVal, chVal - shVal)

    /// Step Wronskian W_s(phi), step inner product I_s(phi), and Weierstrass polygon rational Pi brackets
    /// piInscribedRat, piCircumscribedRat, piHuygensSnelliusRat (RotatorQuadrature.lean lines 122-156, Theorem 3(iv)).
    let pythHypDenomQ (q: BigInteger) (phi: BigInteger) : BigInteger =
        let c = projCQ q phi
        let s = projSQ q phi
        c * c + s * s

    let stepWronskianQ (q: BigInteger) (s: BigInteger) (phi: BigInteger) : BigInteger =
        projCQ q phi * projSQ q (phi + s) - projSQ q phi * projCQ q (phi + s)

    let stepInnerQ (q: BigInteger) (s: BigInteger) (phi: BigInteger) : BigInteger =
        projCQ q phi * projCQ q (phi + s) + projSQ q phi * projSQ q (phi + s)

    let piInscribedRatQ (q: BigInteger) (nSides: int) : Q =
        let nRing = 4I * q
        let step = nRing / BigInteger(nSides)
        let halfSides = nSides / 2
        let mutable acc = Q(BigInteger.Zero, BigInteger.One)
        for j in 0 .. halfSides - 1 do
            let phi = BigInteger(j) * step
            let num = stepInnerQ q step phi * stepWronskianQ q step phi
            let den = pythHypDenomQ q phi * pythHypDenomQ q (phi + step)
            acc <- Q(acc.Num * den + num * acc.Den, acc.Den * den)
        acc

    let piCircumscribedRatQ (q: BigInteger) (nSides: int) : Q =
        let nRing = 4I * q
        let step = nRing / BigInteger(nSides)
        let halfSides = nSides / 2
        let mutable acc = Q(BigInteger.Zero, BigInteger.One)
        for j in 0 .. halfSides - 1 do
            let phi = BigInteger(j) * step
            let num = stepWronskianQ q step phi
            let den = stepInnerQ q step phi
            acc <- Q(acc.Num * den + num * acc.Den, acc.Den * den)
        acc

    let piHuygensSnelliusRatQ (d: int) (q: BigInteger) (nSides: int) : Q =
        let pIn = piInscribedRatQ q nSides
        let pOut = piCircumscribedRatQ q nSides
        let dm1 = BigInteger(d - 1)
        let sumNum = pIn.Num * pOut.Den + dm1 * pOut.Num * pIn.Den
        let sumDen = BigInteger(d) * pIn.Den * pOut.Den
        Q(sumNum, sumDen)

    let piBracketQ (q: BigInteger) (nSides: int) : R =
        let pIn = piInscribedRatQ q nSides
        let pOut = piCircumscribedRatQ q nSides
        R(pIn.Num, pIn.Den, pOut.Num, pOut.Den)

    /// Verlet parabola rational sine operator sin_rat(d; p, q) = 4*p*((d-1)*q - p) / ((2^d - d)*q^2 - p*((d-1)*q - p))
    /// returning exact structural fractions 17/97 (10 deg), 1/2 (30 deg), 12/17 (45 deg), 32/37 (60 deg), 1 (90 deg) at d = 3 (Theorem 3(iv)).
    let sinRatVerlet (d: int) (p: BigInteger) (q: BigInteger) : Q =
        let normSq = BigInteger(d - 1)
        let dOut = (BigInteger.One <<< d) - BigInteger(d)
        let parab = p * (normSq * q - p)
        Q(4I * parab, dOut * q * q - parab)

    /// Padé-SL2(Z) tower monoid fold across floor list R = [r_1; ...; r_M] starting from (U, V) (Book V, Chapter 2).
    let foldPadeTower (u: BigInteger) (v: BigInteger) (floors: int list) : P1Point =
        floors
        |> List.fold (fun (pt: P1Point) r ->
            let rm1 = BigInteger(r - 1)
            P1Point(pt.U + rm1 * pt.V, rm1 * pt.U + pt.V)) (P1Point(u, v))

    /// Base floor [3] root-free cubic Padé compression (U + 2V : 2U + V) for (U / V)^(1/3).
    let cubicPadeFloor3 (u: BigInteger) (v: BigInteger) : P1Point =
        P1Point(u + 2I * v, 2I * u + v)

    /// Checks if non-negative integer a is an exact n-th power r^n = a in Z, returning Some r if exact.
    let tryExactNthRoot (a: BigInteger) (n: int) : BigInteger option =
        if n <= 0 then None
        elif a.IsZero then Some BigInteger.Zero
        elif a = BigInteger.One || n = 1 then Some a
        elif a.Sign < 0 && n % 2 = 0 then None
        else
            let absA = BigInteger.Abs(a)
            let bitLen = int (absA.GetBitLength())
            let mutable r = BigInteger.One <<< ((bitLen + n - 1) / n)
            let nBig = BigInteger(n)
            let nm1 = BigInteger(n - 1)
            let mutable looping = true
            while looping do
                let rPowNm1 = BigInteger.Pow(r, n - 1)
                let next = (nm1 * r + absA / rPowNm1) / nBig
                if next >= r then
                    looping <- false
                else
                    r <- next
            if BigInteger.Pow(r, n) = absA then
                Some(if a.Sign < 0 then -r else r)
            else
                None

    /// Pure-rational Stern-Brocot / Heron-Padé bracket for arbitrary rational power (u / v)^(m / n) in R.
    let rationalPowerBracket (u: BigInteger) (v: BigInteger) (mExp: int) (nRoot: int) (steps: int) : R =
        if nRoot <= 0 then invalidArg (nameof nRoot) "Root index n must be >= 1."
        let numPow = if mExp >= 0 then BigInteger.Pow(u, mExp) else BigInteger.Pow(v, -mExp)
        let denPow = if mExp >= 0 then BigInteger.Pow(v, mExp) else BigInteger.Pow(u, -mExp)
        match tryExactNthRoot numPow nRoot, tryExactNthRoot denPow nRoot with
        | Some rNum, Some rDen ->
            let qExact = Q(rNum, rDen)
            R(qExact.Num, qExact.Den, qExact.Num, qExact.Den)
        | _ ->
            // Rational Newton-Padé bracket iteration in Q for x^n = A / B without floating-point
            let mutable p = BigInteger.One
            let mutable q = BigInteger.One
            let nBig = BigInteger(nRoot)
            let nm1 = BigInteger(nRoot - 1)
            for _ in 1 .. max 1 steps do
                let pPowNm1 = BigInteger.Pow(p, nRoot - 1)
                let pPowN = pPowNm1 * p
                let qPowN = BigInteger.Pow(q, nRoot)
                let nextNum = nm1 * denPow * pPowN + numPow * qPowN
                let nextDen = nBig * denPow * pPowNm1 * q
                let g = BigInteger.GreatestCommonDivisor(BigInteger.Abs(nextNum), BigInteger.Abs(nextDen))
                p <- if g.IsZero then nextNum else nextNum / g
                q <- if g.IsZero then nextDen else nextDen / g
            // Companion lower bound from (A/B) / (p/q)^(n-1)
            let pLow = numPow * BigInteger.Pow(q, nRoot - 1)
            let qLow = denPow * BigInteger.Pow(p, nRoot - 1)
            let gL = BigInteger.GreatestCommonDivisor(BigInteger.Abs(pLow), BigInteger.Abs(qLow))
            let pL = if gL.IsZero then pLow else pLow / gL
            let qL = if gL.IsZero then qLow else qLow / gL
            if pL * q <= p * qL then R(pL, qL, p, q) else R(p, q, pL, qL)

    /// Arbitrary dimension d >= 2 isotropic shell O_2(d) = {e in {-1, 0, +1}^d | |e|^2 = 2} of 2*d*(d-1) vertices.
    let isotropicShellO2 (d: int) : int array list =
        if d < 2 then invalidArg (nameof d) "Spatial dimension d must be >= 2."
        [ for i in 0 .. d - 2 do
            for j in i + 1 .. d - 1 do
              for si in [ -1; 1 ] do
                for sj in [ -1; 1 ] do
                  let arr = Array.zeroCreate<int> d
                  arr.[i] <- si
                  arr.[j] <- sj
                  yield arr ]

    /// d-dimensional Archimedes belt counts (|Z_{-1}(d)|, |Z_0(d)|, |Z_{+1}(d)|) and Simpson weights 2(d-1)*(1, 4, 1) (Theorem 39).
    let archimedesBeltSimpsonWeights (d: int) : (int * int * int) * int * (int * int * int) =
        let dm1 = d - 1
        let zMinus = 2 * dm1
        let zZero = 2 * dm1 * (d - 2)
        let zPlus = 2 * dm1
        let centerWeight = 2 * dm1 * (6 - d)
        ((zMinus, zZero, zPlus), centerWeight, (zMinus, zZero + centerWeight, zPlus))

    /// d-dimensional continuum cubature on O_2(d) with center weight 2*(d-1)*(6-d) and total weight 12*(d-1).
    let integrateCuboctahedronD (d: int) (f: int array -> BigInteger) : Q =
        let shell = isotropicShellO2 d
        let (_, centerW, (wL, wM, wR)) = archimedesBeltSimpsonWeights d
        let zeroVec = Array.zeroCreate<int> d
        let mutable sum = BigInteger(centerW) * f zeroVec
        for v in shell do
            sum <- sum + f v
        Q(sum, BigInteger(wL + wM + wR))
