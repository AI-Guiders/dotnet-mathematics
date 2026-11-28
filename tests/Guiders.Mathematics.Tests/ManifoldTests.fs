namespace Guiders.Mathematics.Tests

open System.Numerics
open Xunit
open Guiders.Mathematics
open Guiders.Mathematics.ManifoldCore
open Guiders.Mathematics.ManifoldCalculus
open Guiders.Mathematics.Operators

module ManifoldTests =

    [<Fact>]
    let ``Natural F# expressions work with 2 ^ (1 / 2), x ^ (m / n), D, Integrate, and Project<Q/R/C>`` () =
        // 1. Exact natural syntax from ADR-0001 (zero Sqrt2, zero Q(1, 2)!)
        let p = (x ^ 3) + 2 * (x ^ 2) - x + 5
        let dp = D 1 x p
        let d2p = D 2 x p
        let d2At7 = Project<Q> (substitute x (Expr.FromInt 7) d2p)
        // D^2(x^3 + 2x^2 - x + 5) = 6x + 4 -> at x = 7 equals 46
        Assert.Equal(BigInteger(46), d2At7.Num)
        Assert.Equal(BigInteger.One, d2At7.Den)
        ignore dp

        // 2. Arbitrary rational powers: 2 ^ (1 / 2) and 5 ^ (2 / 3) projected to R brackets
        let sqrt2Br = Project<R> (2 ^ (1 / 2))
        Assert.True(sqrt2Br.Wronskian >= BigInteger.Zero)
        // Lower^2 <= 2 <= Upper^2
        Assert.True(sqrt2Br.PL * sqrt2Br.PL <= 2I * sqrt2Br.QL * sqrt2Br.QL)
        Assert.True(2I * sqrt2Br.QR * sqrt2Br.QR <= sqrt2Br.PR * sqrt2Br.PR)

        let fivePow2_3 = Project<R> (5 ^ (2 / 3))
        // Lower^3 <= 25 <= Upper^3
        Assert.True(BigInteger.Pow(fivePow2_3.PL, 3) <= 25I * BigInteger.Pow(fivePow2_3.QL, 3))
        Assert.True(25I * BigInteger.Pow(fivePow2_3.QR, 3) <= BigInteger.Pow(fivePow2_3.PR, 3))

        // 3. Fractional power differentiation: D 1 x (x ^ (3 / 2)) at x = 4 gives (3/2) * 4^(1/2) = 3
        let fracPow = x ^ (3 / 2)
        let dFracPow = D 1 x fracPow
        let dFracAt4 = Project<Q> (substitute x (Expr.FromInt 4) dFracPow)
        Assert.Equal(BigInteger(3), dFracAt4.Num)
        Assert.Equal(BigInteger.One, dFracAt4.Den)

        // 4. Complex expression with 2 ^ (1 / 2) and I projected to C
        let z = (3 + 2 * (2 ^ (1 / 2)) + 4 * I) / (1 - I)
        let cVal = Project<C> z
        Assert.True(cVal.Re.Den > BigInteger.Zero)
        Assert.True(cVal.Im.Den > BigInteger.Zero)

        // 5. Unified Integrate operator:
        //    - Indefinite: Integrate x (4 * (x ^ 3) + 3 * (x ^ 2)) = x^4 + x^3
        //    - Definite:   Integrate (x, 0, 3) (4 * (x ^ 3) + 3 * (x ^ 2)) = 81 + 27 = 108
        let prim = Integrate x (4 * (x ^ 3) + 3 * (x ^ 2))
        Assert.Equal(Project<Q> (substitute x (Expr.FromInt 2) (4 * (x ^ 3) + 3 * (x ^ 2))),
                     Project<Q> (substitute x (Expr.FromInt 2) (D 1 x prim)))

        let defInt = Project<Q> (Integrate (x, 0, 3) (4 * (x ^ 3) + 3 * (x ^ 2)))
        Assert.Equal(BigInteger(108), defInt.Num)
        Assert.Equal(BigInteger.One, defInt.Den)

        // 6. Fundamental Theorem of Calculus (Newton-Leibniz): D 1 x (Integrate x f) == canonicalRatExpr x f
        //    even when f has multiple poles and a non-zero square-free logarithmic/arctangent remainder!
        let fComplexRat = ((x ^ 3) + 2 * (x ^ 2) - x + 5) / (((x ^ 2) + 1) ^ 3)
        let recoveredF = D 1 x (Integrate x fComplexRat)
        Assert.Equal(canonicalRatExpr x fComplexRat, recoveredF)

    [<Fact>]
    let ``Infinite-Dimensional Phase Ring Tower Z_{2^m}, Polar Bijection, and O_2(d) Simpson Shells work for arbitrary m and d`` () =
        // 1. Test across arbitrary ranks m in {6, 9, 16, 22} (up to 4Q = 2^22 = 4,194,304)
        for m in [ 6; 9; 16; 22 ] do
            let q = quarterPeriodOfRank m
            let phi = q / 3I + 7I
            let mRad = 19I
            Assert.Equal(q, wronskianQ q phi)

            let (cx, cy) = polarToCartQ q mRad phi
            let (recM, recPhi) = cartToPolarQ q cx cy
            Assert.Equal(mRad, recM)
            Assert.Equal(phi, recPhi)

            let (ch, sh, dHyp) = hyperbolicTripleQ q phi
            Assert.Equal(dHyp * dHyp, ch * ch - sh * sh)
            Assert.Equal(phi, invHypQ q ch sh dHyp)

            // Scale invariance under (m, phi) -> (m + 1, 2 * phi) on S^1(Q)
            let w1 = toWeierstrassQ q 1I phi
            let (mNext, phiNext) = liftTowerRank (m, phi)
            let w2 = toWeierstrassQ (quarterPeriodOfRank mNext) 1I phiNext
            Assert.Equal(Q(w1.X, w1.R), Q(w2.X, w2.R))
            Assert.Equal(Q(w1.Y, w1.R), Q(w2.Y, w2.R))

        // 2. Test isotropic shell O_2(d) and Simpson weights 2(d-1)*(1, 4, 1) across arbitrary spatial dimensions d in {2, 3, 4, 5}
        for d in [ 2; 3; 4; 5 ] do
            let shell = isotropicShellO2 d
            Assert.Equal(2 * d * (d - 1), shell.Length)
            let (_, _, (wL, wM, wR)) = archimedesBeltSimpsonWeights d
            Assert.Equal(2 * (d - 1), wL)
            Assert.Equal(8 * (d - 1), wM)
            Assert.Equal(2 * (d - 1), wR)

    [<Fact>]
    let ``Definite Integrate to Projective Infinity [1 : 0] and Infinite-Dimensional Stieltjes-Pade Operator Resolvent work`` () =
        // 1. Definite integral to projective Infinity = [1 : 0] on P^1:
        //    int_0^oo (1 / (x + 1)^2) dx = [ -1 / (x + 1) ]_0^oo = 0 - (-1) = 1
        let improper = Project<Q> (Integrate (x, 0, Infinity) (1 / ((x + 1) ^ 2)))
        Assert.Equal(BigInteger.One, improper.Num)
        Assert.Equal(BigInteger.One, improper.Den)

        // 2. Infinite-Dimensional Hilbert space operator resolvent G_2(z) = P_1(z) / Q_2(z)
        let moments = [| qFromInt 7L; qFromInt 17L; qFromInt 47L; qFromInt 137L |]
        let ((pCoeffs, qCoeffs), totalWeight) = stieltjesPadeResolvent moments
        Assert.Equal(qFromInt 7L, totalWeight)
        Assert.Equal(qFromInt -11L, pCoeffs.[0])
        Assert.Equal(qFromInt 7L, pCoeffs.[1])
        Assert.Equal(qFromInt 3L, qCoeffs.[0])
        Assert.Equal(qFromInt -4L, qCoeffs.[1])
        Assert.Equal(qOne, qCoeffs.[2])

    [<Fact>]
    let ``ADR-0002 Multivariate Peano Counterexample, Faddeev-LeVerrier Symbolic Matrices, and de Rham d(d(omega)) = 0 work`` () =
        // 1. Peano counterexample f(x, y) = x*y*(x^2 - y^2) / (x^2 + y^2) at origin (0, 0):
        //    first x then y gives -1; first y then x gives +1!
        let peano = (x * y * ((x ^ 2) - (y ^ 2))) / ((x ^ 2) + (y ^ 2))
        let dxyPeano = Project<Q> (DirectionalMixedDAtOrigin x y peano)
        let dyxPeano = Project<Q> (DirectionalMixedDAtOrigin y x peano)
        Assert.Equal(BigInteger(-1), dxyPeano.Num)
        Assert.Equal(BigInteger(1), dyxPeano.Num)

        // 2. Smooth 4-variable function in [x1; x2; x3; x4]: mixed derivatives commute and curl(grad(phi)) = 0
        let x1, x2, x3, x4 = var "x1", var "x2", var "x3", var "x4"
        let phi4 = (x1 ^ 2) * x2 * x3 + 3 * x2 * (x3 ^ 2) - 5 * x1 * x4
        Assert.Equal(Rat qZero, CommutatorD x1 x2 phi4)

        let coords3 = [ x; y; z ]
        let scalarPot = (x ^ 2) * y * z + 3 * x * (z ^ 2) - 2 * (y ^ 2) * z
        let curlGrad = Curl3D coords3 (Grad coords3 scalarPot)
        for i in 0 .. 2 do
            Assert.Equal(Rat qZero, curlGrad.[i])

        let vecF = ManifoldVector([| x * (y ^ 2) * z; -2 * (x ^ 2) * y * z; (z ^ 2) * x * y |])
        let divCurl = Div coords3 (Curl3D coords3 vecF)
        Assert.Equal(Rat qZero, divCurl)

        // 3. Symbolic Faddeev-LeVerrier matrix inversion without pivot branches: A * Adj(A) === Det(A) * I
        let symMat =
            ManifoldMatrix(
                array2D [
                    [ x + 1; Expr.FromInt 2 ]
                    [ Expr.FromInt 3; y + 4 ]
                ])
        let (adjA, detA) = symMat.ProjectiveInverse()
        let prod = symMat * adjA
        let detId = detA * ManifoldMatrix.Identity(2)
        for r in 0 .. 1 do
            for c in 0 .. 1 do
                Assert.Equal(detId.[r, c], prod.[r, c])

        // 4. Exterior de Rham differential d(d(omega)) === 0 on 0-forms and 1-forms in R^3
        let zeroForm = DiffForm.Scalar(scalarPot)
        let dd0 = ExteriorD coords3 (ExteriorD coords3 zeroForm)
        Assert.True(dd0.IsZero)

        let oneForm =
            DiffForm.Dx(0, vecF.[0]) + DiffForm.Dx(1, vecF.[1]) + DiffForm.Dx(2, vecF.[2])
        let dd1 = ExteriorD coords3 (ExteriorD coords3 oneForm)
        Assert.True(dd1.IsZero)

    [<Fact>]
    let ``Book V Weierstrass Polygon Pi, Verlet Rational Sine, Gudermann-Minkowski sh/ch/th/cth, and ln/lg/log work`` () =
        // 1. Weierstrass polygon Pi brackets from RotatorQuadrature.lean (Theorem 3(iv)):
        //    pi_in(16) = 14/5, pi_out(16) = 10/3, Huygens-Snellius pi_3(16) = 142/45
        Assert.Equal(Q(14I, 5I), piInscribedRatQ 128I 16)
        Assert.Equal(Q(10I, 3I), piCircumscribedRatQ 128I 16)
        Assert.Equal(Q(142I, 45I), piHuygensSnelliusRatQ 3 128I 16)
        Assert.Equal(Q(142I, 45I), Project<Q> pi)
        let piBr = Project<R> pi
        Assert.Equal(Q(6486I, 2125I), piBr.Lower)
        Assert.Equal(Q(2209I, 693I), piBr.Upper)

        // 2. Verlet parabola rational sine operator sin_rat(3; p, q) at 10, 30, 45, 60, 90 degrees (Theorem 3(iv)):
        Assert.Equal(Q(17I, 97I), sinRatVerlet 3 1I 9I)
        Assert.Equal(Q(1I, 2I), sinRatVerlet 3 1I 3I)
        Assert.Equal(Q(12I, 17I), sinRatVerlet 3 1I 2I)
        Assert.Equal(Q(32I, 37I), sinRatVerlet 3 2I 3I)
        Assert.Equal(Q(1I, 1I), sinRatVerlet 3 1I 1I)

        // 3. Automatic Weierstrass & Gudermann-Minkowski polynomial identity reduction (without trig lookup tables!):
        //    ch(x)^2 - sh(x)^2 === 1, cos(x)^2 + sin(x)^2 === 1, tg(x)*ctg(x) === 1, th(x)*cth(x) === 1
        Assert.Equal(Rat qOne, canonicalMultiExpr (((ch x) ^ 2) - ((sh x) ^ 2)))
        Assert.Equal(Rat qOne, canonicalMultiExpr (((cos x) ^ 2) + ((sin x) ^ 2)))
        Assert.Equal(Rat qOne, canonicalMultiExpr (tg x * ctg x))
        Assert.Equal(Rat qOne, canonicalMultiExpr (th x * cth x))

        // 4. Exact ln, lg, log(a, b) and derivatives of sh, ch, th, ln, arctg, atanh:
        Assert.Equal(Rat qOne, simplify (ln e))
        Assert.Equal(Expr.FromInt 2, simplify (lg (Expr.FromInt 100)))
        Assert.Equal(Expr.FromInt 3, simplify (log (Expr.FromInt 2) (Expr.FromInt 8)))
        Assert.Equal(ch x, D 1 x (sh x))
        Assert.Equal(sh x, D 1 x (ch x))
        Assert.Equal(canonicalRatExpr x (1 / x), D 1 x (ln x))
        Assert.Equal(canonicalRatExpr x (1 / (1 + (x ^ 2))), D 1 x (arctg x))
        Assert.Equal(canonicalRatExpr x (1 / (1 - (x ^ 2))), D 1 x (atanh x))
