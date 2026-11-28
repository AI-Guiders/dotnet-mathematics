using System.Numerics;
using Xunit;
using Guiders.Mathematics.Symbolic;
using static Guiders.Mathematics.Operators;

namespace Guiders.Mathematics.Tests;

public class AlgebraAndPolarCalculusTests
{
    [Fact]
    public void PolarManifold_Bijection_O1DeMoivrePower_WeierstrassInverse_And_Hyperbolic_AreExact()
    {
        const long q = 128;
        const long mRad = 13;

        for (long phi = 0; phi < 4 * q; phi++)
        {
            var pt = new PolarPoint(q, mRad, phi);

            // 1. Identically constant Wronskian W_Q(phi) == Q (Theorem 1.1)
            Assert.Equal(q, pt.Wronskian);

            // 2. Root-free & series-free Polar <-> Cartesian bijection (M, phi) <-> (X, Y) (Theorem 1.3)
            var recovered = PolarPoint.FromCartesian(q, pt.X, pt.Y);
            Assert.Equal(mRad, recovered.RadiusM);
            Assert.Equal(phi, recovered.AnglePhi);

            // 3. O(1) de Moivre polar exponentiation (M, phi) ^ 7 shifts angle by 7*phi mod 4Q in O(1)
            PolarPoint p7 = pt ^ 7;
            Assert.Equal((7 * phi) % (4 * q), p7.NormalizedAngle);

            // 4. Gudermann–Minkowski hyperbolic identity Ch^2 - Sh^2 == D_hyp^2 (Theorem 1.3(2))
            var (ch, sh, dHyp) = pt.ToHyperbolic();
            Assert.Equal(dHyp * dHyp, ch * ch - sh * sh);
            Assert.Equal(q * q, ch + Math.Abs(sh));
        }

        // 5. Root-free Weierstrass S^1 inverse descent 2*Q*C = Q^2 + X, 2*Q*S = Q^2 - X and invHypQ (Theorem 1.3 & 4.3)
        for (long phi = 0; phi <= q; phi++)
        {
            var pt = new PolarPoint(q, 1, phi);
            var w = pt.ToWeierstrass();
            Assert.Equal(w.R * w.R, w.X * w.X + w.Y * w.Y);

            var (recC, recS) = PolarPoint.FromWeierstrassFirstQuad(q, (long)w.X);
            Assert.Equal(pt.C, recC);
            Assert.Equal(pt.S, recS);

            var (ch, sh, dHyp) = pt.ToHyperbolic();
            Assert.Equal(phi, PolarPoint.InvHypQ(q, ch, sh, dHyp));
        }
    }

    [Fact]
    public void ProjectiveFields_DivisionFreeInversion_CyclotomicZeta8_And_MalcevProjection_Work()
    {
        // 1. Gaussian manifold Q(i): division z / z via gaussFieldInv = (R*X, -R*Y, X^2 + Y^2) without division
        var z = new PolarPoint(128, 1, 41).ToWeierstrass(); // (5888 : 7134 : 9250)
        GaussManifoldPoint unit = z / z;
        Assert.True(unit.IsProjectiveIdentity);

        CVal cProj = Project<GaussManifoldPoint, CVal>(z);
        Assert.Equal(new BigInteger(5888), cProj.Re.Num);
        Assert.Equal(new BigInteger(9250), cProj.Re.Den);

        // 2. Quadratic manifold Q(sqrt(2)): (3 + 2*sqrt(2)) / (3 + 2*sqrt(2)) ~ (1 : 0 : 1)
        var w = new QuadManifoldPoint(3, 2, 1, RadicandM: 2);
        QuadManifoldPoint wUnit = w / w;
        Assert.True(wUnit.IsProjectivelyEquivalentTo(QuadManifoldPoint.One));

        // Project Q(sqrt(2)) to RBracket [pL/qL, pR/qR] in R
        RBracket rBr = Project<QuadManifoldPoint, RBracket>(QuadManifoldPoint.Sqrt2);
        Assert.True(rBr.Wronskian > 0);

        // 3. Cyclotomic field Q(i, sqrt(2)) = Q(zeta_8): zeta_8^2 ~ i, zeta_8^4 ~ -1, zeta_8^8 ~ +1 (Theorem 39)
        var z8 = Cyclotomic8Point.Zeta8;
        var z8_2 = z8 * z8;
        var z8_4 = z8_2 * z8_2;
        var z8_8 = z8_4 * z8_4;
        Assert.True(z8_2.IsProjectivelyEquivalentTo(Cyclotomic8Point.I));
        Assert.True(z8_8.IsProjectivelyEquivalentTo(Cyclotomic8Point.One));
        Assert.True((z8 * z8.Conjugate()).IsProjectivelyEquivalentTo(Cyclotomic8Point.One));
    }

    [Fact]
    public void ManifoldCalculus_QuotientDerivTower_PochhammerPoly_And_CuboctahedronCubature_AreExact()
    {
        // 1. Pole-free quotient derivative tower D(n, f / g) = (N_n(x) : G_n(x)) on Weierstrass denominator R_128(x) >= 1
        var f = ManifoldFunc.X * ManifoldFunc.X + ManifoldFunc.Constant(1);
        var g = ManifoldFunc.WeierstrassRadius(128);
        ManifoldFunc qFunc = f / g;

        ManifoldFunc d1 = D(qFunc);
        ManifoldFunc d3 = D(3, qFunc);
        for (long x = 0; x <= 10; x++)
        {
            Assert.True(d1.Denom(x) >= 1);
            Assert.True(d3.Denom(x) >= 1);
            // Verify step identity: (N_0(x+1)*G_0(x) - N_0(x)*G_0(x+1)) == N_1(x)
            Assert.Equal(f.Numer(x + 1) * g.Numer(x) - f.Numer(x) * g.Numer(x + 1), d1.Numer(x));
        }

        // 2. Pochhammer falling-factorial polynomial basis: D(x^{\underline{3}}) = 3 * x^{\underline{2}}
        //    and 4 * ∑_{m=0}^{12} m^{\underline{3}} = 13^{\underline{4}} = 17,160 (Theorem 3(iii))
        var xFalling3 = new PochhammerPoly(0, 0, 0, 1); // x^{\underline{3}}
        PochhammerPoly dx3 = D(xFalling3);
        Assert.Equal(new BigInteger(3) * PochhammerPoly.FallingFactorial(10, 2), dx3.ProjectAt(10).Num);

        QVal int13 = xFalling3.Integrate(13); // ∑_{m=0}^{12} m^{\underline{3}} = 13^{\underline{4}} / 4 = 4290
        Assert.Equal(new BigInteger(17160), 4 * int13.Num / int13.Den);

        // 3. 3D Cuboctahedron O_2(3) Archimedes-belt Simpson cubature: (1/24) Î_{O_2}(x^2 + y^2 + z^2) == 1 (Theorem 3(ii))
        QVal sphereMoment = CuboctahedronCubature.Integrate3D((x, y, z) => x * x + y * y + z * z);
        Assert.Equal(sphereMoment.Den, sphereMoment.Num);

        // 4. Scale-b symbolic Fresnel-Gauss-Plancherel law: C_Fresnel(b)^2 + S_Fresnel(b)^2 == N_ring(b) * Q(b)^2 (Theorem 40)
        var (cFres, sFres, nRing, qPer, _) = CuboctahedronCubature.FresnelScaleB(8);
        Assert.Equal(2048L, cFres);
        Assert.Equal(nRing * qPer * qPer, cFres * cFres + sFres * sFres);
    }

    [Fact]
    public void PadeSl2Tower_SternBrocotWronskian_And_FSharpManifoldDsl_Work()
    {
        // 1. Stern-Brocot mediant Wronskian invariance and SL_2(Z) matrix transformation (Theorem 41)
        var br = new RBracket(7, 5, 17, 12); // Wronskian = 17*5 - 7*12 = 1
        Assert.Equal(BigInteger.One, br.Wronskian);
        var (leftBr, rightBr) = br.SubdivideMediant();
        Assert.Equal(br.Wronskian, leftBr.Wronskian);
        Assert.Equal(br.Wronskian, rightBr.Wronskian);
        Assert.Equal(br.Wronskian, br.TransformSl2(2, 1, 1, 1).Wronskian);

        // 2. Padé-SL_2(Z) tower sum/difference factorization (Theorem 2.1(2))
        var pade = PadeTowerPoint.FoldTower(5, 3, 3, 4);
        Assert.Equal((3 * 4) * (5 + 3), pade.P + pade.Q);
        Assert.Equal(((2 - 3) * (2 - 4)) * (5 - 3), pade.P - pade.Q);

        // 3. F# ManifoldDsl evaluation on GaussManifoldPoint without division
        var pExpr = ManifoldExpr.NewPolar(new PolarPoint(128, 1, 41));
        var quotExpr = pExpr / pExpr;
        GaussManifoldPoint res = ManifoldDsl.evalOnGaussManifold(GaussManifoldPoint.One, quotExpr);
        Assert.True(res.IsProjectiveIdentity);
    }
}
