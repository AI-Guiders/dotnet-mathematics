using Xunit;
using Q = Guiders.Mathematics.Frac<Guiders.Mathematics.BigIntRing>;
using PolyQ = Guiders.Mathematics.Poly<Guiders.Mathematics.Frac<Guiders.Mathematics.BigIntRing>>;
using RatFuncQ = Guiders.Mathematics.Frac<Guiders.Mathematics.Poly<Guiders.Mathematics.Frac<Guiders.Mathematics.BigIntRing>>>;

namespace Guiders.Mathematics.Tests;

public class AlgebraAndPolarCalculusTests
{
    [Fact]
    public void PolynomialRing_And_RationalFunctionField_NaturalOperators_Work()
    {
        PolyQ x = PolyQ.X;

        // P1 = x^2 - 1, P2 = x - 1
        PolyQ p1 = x * x - 1;
        PolyQ p2 = x - 1;

        Assert.Equal(x + 1, p1 / p2);
        Assert.True((p1 % p2).IsZero);

        // Automatic polynomial GCD reduction inside Frac<Poly<Q>> = Q(x)!
        RatFuncQ r1 = new(p1, p2);
        Assert.Equal(x + 1, r1.Num);
        Assert.Equal(PolyQ.One, r1.Den);

        // Rational function arithmetic R1 + R2, R1 * R2, R1 / R2
        RatFuncQ a = new(x, x + 1);
        RatFuncQ b = new(PolyQ.One, x - 1);
        RatFuncQ sum = a + b; // (x(x-1) + (x+1)) / (x^2 - 1) = (x^2 + 1) / (x^2 - 1)
        Assert.Equal(x * x + 1, sum.Num);
        Assert.Equal(x * x - 1, sum.Den);

        RatFuncQ quot = a / b; // x(x-1) / (x+1)
        Assert.Equal(x * (x - 1), quot.Num);
        Assert.Equal(x + 1, quot.Den);
    }

    [Fact]
    public void OstrogradskyHermiteReduction_DecomposesTriplePole_WithoutRootFinding()
    {
        PolyQ x = PolyQ.X;
        PolyQ x2Plus1 = x * x + 1;
        PolyQ den = x2Plus1 * x2Plus1 * x2Plus1; // (x^2 + 1)^3
        RatFuncQ integrand = new(PolyQ.One, den);

        (RatFuncQ ratPart, RatFuncQ sqFreePart) = integrand.HermiteReduce();

        // Derivative of ratPart + sqFreePart must equal original 1 / (x^2 + 1)^3!
        RatFuncQ reconstructed = ratPart.D() + sqFreePart;
        Assert.Equal(integrand, reconstructed);
        Assert.Equal(x2Plus1, sqFreePart.Den);
        Assert.Equal(new PolyQ([new Q(3, 8)]), sqFreePart.Num);
    }

    [Fact]
    public void DiffFunc_QuotientDerivTower_MatchesStepByStepQuotientRule()
    {
        var x = DiffFunc<Q>.X;
        var f = x * x + 1;
        var g = x + 2;

        // Compare 3rd difference derivative of (f / g) against pole-free tower N_3(x) / G_3(x)
        var fg = DiffFunc<Q>.Divide(f, g);
        var d3Direct = fg.D(3);
        var (n3, g3) = DiffFunc<Q>.QuotientDerivTower(f, g, order: 3);

        for (long pt = 0; pt <= 10; pt++)
        {
            Assert.Equal(d3Direct[pt], n3[pt] / g3[pt]);
        }
    }

    [Fact]
    public void PolarCartesianBijection_Wronskian_And_HyperbolicInversion_AreExact()
    {
        const long q = 128;
        const long mRad = 13;

        for (long phi = 0; phi < 4 * q; phi++)
        {
            // 1. Constant Wronskian W_Q(phi) == Q
            Assert.Equal(q, PolarRotator.WronskianQ(q, phi));

            // 2. Bijective Polar <-> Cartesian recovery (M, phi) <-> (X, Y) without square roots
            var (x, y) = PolarRotator.PolarToCartQ(q, mRad, phi);
            var (recM, recPhi) = PolarRotator.CartToPolarQ(q, x, y);
            Assert.Equal(mRad, recM);
            Assert.Equal(phi, recPhi);

            // 3. Minkowski hyperbola identity Ch^2 - Sh^2 == D_hyp^2
            var (ch, sh, dHyp) = PolarRotator.HyperbolicTripleQ(q, phi);
            Assert.Equal(dHyp * dHyp, ch * ch - sh * sh);
        }

        // 4. First-quadrant root-free & log-free inverse hyperbolic invHypQ
        for (long phi = 0; phi <= q; phi++)
        {
            var (ch, sh, dHyp) = PolarRotator.HyperbolicTripleQ(q, phi);
            Assert.Equal(phi, PolarRotator.InvHypQ(q, ch, sh, dHyp));
        }

        // 5. Generic WeierstrassLift<Poly<Q>> produces symbolic polynomials from the exact same method!
        PolyQ phiVar = PolyQ.X;
        PolyQ cPoly = PolyQ.FromInt(q) - phiVar;
        PolyQ sPoly = phiVar;
        var (wX, wY, wR) = PolarRotator.WeierstrassLift(cPoly, sPoly);
        Assert.Equal(wR * wR, wX * wX + wY * wY);
    }
}
