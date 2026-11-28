using Xunit;
using Guiders.Mathematics.Symbolic;
using static Guiders.Mathematics.Operators;
using Q = Guiders.Mathematics.Frac<Guiders.Mathematics.BigIntRing>;
using ComplexQ = Guiders.Mathematics.Complex<Guiders.Mathematics.Frac<Guiders.Mathematics.BigIntRing>>;
using PolyQ = Guiders.Mathematics.Poly<Guiders.Mathematics.Frac<Guiders.Mathematics.BigIntRing>>;
using RatFuncQ = Guiders.Mathematics.Frac<Guiders.Mathematics.Poly<Guiders.Mathematics.Frac<Guiders.Mathematics.BigIntRing>>>;

namespace Guiders.Mathematics.Tests;

public class AlgebraAndPolarCalculusTests
{
    [Fact]
    public void PolynomialRing_And_RationalFunctionField_NaturalOperators_And_Dn_Work()
    {
        PolyQ x = PolyQ.X;

        // P1 = x^3 + 2x^2 - x + 5
        PolyQ p = x * x * x + 2 * x * x - x + 5;
        Assert.Equal(3 * x * x + 4 * x - 1, D(p));
        Assert.Equal(6 * x + 4, D(2, p));
        Assert.Equal(PolyQ.FromInt(6), D(3, p));

        // Automatic polynomial GCD reduction inside Frac<Poly<Q>> = Q(x)!
        RatFuncQ r1 = new(x * x - 1, x - 1);
        Assert.Equal(x + 1, r1.Num);
        Assert.Equal(PolyQ.One, r1.Den);

        // Rational function arithmetic R1 + R2, R1 * R2, R1 / R2
        RatFuncQ a = new(x, x + 1);
        RatFuncQ b = new(PolyQ.One, x - 1);
        RatFuncQ sum = a + b;
        Assert.Equal(x * x + 1, sum.Num);
        Assert.Equal(x * x - 1, sum.Den);

        // 2nd derivative D(2, 1 / (x + 1)) = 2 / (x + 1)^3
        RatFuncQ invXPlus1 = new(PolyQ.One, x + 1);
        RatFuncQ d2 = D(2, invXPlus1);
        Assert.Equal(PolyQ.FromInt(2), d2.Num);
        Assert.Equal((x + 1) * (x + 1) * (x + 1), d2.Den);
    }

    [Fact]
    public void OstrogradskyHermiteReduction_DecomposesTriplePole_WithoutRootFinding()
    {
        PolyQ x = PolyQ.X;
        PolyQ x2Plus1 = x * x + 1;
        PolyQ den = x2Plus1 * x2Plus1 * x2Plus1; // (x^2 + 1)^3
        RatFuncQ integrand = new(PolyQ.One, den);

        (RatFuncQ ratPart, RatFuncQ sqFreePart) = integrand.HermiteReduce();

        // Derivative D(ratPart) + sqFreePart must equal original 1 / (x^2 + 1)^3!
        RatFuncQ reconstructed = D(ratPart) + sqFreePart;
        Assert.Equal(integrand, reconstructed);
        Assert.Equal(x2Plus1, sqFreePart.Den);
        Assert.Equal(new PolyQ([new Q(3, 8)]), sqFreePart.Num);
    }

    [Fact]
    public void ProjectiveCarrier_And_ComplexField_And_FSharpSymbolicCas_Work()
    {
        // 1. Project<Q, ComplexQ> at infinity t = [1 : 0] maps smoothly to (-1, 0) on S^1 without division by zero
        var inf = Project<Q, ComplexQ>.Infinity;
        var (cosPi, sinPi) = inf.StereographicCircle();
        Assert.Equal(new Q(-1, 1), cosPi.U / cosPi.V);
        Assert.Equal(Q.Zero, sinPi.U / sinPi.V);

        // 2. Gaussian rational field Complex<Q> = Q(i): (3 + 4i) / (3 + 4i) == 1
        var z = new ComplexQ(3, 4);
        Assert.Equal(ComplexQ.One, z * z.Reciprocal());
        Assert.Equal(new Q(25, 1), z.NormSquared());

        // 3. F# Symbolic CAS layer Expr<Q>: build symbolic expression (x^2 - 1) / (x - 1), project to RatFuncQ, and differentiate
        var xSym = Expr<Q>.NewVar("x");
        var oneSym = Expr<Q>.NewConst(Q.One);
        var expr = (xSym * xSym - oneSym) / (xSym - oneSym);

        RatFuncQ projected = SymbolicCas.toRatFunc("x", expr);
        Assert.Equal(PolyQ.X + 1, projected.Num);
        Assert.Equal(PolyQ.One, projected.Den);

        // 2nd symbolic derivative D^2_x (x^3) = 6x evaluated at x = 7 gives 42
        var cubic = xSym * xSym * xSym;
        var d2Cubic = SymbolicCas.D(2, "x", cubic);
        Q valAt7 = SymbolicCas.evalAt("x", new Q(7, 1), d2Cubic);
        Assert.Equal(new Q(42, 1), valAt7);
    }

    [Fact]
    public void DiffFunc_QuotientDerivTower_And_PolarCartesianBijection_AreExact()
    {
        var x = DiffFunc<Q>.X;
        var f = x * x + 1;
        var g = x + 2;

        // Compare 3rd difference derivative D(3, f / g) against pole-free tower N_3(x) / G_3(x)
        var fg = DiffFunc<Q>.Divide(f, g);
        var d3Direct = D(3, fg);
        var (n3, g3) = DiffFunc<Q>.QuotientDerivTower(f, g, order: 3);

        for (long pt = 0; pt <= 10; pt++)
        {
            Assert.Equal(d3Direct[pt], n3[pt] / g3[pt]);
        }

        const long q = 128;
        const long mRad = 13;
        for (long phi = 0; phi < 4 * q; phi++)
        {
            Assert.Equal(q, PolarRotator.WronskianQ(q, phi));
            var (px, py) = PolarRotator.PolarToCartQ(q, mRad, phi);
            Assert.Equal((mRad, phi), PolarRotator.CartToPolarQ(q, px, py));
        }
    }
}
