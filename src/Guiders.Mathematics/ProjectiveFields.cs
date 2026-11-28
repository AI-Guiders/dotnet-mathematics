using System.Numerics;

namespace Guiders.Mathematics;

/// <summary>
/// Homogeneous Gaussian Manifold Point (X : Y : R) ∈ ℤ³ representing (X + i Y) / R in ℚ(i) without division
/// (Theorem 1.1 / Theorem 34 in Constructive/RotatorQuadrature.lean).
/// Division z1 / z2 is performed purely polynomially via gaussFieldInv(X, Y, R) = (R*X, -R*Y, X² + Y²).
/// </summary>
public readonly record struct GaussManifoldPoint(BigInteger X, BigInteger Y, BigInteger R) :
    IManifoldAlgebra<GaussManifoldPoint>,
    IProjectable<GaussManifoldPoint, CVal>,
    IProjectable<GaussManifoldPoint, QVal>
{
    public static GaussManifoldPoint Zero => new(0, 0, 1);
    public static GaussManifoldPoint One => new(1, 0, 1);
    public static GaussManifoldPoint I => new(0, 1, 1);
    public static GaussManifoldPoint Infinity => new(1, 0, 0);

    public bool IsProjectiveZero => X.IsZero && Y.IsZero && !R.IsZero;
    public bool IsProjectiveIdentity => X == R && Y.IsZero && !R.IsZero;

    /// <summary>
    /// Exact division-free multiplicative inverse gaussFieldInv(X, Y, R) = (R*X, -R*Y, X² + Y²) (Theorem 34(2)).
    /// Satisfies z * z.ProjectiveInverse() = (R(X²+Y²), 0, R(X²+Y²)) ~ (1 : 0 : 1).
    /// </summary>
    public GaussManifoldPoint ProjectiveInverse()
        => new(R * X, -(R * Y), X * X + Y * Y);

    public static GaussManifoldPoint operator +(GaussManifoldPoint z1, GaussManifoldPoint z2)
        => new(z1.X * z2.R + z2.X * z1.R, z1.Y * z2.R + z2.Y * z1.R, z1.R * z2.R);

    public static GaussManifoldPoint operator -(GaussManifoldPoint z1, GaussManifoldPoint z2)
        => new(z1.X * z2.R - z2.X * z1.R, z1.Y * z2.R - z2.Y * z1.R, z1.R * z2.R);

    public static GaussManifoldPoint operator -(GaussManifoldPoint z)
        => new(-z.X, -z.Y, z.R);

    public static GaussManifoldPoint operator *(GaussManifoldPoint z1, GaussManifoldPoint z2)
        => new(z1.X * z2.X - z1.Y * z2.Y, z1.X * z2.Y + z1.Y * z2.X, z1.R * z2.R);

    /// <summary>
    /// Division on the manifold is polynomial multiplication by ProjectiveInverse() (zero division operations!).
    /// </summary>
    public static GaussManifoldPoint operator /(GaussManifoldPoint z1, GaussManifoldPoint z2)
        => z1 * z2.ProjectiveInverse();

    public static GaussManifoldPoint operator ^(GaussManifoldPoint value, int exponent)
    {
        if (exponent == 0) return One;
        GaussManifoldPoint b = exponent < 0 ? value.ProjectiveInverse() : value;
        int e = Math.Abs(exponent);
        GaussManifoldPoint acc = One;
        for (int i = 0; i < e; i++)
            acc = acc * b;
        return acc;
    }

    /// <summary>
    /// Projective equivalence (X1 : Y1 : R1) ~ (X2 : Y2 : R2) ⟺ X1*R2 == X2*R1 &amp;&amp; Y1*R2 == Y2*R1.
    /// </summary>
    public bool IsProjectivelyEquivalentTo(GaussManifoldPoint other)
        => X * other.R == other.X * R && Y * other.R == other.Y * R;

    public static CVal ProjectTo(GaussManifoldPoint z)
        => new(new QVal(z.X, z.R), new QVal(z.Y, z.R));

    static QVal IProjectable<GaussManifoldPoint, QVal>.ProjectTo(GaussManifoldPoint z)
        => new(z.X, z.R);
}

/// <summary>
/// Homogeneous Quadratic Manifold Point (A : B : D) ∈ ℤ³ representing (A + B√m) / D in ℚ(√m) (m = d - 1 = 2)
/// with division-free inverse quadFieldInv_m(a, b, D) = (D*a, -D*b, a² - m*b²) (Theorem 34(3) &amp; Theorem 39(1)).
/// </summary>
public readonly record struct QuadManifoldPoint(BigInteger A, BigInteger B, BigInteger D, int RadicandM = 2) :
    IManifoldAlgebra<QuadManifoldPoint>,
    IProjectable<QuadManifoldPoint, RBracket>
{
    public static QuadManifoldPoint Zero => new(0, 0, 1, 2);
    public static QuadManifoldPoint One => new(1, 0, 1, 2);
    public static QuadManifoldPoint Sqrt2 => new(0, 1, 1, 2);

    public bool IsProjectiveZero => A.IsZero && B.IsZero && !D.IsZero;

    /// <summary>
    /// Division-free Pell norm inverse quadFieldInv_m(a, b, D) = (D*a, -D*b, a² - m*b²).
    /// </summary>
    public QuadManifoldPoint ProjectiveInverse()
        => new(D * A, -(D * B), A * A - RadicandM * B * B, RadicandM);

    public static QuadManifoldPoint operator +(QuadManifoldPoint w1, QuadManifoldPoint w2)
        => new(w1.A * w2.D + w2.A * w1.D, w1.B * w2.D + w2.B * w1.D, w1.D * w2.D, w1.RadicandM);

    public static QuadManifoldPoint operator -(QuadManifoldPoint w1, QuadManifoldPoint w2)
        => new(w1.A * w2.D - w2.A * w1.D, w1.B * w2.D - w2.B * w1.D, w1.D * w2.D, w1.RadicandM);

    public static QuadManifoldPoint operator -(QuadManifoldPoint w)
        => new(-w.A, -w.B, w.D, w.RadicandM);

    public static QuadManifoldPoint operator *(QuadManifoldPoint w1, QuadManifoldPoint w2)
        => new(w1.A * w2.A + w1.RadicandM * w1.B * w2.B, w1.A * w2.B + w1.B * w2.A, w1.D * w2.D, w1.RadicandM);

    public static QuadManifoldPoint operator /(QuadManifoldPoint w1, QuadManifoldPoint w2)
        => w1 * w2.ProjectiveInverse();

    public static QuadManifoldPoint operator ^(QuadManifoldPoint value, int exponent)
    {
        if (exponent == 0) return One;
        QuadManifoldPoint b = exponent < 0 ? value.ProjectiveInverse() : value;
        int e = Math.Abs(exponent);
        QuadManifoldPoint acc = new(1, 0, 1, b.RadicandM);
        for (int i = 0; i < e; i++)
            acc = acc * b;
        return acc;
    }

    public bool IsProjectivelyEquivalentTo(QuadManifoldPoint other)
        => A * other.D == other.A * D && B * other.D == other.B * D;

    /// <summary>
    /// Projects (A + B√2)/D into a bilateral rational bracket [pL/qL, pR/qR] ⊂ ℝ using the Padé–SL₂(ℤ) Pell bracket
    /// for √2 ∈ [577/408, 1393/985] (Theorem 41).
    /// </summary>
    public static RBracket ProjectTo(QuadManifoldPoint w)
    {
        // Unimodular SL₂(ℤ) Pell convergents for √2: 1393/985 < √2 < 577/408 (Wronskian 577*985 - 1393*408 = +1)
        BigInteger pLow = 1393, qLow = 985;
        BigInteger pHigh = 577, qHigh = 408;
        if (w.B >= 0)
        {
            return new(
                w.A * qLow + w.B * pLow, w.D * qLow,
                w.A * qHigh + w.B * pHigh, w.D * qHigh);
        }
        return new(
            w.A * qHigh + w.B * pHigh, w.D * qHigh,
            w.A * qLow + w.B * pLow, w.D * qLow);
    }
}

/// <summary>
/// Homogeneous 5-tuple (a0, a1, a2, a3, D) ∈ ℤ⁵ in the cyclotomic field ℚ(i, √2) = ℚ(ζ₈)
/// representing (a0 + a1*√2 + a2*i + a3*i√2) / D (Theorem 1.1(3) &amp; Theorem 39 in Constructive/ProjectiveFieldCalculus.lean).
/// </summary>
public readonly record struct Cyclotomic8Point(BigInteger A0, BigInteger A1, BigInteger A2, BigInteger A3, BigInteger D)
{
    public static Cyclotomic8Point One => new(1, 0, 0, 0, 1);
    public static Cyclotomic8Point I => new(0, 0, 1, 0, 1);
    /// <summary>
    /// Primitive 8th root of unity ζ₈ = (1 + i)√2 / 2 = (0, 1, 0, 1, 2) satisfying ζ₈² ~ i, ζ₈⁴ ~ -1, ζ₈⁸ ~ +1.
    /// </summary>
    public static Cyclotomic8Point Zeta8 => new(0, 1, 0, 1, 2);

    public Cyclotomic8Point Conjugate() => new(A0, A1, -A2, -A3, D);

    public static Cyclotomic8Point operator +(Cyclotomic8Point u, Cyclotomic8Point v)
        => new(
            u.A0 * v.D + v.A0 * u.D,
            u.A1 * v.D + v.A1 * u.D,
            u.A2 * v.D + v.A2 * u.D,
            u.A3 * v.D + v.A3 * u.D,
            u.D * v.D);

    public static Cyclotomic8Point operator *(Cyclotomic8Point u, Cyclotomic8Point v)
        => new(
            u.A0 * v.A0 + 2 * u.A1 * v.A1 - u.A2 * v.A2 - 2 * u.A3 * v.A3,
            u.A0 * v.A1 + u.A1 * v.A0 - u.A2 * v.A3 - u.A3 * v.A2,
            u.A0 * v.A2 + 2 * u.A1 * v.A3 + u.A2 * v.A0 + 2 * u.A3 * v.A1,
            u.A0 * v.A3 + u.A1 * v.A2 + u.A2 * v.A1 + u.A3 * v.A0,
            u.D * v.D);

    public bool IsProjectivelyEquivalentTo(Cyclotomic8Point other)
        => A0 * other.D == other.A0 * D
        && A1 * other.D == other.A1 * D
        && A2 * other.D == other.A2 * D
        && A3 * other.D == other.A3 * D;
}
