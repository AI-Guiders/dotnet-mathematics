using System.Numerics;

namespace Guiders.Mathematics;

/// <summary>
/// Pole-free Functional Quotient (f : g) on the manifold (Theorem 1.2 / Theorems 35, 38, 39 in Constructive/ProjectiveFieldCalculus.lean).
/// All arithmetic (+, -, *, /) and arbitrary-order derivatives D(n) operate on homogeneous pairs (Numer : Denom) without division:
/// - Division (f1 : g1) / (f2 : g2) = (f1 * g2 : g1 * f2)
/// - Higher derivative D(n, (f : g)) = (N_n(x) : G_n(x)) via N_{k+1}(x) = N_k(x+1)*g(x) - N_k(x)*g(x+k+1) and G_n(x) = ∏_{j=0}^n g(x+j).
/// </summary>
public readonly struct ManifoldFunc : IManifoldDiff<ManifoldFunc>
{
    private readonly Func<long, BigInteger>? _num;
    private readonly Func<long, BigInteger>? _den;

    public Func<long, BigInteger> Numer => _num ?? (_ => BigInteger.Zero);
    public Func<long, BigInteger> Denom => _den ?? (_ => BigInteger.One);

    public ManifoldFunc(Func<long, BigInteger> numer, Func<long, BigInteger>? denom = null)
    {
        _num = numer;
        _den = denom ?? (_ => BigInteger.One);
    }

    public static ManifoldFunc X => new(x => new BigInteger(x));
    public static ManifoldFunc Constant(long c) => new(_ => new BigInteger(c));

    /// <summary>
    /// Pole-free Weierstrass denominator function R_Q(x) = C_Q(x)² + S_Q(x)² satisfying 2 R_Q(x) ≥ Q² ≥ 1 for all x ∈ ℤ.
    /// </summary>
    public static ManifoldFunc WeierstrassRadius(long q)
        => new(x =>
        {
            long c = PolarPoint.ProjCQ(q, x);
            long s = PolarPoint.ProjSQ(q, x);
            return new BigInteger(c * c + s * s);
        });

    /// <summary>
    /// Evaluates the homogeneous pair (N(x) : G(x)) at integer point x and projects into ℚ.
    /// </summary>
    public QVal ProjectAt(long x) => new(Numer(x), Denom(x));

    /// <summary>
    /// Discrete two-function Wronskian W(f, g)(x) = f(x)(Dg)(x) - g(x)(Df)(x) (Theorem 35).
    /// </summary>
    public static ManifoldFunc Wronskian(ManifoldFunc f, ManifoldFunc g)
        => new(x =>
        {
            BigInteger fx = f.Numer(x), dfx = f.Numer(x + 1) - fx;
            BigInteger gx = g.Numer(x), dgx = g.Numer(x + 1) - gx;
            return fx * dgx - gx * dfx;
        });

    /// <summary>
    /// Closed pole-free quotient derivative tower D^n(f / g)(x) = (N_n(x) : G_n(x)) for any order n ≥ 0 (Theorem 38 &amp; 39):
    /// N_0(x) = f(x), N_{k+1}(x) = N_k(x+1)*g(x) - N_k(x)*g(x+k+1), G_n(x) = ∏_{j=0}^n g(x+j).
    /// </summary>
    public ManifoldFunc D(int n = 1)
    {
        ArgumentOutOfRangeException.ThrowIfNegative(n);
        if (n == 0) return this;

        Func<long, BigInteger> f = Numer;
        Func<long, BigInteger> g = Denom;

        Func<long, BigInteger> curNum = f;
        for (int k = 0; k < n; k++)
        {
            int shift = k + 1;
            Func<long, BigInteger> prev = curNum;
            curNum = x => prev(x + 1) * g(x) - prev(x) * g(x + shift);
        }

        Func<long, BigInteger> curDen = x =>
        {
            BigInteger prod = BigInteger.One;
            for (int j = 0; j <= n; j++)
                prod *= g(x + j);
            return prod;
        };

        return new(curNum, curDen);
    }

    /// <summary>
    /// Discrete Newton–Leibniz definite integral ∑_{x=0}^{upper-1} Numer(x) on the manifold (Theorem 1.1).
    /// </summary>
    public BigInteger IntegrateNumer(long upper)
    {
        BigInteger sum = BigInteger.Zero;
        for (long x = 0; x < upper; x++)
            sum += Numer(x);
        return sum;
    }

    public static ManifoldFunc operator +(ManifoldFunc a, ManifoldFunc b)
        => new(x => a.Numer(x) * b.Denom(x) + b.Numer(x) * a.Denom(x), x => a.Denom(x) * b.Denom(x));

    public static ManifoldFunc operator -(ManifoldFunc a, ManifoldFunc b)
        => new(x => a.Numer(x) * b.Denom(x) - b.Numer(x) * a.Denom(x), x => a.Denom(x) * b.Denom(x));

    public static ManifoldFunc operator -(ManifoldFunc a)
        => new(x => -a.Numer(x), a.Denom);

    public static ManifoldFunc operator *(ManifoldFunc a, ManifoldFunc b)
        => new(x => a.Numer(x) * b.Numer(x), x => a.Denom(x) * b.Denom(x));

    /// <summary>
    /// Projective function division (f1 : g1) / (f2 : g2) = (f1 * g2 : g1 * f2) without division!
    /// </summary>
    public static ManifoldFunc operator /(ManifoldFunc a, ManifoldFunc b)
        => new(x => a.Numer(x) * b.Denom(x), x => a.Denom(x) * b.Numer(x));
}

/// <summary>
/// Polynomials on the manifold in the natural falling-factorial (Pochhammer) basis:
/// P(x) = (1 / Denom) * ∑_{k=0}^m Coeffs[k] * x^{\underline{k}}, where x^{\underline{k}} = x(x-1)...(x-k+1)
/// (Theorem 3 &amp; Theorem 38 in Constructive/RotatorQuadrature.lean &amp; ProjectiveFieldCalculus.lean).
/// In this basis, difference differentiation D(x^{\underline{k}}) = k * x^{\underline{k-1}} and discrete integration
/// ∑_{x=0}^{N-1} x^{\underline{k}} = N^{\underline{k+1}} / (k + 1) are exact index shifts without remainder!
/// </summary>
public readonly struct PochhammerPoly : IManifoldDiff<PochhammerPoly>
{
    private readonly BigInteger[] _coeffs;
    public BigInteger Denom { get; }

    public ReadOnlySpan<BigInteger> Coeffs => _coeffs is null ? ReadOnlySpan<BigInteger>.Empty : _coeffs;
    public int Degree => (_coeffs is null || _coeffs.Length == 0) ? -1 : _coeffs.Length - 1;

    public PochhammerPoly(ReadOnlySpan<BigInteger> coeffs, BigInteger denom)
    {
        Denom = denom.IsZero ? BigInteger.One : denom;
        int last = coeffs.Length - 1;
        while (last >= 0 && coeffs[last].IsZero) last--;
        if (last < 0)
        {
            _coeffs = [];
        }
        else
        {
            _coeffs = new BigInteger[last + 1];
            coeffs[..(last + 1)].CopyTo(_coeffs);
        }
    }

    public PochhammerPoly(params ReadOnlySpan<BigInteger> coeffs) : this(coeffs, BigInteger.One) { }

    public static BigInteger FallingFactorial(long x, int k)
    {
        BigInteger prod = BigInteger.One;
        for (int j = 0; j < k; j++)
            prod *= (x - j);
        return prod;
    }

    public QVal ProjectAt(long x)
    {
        BigInteger sum = BigInteger.Zero;
        for (int k = 0; k <= Degree; k++)
            if (!_coeffs[k].IsZero)
                sum += _coeffs[k] * FallingFactorial(x, k);
        return new(sum, Denom);
    }

    /// <summary>
    /// Exact n-th difference derivative D^n(x^{\underline{k}}) = k^{\underline{n}} * x^{\underline{k-n}} in O(deg) shifts.
    /// </summary>
    public PochhammerPoly D(int n = 1)
    {
        ArgumentOutOfRangeException.ThrowIfNegative(n);
        if (n == 0) return this;
        if (Degree < n) return new([], Denom);

        BigInteger[] res = new BigInteger[Degree - n + 1];
        for (int k = n; k <= Degree; k++)
            res[k - n] = _coeffs[k] * FallingFactorial(k, n);
        return new(res, Denom);
    }

    /// <summary>
    /// Exact discrete antiderivative (indefinite integral) ∫ x^{\underline{k}} Δx = x^{\underline{k+1}} / (k + 1)
    /// carried homogeneously without division.
    /// </summary>
    public PochhammerPoly Antiderivative()
    {
        if (Degree < 0) return new([], Denom);
        BigInteger lcmScale = BigInteger.One;
        for (int k = 1; k <= Degree + 1; k++)
            lcmScale *= k;

        BigInteger[] res = new BigInteger[Degree + 2];
        res[0] = BigInteger.Zero;
        for (int k = 0; k <= Degree; k++)
            res[k + 1] = _coeffs[k] * (lcmScale / (k + 1));

        return new(res, Denom * lcmScale);
    }

    /// <summary>
    /// Exact definite integral ∑_{x=0}^{upper-1} P(x) = Antiderivative.ProjectAt(upper) via Newton–Leibniz (Theorem 3).
    /// </summary>
    public QVal Integrate(long upper) => Antiderivative().ProjectAt(upper);

    public static PochhammerPoly operator +(PochhammerPoly a, PochhammerPoly b)
    {
        int len = Math.Max(a.Degree + 1, b.Degree + 1);
        BigInteger[] res = new BigInteger[len];
        for (int i = 0; i < len; i++)
        {
            BigInteger ca = i <= a.Degree ? a._coeffs[i] : BigInteger.Zero;
            BigInteger cb = i <= b.Degree ? b._coeffs[i] : BigInteger.Zero;
            res[i] = ca * b.Denom + cb * a.Denom;
        }
        return new(res, a.Denom * b.Denom);
    }

    public static PochhammerPoly operator -(PochhammerPoly a, PochhammerPoly b)
    {
        int len = Math.Max(a.Degree + 1, b.Degree + 1);
        BigInteger[] res = new BigInteger[len];
        for (int i = 0; i < len; i++)
        {
            BigInteger ca = i <= a.Degree ? a._coeffs[i] : BigInteger.Zero;
            BigInteger cb = i <= b.Degree ? b._coeffs[i] : BigInteger.Zero;
            res[i] = ca * b.Denom - cb * a.Denom;
        }
        return new(res, a.Denom * b.Denom);
    }
}

/// <summary>
/// 3D Cuboctahedron O₂(3) Archimedes-Belt Cubature &amp; Scale-b Fresnel–Gauss–Plancherel Quadratures
/// (Theorem 1.2, Theorem 1.4 / Theorems 2, 3, 39, 40 in Constructive/RotatorQuadrature.lean &amp; ProjectiveFieldCalculus.lean).
/// </summary>
public static class CuboctahedronCubature
{
    public static readonly (int Ex, int Ey, int Ez)[] VerticesO2 =
    [
        (-1, -1, 0), (-1, 1, 0), (1, -1, 0), (1, 1, 0),
        (-1, 0, -1), (-1, 0, 1), (1, 0, -1), (1, 0, 1),
        (0, -1, -1), (0, -1, 1), (0, 1, -1), (0, 1, 1)
    ];

    /// <summary>
    /// 3D Cuboctahedron continuum integrator Î_{O₂(3)}(F) = 12 * F(0,0,0) + ∑_{e ∈ O₂(3)} F(e)
    /// whose Archimedes belts automatically form Simpson weights (4, 16, 4) = 4 * (1, 4, 1) with total weight 24 (Theorem 3).
    /// </summary>
    public static QVal Integrate3D(Func<int, int, int, long> f3D)
    {
        long sum = 12L * f3D(0, 0, 0);
        foreach (var (ex, ey, ez) in VerticesO2)
            sum += f3D(ex, ey, ez);
        return new(sum, 24);
    }

    /// <summary>
    /// General symbolic scale-b Fresnel integral C_Fresnel(b) = S_Fresnel(b) = 4 * b³
    /// on ring N_ring(b) = 8b², Q(b) = 2b², bisector K_P(b) = b² (at b = 8: 32 * 64 = 2048) (Theorem 40).
    /// </summary>
    public static (long CFresnel, long SFresnel, long RingPeriod, long QuarterPeriod, long Bisector) FresnelScaleB(long b)
    {
        long bis = b * b;
        long q = 2 * bis;
        long nRing = 8 * bis;
        long total = 4 * b * bis;
        return (total, total, nRing, q, bis);
    }
}
