using System.Text;

namespace Guiders.Mathematics;

/// <summary>
/// Univariate polynomial ring F[x] over any field <typeparamref name="F"/>.
/// Implements <see cref="IEuclideanRing{Poly}"/> and <see cref="IDiffRing{Poly}"/>, so:
/// - P1 + P2, P1 - P2, P1 * P2, P1 / P2, P1 % P2 work with standard C# operators;
/// - EuclideanAlgorithms.Gcd(P1, P2) and ExtGcd(P1, P2) work out of the box;
/// - Frac&lt;Poly&lt;F&gt;&gt; automatically forms the rational function field F(x) = { P(x) / Q(x) }!
/// </summary>
public readonly struct Poly<F> : IEuclideanRing<Poly<F>>, IDiffRing<Poly<F>>
    where F : IField<F>
{
    private readonly F[] _coeffs;

    public ReadOnlySpan<F> Coeffs => _coeffs is null ? ReadOnlySpan<F>.Empty : _coeffs;
    public int Degree => (_coeffs is null || _coeffs.Length == 0) ? -1 : _coeffs.Length - 1;
    public bool IsZero => Degree < 0;
    public F LeadingCoeff => Degree < 0 ? F.Zero : _coeffs[^1];

    public Poly(params ReadOnlySpan<F> coeffs)
    {
        int lastNonZero = coeffs.Length - 1;
        while (lastNonZero >= 0 && coeffs[lastNonZero].IsZero)
            lastNonZero--;

        if (lastNonZero < 0)
        {
            _coeffs = [];
        }
        else
        {
            _coeffs = new F[lastNonZero + 1];
            coeffs[..(lastNonZero + 1)].CopyTo(_coeffs);
        }
    }

    public static Poly<F> Zero => new([]);
    public static Poly<F> One => new([F.One]);
    public static Poly<F> X => new([F.Zero, F.One]);
    public static Poly<F> Constant(F value) => new([value]);
    public static Poly<F> FromInt(long value) => new([F.FromInt(value)]);

    public Poly<F> LeadingUnit => IsZero ? One : new([LeadingCoeff]);

    public Poly<F> NormalizeUnit()
    {
        if (IsZero) return Zero;
        F invLead = LeadingCoeff.Reciprocal();
        F[] res = new F[_coeffs.Length];
        for (int i = 0; i < _coeffs.Length; i++)
            res[i] = _coeffs[i] * invLead;
        return new(res);
    }

    /// <summary>
    /// Horner evaluation P(x) at any point x in F.
    /// </summary>
    public F this[F x]
    {
        get
        {
            if (IsZero) return F.Zero;
            F acc = _coeffs[^1];
            for (int i = _coeffs.Length - 2; i >= 0; i--)
                acc = acc * x + _coeffs[i];
            return acc;
        }
    }

    /// <summary>
    /// Formal algebraic derivative D^n P(x) in F[x] for any order n &gt;= 0.
    /// </summary>
    public Poly<F> D(int n = 1)
    {
        ArgumentOutOfRangeException.ThrowIfNegative(n);
        Poly<F> cur = this;
        for (int step = 0; step < n; step++)
        {
            if (cur.Degree <= 0) return Zero;
            F[] res = new F[cur._coeffs.Length - 1];
            for (int i = 1; i < cur._coeffs.Length; i++)
                res[i - 1] = cur._coeffs[i] * F.FromInt(i);
            cur = new(res);
        }
        return cur;
    }

    public static (Poly<F> Quotient, Poly<F> Remainder) DivRem(Poly<F> left, Poly<F> right)
    {
        if (right.IsZero)
            throw new DivideByZeroException("Polynomial division by zero.");
        if (left.IsZero || left.Degree < right.Degree)
            return (Zero, left);

        F[] rem = new F[left._coeffs.Length];
        Array.Copy(left._coeffs, rem, left._coeffs.Length);
        int qLen = left.Degree - right.Degree + 1;
        F[] quot = new F[qLen];
        for (int i = 0; i < qLen; i++)
            quot[i] = F.Zero;

        F invRightLead = right.LeadingCoeff.Reciprocal();
        int rDeg = right.Degree;

        for (int i = left.Degree; i >= rDeg; i--)
        {
            if (rem[i].IsZero) continue;
            F factor = rem[i] * invRightLead;
            int shift = i - rDeg;
            quot[shift] = factor;
            for (int j = 0; j <= rDeg; j++)
                rem[shift + j] = rem[shift + j] - factor * right._coeffs[j];
        }

        return (new(quot), new(rem));
    }

    public static Poly<F> operator +(Poly<F> left, Poly<F> right)
    {
        if (left.IsZero) return right;
        if (right.IsZero) return left;
        int maxLen = Math.Max(left._coeffs.Length, right._coeffs.Length);
        F[] res = new F[maxLen];
        for (int i = 0; i < maxLen; i++)
        {
            F a = i < left._coeffs.Length ? left._coeffs[i] : F.Zero;
            F b = i < right._coeffs.Length ? right._coeffs[i] : F.Zero;
            res[i] = a + b;
        }
        return new(res);
    }

    public static Poly<F> operator -(Poly<F> left, Poly<F> right)
    {
        if (right.IsZero) return left;
        if (left.IsZero) return -right;
        int maxLen = Math.Max(left._coeffs.Length, right._coeffs.Length);
        F[] res = new F[maxLen];
        for (int i = 0; i < maxLen; i++)
        {
            F a = i < left._coeffs.Length ? left._coeffs[i] : F.Zero;
            F b = i < right._coeffs.Length ? right._coeffs[i] : F.Zero;
            res[i] = a - b;
        }
        return new(res);
    }

    public static Poly<F> operator -(Poly<F> value)
    {
        if (value.IsZero) return Zero;
        F[] res = new F[value._coeffs.Length];
        for (int i = 0; i < res.Length; i++)
            res[i] = -value._coeffs[i];
        return new(res);
    }

    public static Poly<F> operator *(Poly<F> left, Poly<F> right)
    {
        if (left.IsZero || right.IsZero) return Zero;
        F[] res = new F[left._coeffs.Length + right._coeffs.Length - 1];
        for (int i = 0; i < res.Length; i++)
            res[i] = F.Zero;

        for (int i = 0; i < left._coeffs.Length; i++)
        {
            if (left._coeffs[i].IsZero) continue;
            for (int j = 0; j < right._coeffs.Length; j++)
                res[i + j] = res[i + j] + left._coeffs[i] * right._coeffs[j];
        }
        return new(res);
    }

    public static Poly<F> operator /(Poly<F> left, Poly<F> right) => DivRem(left, right).Quotient;
    public static Poly<F> operator %(Poly<F> left, Poly<F> right) => DivRem(left, right).Remainder;

    public static implicit operator Poly<F>(F constant) => new([constant]);
    public static implicit operator Poly<F>(long constant) => FromInt(constant);

    public bool Equals(Poly<F> other)
    {
        if (Degree != other.Degree) return false;
        for (int i = 0; i <= Degree; i++)
            if (!_coeffs[i].Equals(other._coeffs[i]))
                return false;
        return true;
    }

    public override bool Equals(object? obj) => obj is Poly<F> other && Equals(other);
    public override int GetHashCode() => Degree < 0 ? 0 : HashCode.Combine(Degree, _coeffs[0], _coeffs[^1]);
    public static bool operator ==(Poly<F> left, Poly<F> right) => left.Equals(right);
    public static bool operator !=(Poly<F> left, Poly<F> right) => !left.Equals(right);

    public override string ToString()
    {
        if (IsZero) return "0";
        var sb = new StringBuilder();
        for (int i = Degree; i >= 0; i--)
        {
            if (_coeffs[i].IsZero) continue;
            if (sb.Length > 0) sb.Append(" + ");
            sb.Append(i == 0 ? $"{_coeffs[i]}" : i == 1 ? $"{_coeffs[i]}*x" : $"{_coeffs[i]}*x^{i}");
        }
        return sb.ToString();
    }
}

/// <summary>
/// Rational function extensions for Frac&lt;Poly&lt;F&gt;&gt; (Ostrogradsky–Hermite reduction and quotient derivative towers).
/// </summary>
public static class RatFuncExtensions
{
    /// <summary>
    /// Exact n-th derivative D^n(P/Q) in the rational function field F(x).
    /// </summary>
    public static Frac<Poly<F>> D<F>(this Frac<Poly<F>> rat, int n = 1) where F : IField<F>
    {
        ArgumentOutOfRangeException.ThrowIfNegative(n);
        Frac<Poly<F>> cur = rat;
        for (int i = 0; i < n; i++)
            cur = new(cur.Num.D(1) * cur.Den - cur.Num * cur.Den.D(1), cur.Den * cur.Den);
        return cur;
    }

    /// <summary>
    /// Ostrogradsky–Hermite algebraic reduction: decomposes ∫ (A / D) dx = RationalPart + ∫ (LogNum / SquareFreeDen) dx
    /// purely via Euclidean polynomial GCD and Extended Bézout GCD without numerical root-finding.
    /// </summary>
    public static (Frac<Poly<F>> PolyAndRationalPart, Frac<Poly<F>> SquareFreeIntegrand) HermiteReduce<F>(
        this Frac<Poly<F>> integrand) where F : IField<F>
    {
        (Poly<F> polyQuot, Poly<F> a) = Poly<F>.DivRem(integrand.Num, integrand.Den);
        Poly<F> d = integrand.Den;

        // Integrate polynomial quotient term-by-term: ∫ c_k x^k dx = c_k / (k+1) x^{k+1}
        Poly<F> polyInt = Poly<F>.Zero;
        if (!polyQuot.IsZero)
        {
            ReadOnlySpan<F> qc = polyQuot.Coeffs;
            F[] intCoeffs = new F[qc.Length + 1];
            intCoeffs[0] = F.Zero;
            for (int i = 0; i < qc.Length; i++)
                intCoeffs[i + 1] = qc[i] / F.FromInt(i + 1);
            polyInt = new Poly<F>(intCoeffs);
        }

        Frac<Poly<F>> rationalPart = new(polyInt, Poly<F>.One);

        // Square-free decomposition of d and iterative Hermite reduction:
        // At each step, let dMinus = gcd(d, d'), dStar = d / dMinus.
        // The highest-multiplicity factor block is isolated until dMinus has degree 0.
        while (true)
        {
            Poly<F> dMinus = EuclideanAlgorithms.Gcd(d, d.D());
            if (dMinus.Degree <= 0)
                break;

            Poly<F> dStar = d / dMinus;
            // Count highest multiplicity m >= 2 and isolate top factor V of multiplicity m in d
            int m = 1;
            Poly<F> cur = dMinus;
            Poly<F> prev = dStar;
            while (cur.Degree > 0)
            {
                m++;
                Poly<F> next = EuclideanAlgorithms.Gcd(cur, cur.D());
                prev = cur / next;
                cur = next;
            }

            Poly<F> v = prev; // square-free factor of multiplicity m >= 2
            Poly<F> vPowM = Poly<F>.One;
            for (int k = 0; k < m; k++) vPowM = vPowM * v;
            Poly<F> vPowMMinus1 = vPowM / v;
            Poly<F> u = d / vPowM;

            // Solve A = B * (-(m - 1) * U * V') + C * V via ExtGcd(-(m - 1) * U * V', V) = 1
            Poly<F> coeffB = Poly<F>.FromInt(-(m - 1)) * u * v.D();
            (Poly<F> g, Poly<F> s, _) = EuclideanAlgorithms.ExtGcd(coeffB, v);
            Poly<F> b = ((a * s) / g) % v;
            Poly<F> c = (a - b * coeffB) / v;

            // Add B / V^{m-1} to rationalPart and update integrand to (C - B' * U) / (U * V^{m-1})
            rationalPart = rationalPart + new Frac<Poly<F>>(b, vPowMMinus1);
            a = c - b.D() * u;
            d = u * vPowMMinus1;
        }

        return (rationalPart, new Frac<Poly<F>>(a, d));
    }
}
