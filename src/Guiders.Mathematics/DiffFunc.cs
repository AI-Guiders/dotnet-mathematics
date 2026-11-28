namespace Guiders.Mathematics;

/// <summary>
/// First-class functional differential ring and field DiffFunc&lt;T&gt; over any ring/field <typeparamref name="T"/>.
/// Allows writing natural algebraic expressions on functions:
/// <code>
///   var h = (f + g) / (f * g + 1);
///   var dh = h.D();
///   var d3h = DiffFunc.QuotientDerivTower(f, g, order: 3);
/// </code>
/// Mirrors the pole-free quotient derivative tower D^n(f/g) = N_n(x) / G_n(x) from Constructive/ProjectiveFieldCalculus.lean.
/// </summary>
public readonly struct DiffFunc<T> : IRing<DiffFunc<T>>, IDiffRing<DiffFunc<T>>
    where T : IRing<T>
{
    private readonly Func<long, T>? _eval;

    public DiffFunc(Func<long, T> eval) => _eval = eval;

    public T this[long x] => _eval is null ? T.Zero : _eval(x);

    public static DiffFunc<T> Zero => new(_ => T.Zero);
    public static DiffFunc<T> One => new(_ => T.One);
    public bool IsZero => _eval is null;
    public static DiffFunc<T> FromInt(long value) => new(_ => T.FromInt(value));

    /// <summary>
    /// Identity coordinate function x ↦ x.
    /// </summary>
    public static DiffFunc<T> X => new(T.FromInt);

    /// <summary>
    /// Forward difference derivative operator (Df)(x) = f(x + 1) - f(x).
    /// </summary>
    public DiffFunc<T> D()
    {
        var self = this;
        return new(x => self[x + 1] - self[x]);
    }

    /// <summary>
    /// Higher difference derivative operator (D^n f)(x).
    /// </summary>
    public DiffFunc<T> D(int order)
    {
        DiffFunc<T> cur = this;
        for (int i = 0; i < order; i++)
            cur = cur.D();
        return cur;
    }

    /// <summary>
    /// Two-function discrete Wronskian W(f, g)(x) = f(x)(Dg)(x) - g(x)(Df)(x).
    /// </summary>
    public static DiffFunc<T> Wronskian(DiffFunc<T> f, DiffFunc<T> g)
    {
        DiffFunc<T> df = f.D();
        DiffFunc<T> dg = g.D();
        return new(x => f[x] * dg[x] - g[x] * df[x]);
    }

    /// <summary>
    /// Pole-free quotient derivative tower numerator N_n(f, g)(x) and denominator G_n(g)(x)
    /// such that D^n(f / g)(x) = N_n(x) / G_n(x) for all n ≥ 0 without division (Theorem 38 &amp; 39 in ProjectiveFieldCalculus.lean):
    /// - N_0(x) = f(x), N_{n+1}(x) = N_n(x + 1) g(x) - N_n(x) g(x + n + 1)
    /// - G_n(x) = ∏_{j=0}^n g(x + j).
    /// </summary>
    public static (DiffFunc<T> Numer, DiffFunc<T> Denom) QuotientDerivTower(DiffFunc<T> f, DiffFunc<T> g, int order)
    {
        ArgumentOutOfRangeException.ThrowIfNegative(order);

        DiffFunc<T> numer = f;
        for (int k = 0; k < order; k++)
        {
            int step = k + 1;
            DiffFunc<T> prevNumer = numer;
            numer = new(x => prevNumer[x + 1] * g[x] - prevNumer[x] * g[x + step]);
        }

        DiffFunc<T> denom = new(x =>
        {
            T prod = T.One;
            for (int j = 0; j <= order; j++)
                prod = prod * g[x + j];
            return prod;
        });

        return (numer, denom);
    }

    public static DiffFunc<T> operator +(DiffFunc<T> left, DiffFunc<T> right)
        => new(x => left[x] + right[x]);

    public static DiffFunc<T> operator -(DiffFunc<T> left, DiffFunc<T> right)
        => new(x => left[x] - right[x]);

    public static DiffFunc<T> operator -(DiffFunc<T> value)
        => new(x => -value[x]);

    public static DiffFunc<T> operator *(DiffFunc<T> left, DiffFunc<T> right)
        => new(x => left[x] * right[x]);

    /// <summary>
    /// Exact pointwise division (f / g)(x) when the codomain T is a field.
    /// </summary>
    public static DiffFunc<F> Divide<F>(DiffFunc<F> left, DiffFunc<F> right) where F : IField<F>
        => new(x => left[x] / right[x]);

    public static implicit operator DiffFunc<T>(long constant) => FromInt(constant);

    public bool Equals(DiffFunc<T> other) => ReferenceEquals(_eval, other._eval);
    public override bool Equals(object? obj) => obj is DiffFunc<T> other && Equals(other);
    public override int GetHashCode() => _eval?.GetHashCode() ?? 0;
    public static bool operator ==(DiffFunc<T> left, DiffFunc<T> right) => left.Equals(right);
    public static bool operator !=(DiffFunc<T> left, DiffFunc<T> right) => !left.Equals(right);
}
