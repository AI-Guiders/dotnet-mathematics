using System.Numerics;

namespace Guiders.Mathematics;

/// <summary>
/// Arbitrary-precision integer ring ℤ implementing <see cref="IEuclideanRing{BigIntRing}"/>.
/// </summary>
public readonly record struct BigIntRing(BigInteger Value) : IEuclideanRing<BigIntRing>, IComparable<BigIntRing>
{
    public static BigIntRing Zero => new(BigInteger.Zero);
    public static BigIntRing One => new(BigInteger.One);
    public bool IsZero => Value.IsZero;
    public static BigIntRing FromInt(long value) => new(value);

    public BigIntRing LeadingUnit => Value.Sign < 0 ? new(-1) : One;
    public BigIntRing NormalizeUnit() => new(BigInteger.Abs(Value));

    public static (BigIntRing Quotient, BigIntRing Remainder) DivRem(BigIntRing left, BigIntRing right)
    {
        BigInteger q = BigInteger.DivRem(left.Value, right.Value, out BigInteger r);
        return (new(q), new(r));
    }

    public static BigIntRing operator +(BigIntRing left, BigIntRing right) => new(left.Value + right.Value);
    public static BigIntRing operator -(BigIntRing left, BigIntRing right) => new(left.Value - right.Value);
    public static BigIntRing operator -(BigIntRing value) => new(-value.Value);
    public static BigIntRing operator *(BigIntRing left, BigIntRing right) => new(left.Value * right.Value);
    public static BigIntRing operator /(BigIntRing left, BigIntRing right) => new(left.Value / right.Value);
    public static BigIntRing operator %(BigIntRing left, BigIntRing right) => new(left.Value % right.Value);

    public static implicit operator BigIntRing(long value) => new(value);
    public static implicit operator BigIntRing(BigInteger value) => new(value);

    public int CompareTo(BigIntRing other) => Value.CompareTo(other.Value);
    public override string ToString() => Value.ToString();
}

/// <summary>
/// Universal field of fractions Frac&lt;T&gt; = { Num / Den } over any Euclidean domain <typeparamref name="T"/>.
/// - Frac&lt;BigIntRing&gt; is the exact rational field ℚ.
/// - Frac&lt;Poly&lt;F&gt;&gt; is the exact rational function field F(x) = { P(x) / Q(x) } with automatic polynomial GCD reduction!
/// </summary>
public readonly struct Frac<T> : IField<Frac<T>>
    where T : IEuclideanRing<T>
{
    private readonly T _num;
    private readonly T _den;
    private readonly bool _initialized;

    public T Num => _initialized ? _num : T.Zero;
    public T Den => _initialized ? _den : T.One;

    public Frac(T num, T den, bool reduce = true)
    {
        if (den.IsZero)
            throw new DivideByZeroException("Denominator in Frac<T> cannot be zero.");

        if (num.IsZero)
        {
            _num = T.Zero;
            _den = T.One;
            _initialized = true;
            return;
        }

        if (reduce)
        {
            T gcd = EuclideanAlgorithms.Gcd(num, den);
            if (!gcd.IsZero && !gcd.Equals(T.One))
            {
                (num, _) = T.DivRem(num, gcd);
                (den, _) = T.DivRem(den, gcd);
            }
        }

        T unit = den.LeadingUnit;
        if (!unit.IsZero && !unit.Equals(T.One))
        {
            (num, _) = T.DivRem(num, unit);
            (den, _) = T.DivRem(den, unit);
        }

        _num = num;
        _den = den;
        _initialized = true;
    }

    public static Frac<T> Zero => new(T.Zero, T.One, reduce: false);
    public static Frac<T> One => new(T.One, T.One, reduce: false);
    public bool IsZero => Num.IsZero;
    public static Frac<T> FromInt(long value) => new(T.FromInt(value), T.One, reduce: false);

    public Frac<T> Reciprocal() => new(Den, Num, reduce: false);

    public static Frac<T> operator +(Frac<T> left, Frac<T> right)
        => new(left.Num * right.Den + right.Num * left.Den, left.Den * right.Den);

    public static Frac<T> operator -(Frac<T> left, Frac<T> right)
        => new(left.Num * right.Den - right.Num * left.Den, left.Den * right.Den);

    public static Frac<T> operator -(Frac<T> value)
        => new(-value.Num, value.Den, reduce: false);

    public static Frac<T> operator *(Frac<T> left, Frac<T> right)
        => new(left.Num * right.Num, left.Den * right.Den);

    public static Frac<T> operator /(Frac<T> left, Frac<T> right)
        => new(left.Num * right.Den, left.Den * right.Num);

    public static implicit operator Frac<T>(T value) => new(value, T.One, reduce: false);
    public static implicit operator Frac<T>(long value) => FromInt(value);

    public bool Equals(Frac<T> other) => (Num * other.Den).Equals(other.Num * Den);
    public override bool Equals(object? obj) => obj is Frac<T> other && Equals(other);
    public override int GetHashCode() => HashCode.Combine(Num, Den);
    public static bool operator ==(Frac<T> left, Frac<T> right) => left.Equals(right);
    public static bool operator !=(Frac<T> left, Frac<T> right) => !left.Equals(right);

    public override string ToString() => Den.Equals(T.One) ? $"{Num}" : $"({Num})/({Den})";
}
