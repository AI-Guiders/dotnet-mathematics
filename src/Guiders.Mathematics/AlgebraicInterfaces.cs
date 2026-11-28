using System.Numerics;

namespace Guiders.Mathematics;

/// <summary>
/// Commutative ring with identity (0, 1, +, -, *) in the sense of A. I. Mal'cev's Universal Algebra,
/// built on .NET 11 static abstract operator interfaces.
/// </summary>
public interface IRing<TSelf> :
    IAdditionOperators<TSelf, TSelf, TSelf>,
    ISubtractionOperators<TSelf, TSelf, TSelf>,
    IUnaryNegationOperators<TSelf, TSelf>,
    IMultiplyOperators<TSelf, TSelf, TSelf>,
    IEquatable<TSelf>
    where TSelf : IRing<TSelf>
{
    static abstract TSelf Zero { get; }
    static abstract TSelf One { get; }
    bool IsZero { get; }
    static abstract TSelf FromInt(long value);
}

/// <summary>
/// Differential ring equipped with an n-th order derivation operator D(n) satisfying D(0, f) = f and the Leibniz rule.
/// </summary>
public interface IDiffRing<TSelf> : IRing<TSelf>
    where TSelf : IDiffRing<TSelf>
{
    TSelf D(int n = 1);
}

/// <summary>
/// Prefix mathematical operators D(f) and D(n, f) for any differential ring or rational function field.
/// </summary>
public static class Operators
{
    public static T D<T>(T value) where T : IDiffRing<T> => value.D(1);
    public static T D<T>(int n, T value) where T : IDiffRing<T> => value.D(n);

    public static Frac<Poly<F>> D<F>(Frac<Poly<F>> rat) where F : IField<F> => rat.D(1);
    public static Frac<Poly<F>> D<F>(int n, Frac<Poly<F>> rat) where F : IField<F> => rat.D(n);
}

/// <summary>
/// Euclidean domain supporting quotient-remainder division (/, %) and canonical unit normalization.
/// Enables a single generic Euclidean GCD &amp; Bézout ExtGcd algorithm across integers and polynomials F[x].
/// </summary>
public interface IEuclideanRing<TSelf> : IRing<TSelf>,
    IDivisionOperators<TSelf, TSelf, TSelf>,
    IModulusOperators<TSelf, TSelf, TSelf>
    where TSelf : IEuclideanRing<TSelf>
{
    static abstract (TSelf Quotient, TSelf Remainder) DivRem(TSelf left, TSelf right);
    TSelf LeadingUnit { get; }
    TSelf NormalizeUnit();
}

/// <summary>
/// Commutative field supporting exact division (/) and multiplicative inversion.
/// </summary>
public interface IField<TSelf> : IRing<TSelf>,
    IDivisionOperators<TSelf, TSelf, TSelf>
    where TSelf : IField<TSelf>
{
    TSelf Reciprocal();
}

/// <summary>
/// Universal Euclidean GCD and Extended Bézout GCD operating identically on any <see cref="IEuclideanRing{T}"/>
/// (both integer rings ℤ and polynomial rings F[x] over any field F).
/// </summary>
public static class EuclideanAlgorithms
{
    public static T Gcd<T>(T a, T b) where T : IEuclideanRing<T>
    {
        while (!b.IsZero)
        {
            (_, T rem) = T.DivRem(a, b);
            a = b;
            b = rem;
        }
        return a.NormalizeUnit();
    }

    /// <summary>
    /// Computes (Gcd, U, V) such that U * a + V * b = Gcd in any Euclidean ring T.
    /// </summary>
    public static (T Gcd, T U, T V) ExtGcd<T>(T a, T b) where T : IEuclideanRing<T>
    {
        T oldR = a, r = b;
        T oldS = T.One, s = T.Zero;
        T oldT = T.Zero, t = T.One;

        while (!r.IsZero)
        {
            (T q, T rem) = T.DivRem(oldR, r);
            oldR = r;
            r = rem;

            T nextS = oldS - q * s;
            oldS = s;
            s = nextS;

            T nextT = oldT - q * t;
            oldT = t;
            t = nextT;
        }

        if (oldR.IsZero)
            return (T.Zero, T.Zero, T.Zero);

        T unit = oldR.LeadingUnit;
        (T normGcd, _) = T.DivRem(oldR, unit);
        (T normS, _) = T.DivRem(oldS, unit);
        (T normT, _) = T.DivRem(oldT, unit);
        return (normGcd, normS, normT);
    }
}
