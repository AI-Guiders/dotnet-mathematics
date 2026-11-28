using System.Numerics;

namespace Guiders.Mathematics;

/// <summary>
/// Universal Manifold Algebra contract (+, -, *, /, ^) where division is projective inversion without division
/// and exponentiation acts on the manifold carrier (Book V, Constructive/).
/// </summary>
public interface IManifoldAlgebra<TSelf> :
    IAdditionOperators<TSelf, TSelf, TSelf>,
    ISubtractionOperators<TSelf, TSelf, TSelf>,
    IUnaryNegationOperators<TSelf, TSelf>,
    IMultiplyOperators<TSelf, TSelf, TSelf>,
    IDivisionOperators<TSelf, TSelf, TSelf>,
    IEquatable<TSelf>
    where TSelf : IManifoldAlgebra<TSelf>
{
    static abstract TSelf Zero { get; }
    static abstract TSelf One { get; }
    bool IsProjectiveZero { get; }
    TSelf ProjectiveInverse();
    static abstract TSelf operator ^(TSelf value, int exponent);
}

/// <summary>
/// Differential and integral operator contract on the projective manifold:
/// D(n) computes the pole-free n-th difference derivative tower (N_n : G_n),
/// and Integrate(upper) computes the exact telescopic / cubature integral.
/// </summary>
public interface IManifoldDiff<TSelf>
    where TSelf : IManifoldDiff<TSelf>
{
    TSelf D(int n = 1);
}

/// <summary>
/// Mal'cev projection homomorphism π_{M → T} : TManifold → TTarget (Theorem 17 &amp; 41 in ModelTheoreticLimit.lean)
/// projecting manifold states into standard Q, R, or C.
/// </summary>
public interface IProjectable<TManifold, TTarget>
{
    static abstract TTarget ProjectTo(TManifold manifoldValue);
}

/// <summary>
/// Target rational number p / q ∈ ℚ produced by projecting a homogeneous pair (Num : Den) from the manifold.
/// </summary>
public readonly record struct QVal(BigInteger Num, BigInteger Den)
{
    public decimal ToDecimal() => (decimal)Num / (decimal)Den;
    public double ToDouble() => (double)Num / (double)Den;
    public bool IsEquivalentTo(QVal other) => Num * other.Den == other.Num * Den;
    public override string ToString() => Den == BigInteger.One ? $"{Num}" : $"{Num}/{Den}";
}

/// <summary>
/// Target real interval [pL / qL, pR / qR] ⊂ ℝ with integer Stern–Brocot / SL₂(ℤ) Wronskian Δ = pR * qL - pL * qR ≥ 0
/// (Theorem 41 in ModelTheoreticLimit.lean).
/// </summary>
public readonly record struct RBracket(BigInteger PL, BigInteger QL, BigInteger PR, BigInteger QR)
{
    /// <summary>
    /// Projective interval Wronskian Δ(pL, qL, pR, qR) = pR * qL - pL * qR.
    /// </summary>
    public BigInteger Wronskian => PR * QL - PL * QR;

    /// <summary>
    /// Stern–Brocot mediant (pL + pR, qL + qR), which preserves the interval Wronskian on both sub-brackets.
    /// </summary>
    public (BigInteger PM, BigInteger QM) Mediant => (PL + PR, QL + QR);

    public (RBracket Left, RBracket Right) SubdivideMediant()
    {
        var (pm, qm) = Mediant;
        return (new(PL, QL, pm, qm), new(pm, qm, PR, QR));
    }

    /// <summary>
    /// Action of a 2x2 integer matrix [[a, b], [c, d]] ∈ GL₂(ℤ) / SL₂(ℤ) on the bracket endpoints,
    /// scaling the interval Wronskian by det = a*d - b*c (Theorem 41(2)).
    /// </summary>
    public RBracket TransformSl2(BigInteger a, BigInteger b, BigInteger c, BigInteger d)
        => new(a * PL + b * QL, c * PL + d * QL, a * PR + b * QR, c * PR + d * QR);

    public QVal Lower => new(PL, QL);
    public QVal Upper => new(PR, QR);
}

/// <summary>
/// Target complex number (Re, Im) ∈ ℂ produced by projecting a Gaussian manifold triple (X : Y : R) or polar rotator state.
/// </summary>
public readonly record struct CVal(QVal Re, QVal Im)
{
    public (double Re, double Im) ToDoublePair() => (Re.ToDouble(), Im.ToDouble());
    public override string ToString() => $"{Re} + ({Im})i";
}

/// <summary>
/// Top-level mathematical operators D(n, f), Integrate(f, N), and Project&lt;TManifold, TTarget&gt;.
/// </summary>
public static class Operators
{
    public static T D<T>(T value) where T : IManifoldDiff<T> => value.D(1);
    public static T D<T>(int n, T value) where T : IManifoldDiff<T> => value.D(n);

    public static TTarget Project<TManifold, TTarget>(TManifold value)
        where TManifold : IProjectable<TManifold, TTarget>
        => TManifold.ProjectTo(value);
}
