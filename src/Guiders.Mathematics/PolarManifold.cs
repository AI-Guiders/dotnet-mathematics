using System.Numerics;

namespace Guiders.Mathematics;

/// <summary>
/// Natural Polar Manifold state (M, φ) ∈ ℕ⁺ × ℤ_{4Q} (Book V, Chapter 1; Constructive/InverseTrigHyperbolic.lean).
/// All operations (+, -, *, /, ^) act directly on the polar rotator without square roots, Taylor series, or floating-point division.
/// </summary>
public readonly record struct PolarPoint(long Q, long RadiusM, long AnglePhi) :
    IProjectable<PolarPoint, CVal>,
    IProjectable<PolarPoint, QVal>
{
    public long NormalizedAngle => ModPos(AnglePhi, 4 * Q);
    public long C => ProjCQ(Q, AnglePhi);
    public long S => ProjSQ(Q, AnglePhi);
    public long X => RadiusM * C;
    public long Y => RadiusM * S;

    /// <summary>
    /// Identically constant difference Wronskian W_Q(φ) = C_Q(φ) S_Q(φ+1) - S_Q(φ) C_Q(φ+1) ≡ Q (Theorem 1.1).
    /// </summary>
    public long Wronskian => ProjCQ(Q, AnglePhi) * ProjSQ(Q, AnglePhi + 1) - ProjSQ(Q, AnglePhi) * ProjCQ(Q, AnglePhi + 1);

    public static long ModPos(long x, long m)
    {
        long r = x % m;
        return r < 0 ? r + m : r;
    }

    public static long WrapRingQ(long q, long phi)
        => 2 * q - ModPos(2 * q - phi, 4 * q);

    public static long ProjCQ(long q, long phi)
        => q - Math.Abs(WrapRingQ(q, phi));

    public static long ProjSQ(long q, long phi)
        => ProjCQ(q, phi - q);

    /// <summary>
    /// Root-free and series-free L¹ inverse tangent atan2_L1(Q, Y, X) ∈ [0, 4Q) (Theorem 1.3).
    /// </summary>
    public static long Atan2L1RingQ(long q, long y, long x)
    {
        long l1 = Math.Abs(x) + Math.Abs(y);
        if (l1 == 0) return 0;
        long yAbs = Math.Abs(y);
        if (y >= 0)
            return x >= 0 ? (q * yAbs) / l1 : 2 * q - (q * yAbs) / l1;
        return x < 0 ? 2 * q + (q * yAbs) / l1 : 4 * q - (q * yAbs) / l1;
    }

    public static long Acot2L1RingQ(long q, long x, long y)
        => Atan2L1RingQ(q, y, x);

    /// <summary>
    /// Exact integer Cartesian-to-Polar bijection (X, Y) ↦ (M = (|X| + |Y|) / Q, φ = atan2_L1(Y, X)) without square roots (Theorem 1.3).
    /// </summary>
    public static PolarPoint FromCartesian(long q, long x, long y)
        => new(q, (Math.Abs(x) + Math.Abs(y)) / q, Atan2L1RingQ(q, y, x));

    /// <summary>
    /// Brahmagupta–Weierstrass lift to the homogeneous Gaussian manifold S¹(ℚ(i)):
    /// (X_T : Y_T : R_T) = (M(C² - S²) : 2MCS : C² + S²) with X_T² + Y_T² = M² R_T² and 2 R_T ≥ Q² ≥ 1 (Theorem 1.1).
    /// </summary>
    public GaussManifoldPoint ToWeierstrass()
    {
        long c = C, s = S;
        long r = c * c + s * s;
        return new(RadiusM * (c * c - s * s), RadiusM * (2 * c * s), r);
    }

    /// <summary>
    /// Root-free inverse stereographic descent from Weierstrass S¹ coordinate X = C² - S² back to (C, S)
    /// via 2*Q*C = Q² + X and 2*Q*S = Q² - X (Theorem 4.3 / Theorem 41).
    /// </summary>
    public static (long C, long S) FromWeierstrassFirstQuad(long q, long weierstrassX)
        => ((q * q + weierstrassX) / (2 * q), (q * q - weierstrassX) / (2 * q));

    /// <summary>
    /// Gudermann–Minkowski hyperbolic triple (Ch_Q, Sh_Q, D_hyp) = (C² + S², 2CS, C² - S²)
    /// satisfying Ch_Q² - Sh_Q² ≡ D_hyp² and Ch_Q + |Sh_Q| ≡ Q² (Theorem 1.3(2)).
    /// </summary>
    public (long Ch, long Sh, long DHyp) ToHyperbolic()
    {
        long c = C, s = S;
        return (c * c + s * s, 2 * c * s, c * c - s * s);
    }

    /// <summary>
    /// Root-free and logarithm-free inverse hyperbolic operator invHyp_Q(Ch, Sh, D_hyp) = (Ch + Sh - D_hyp) / (2Q) ≡ φ (Theorem 1.3(3)).
    /// </summary>
    public static long InvHypQ(long q, long ch, long sh, long dHyp)
        => (ch + sh - dHyp) / (2 * q);

    /// <summary>
    /// Polar multiplication: multiplies radial amplitudes and adds polar angles modulo 4Q in O(1).
    /// </summary>
    public static PolarPoint operator *(PolarPoint left, PolarPoint right)
        => new(left.Q, left.RadiusM * right.RadiusM, ModPos(left.AnglePhi + right.AnglePhi, 4 * left.Q));

    /// <summary>
    /// Polar division: divides radial amplitude and subtracts polar angles modulo 4Q in O(1).
    /// </summary>
    public static PolarPoint operator /(PolarPoint left, PolarPoint right)
        => new(left.Q, left.RadiusM / Math.Max(1L, right.RadiusM), ModPos(left.AnglePhi - right.AnglePhi, 4 * left.Q));

    /// <summary>
    /// O(1) de Moivre polar exponentiation: (M, φ) ^ n = (M^n, (n * φ) mod 4Q) — direct phase shift without loop on angle!
    /// </summary>
    public static PolarPoint operator ^(PolarPoint value, int exponent)
    {
        long mPow = exponent <= 0 ? 1L : (long)BigInteger.Pow(value.RadiusM, exponent);
        return new(value.Q, mPow, ModPos(exponent * value.AnglePhi, 4 * value.Q));
    }

    /// <summary>
    /// Polar vector addition via exact integer Cartesian projection and root-free FromCartesian recovery.
    /// </summary>
    public static PolarPoint operator +(PolarPoint left, PolarPoint right)
        => FromCartesian(left.Q, left.X + right.X, left.Y + right.Y);

    public static PolarPoint operator -(PolarPoint left, PolarPoint right)
        => FromCartesian(left.Q, left.X - right.X, left.Y - right.Y);

    public static PolarPoint operator -(PolarPoint value)
        => new(value.Q, value.RadiusM, ModPos(value.AnglePhi + 2 * value.Q, 4 * value.Q));

    /// <summary>
    /// Mal'cev projection Project&lt;PolarPoint, CVal&gt; onto ℂ via the Weierstrass lift (X/R + i Y/R).
    /// </summary>
    public static CVal ProjectTo(PolarPoint pt)
        => GaussManifoldPoint.ProjectTo(pt.ToWeierstrass());

    /// <summary>
    /// Mal'cev projection Project&lt;PolarPoint, QVal&gt; returning the projective tangent ratio S_Q(φ) / C_Q(φ).
    /// </summary>
    static QVal IProjectable<PolarPoint, QVal>.ProjectTo(PolarPoint pt)
        => new(pt.Y, pt.X);
}
