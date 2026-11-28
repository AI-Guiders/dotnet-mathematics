namespace Guiders.Mathematics;

/// <summary>
/// Exact Polar-Cartesian Rotator Calculus on ℤ_{4Q}, Weierstrass S¹(ℚ) Lift,
/// and Root-Free / Log-Free Gudermann–Minkowski Hyperbolic Functions
/// (mirroring Constructive/RotatorQuadrature.lean &amp; Constructive/InverseTrigHyperbolic.lean).
/// </summary>
public static class PolarRotator
{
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
    /// Identically constant difference Wronskian W_Q(φ) = C_Q(φ) S_Q(φ+1) - S_Q(φ) C_Q(φ+1) ≡ Q.
    /// </summary>
    public static long WronskianQ(long q, long phi)
        => ProjCQ(q, phi) * ProjSQ(q, phi + 1) - ProjSQ(q, phi) * ProjCQ(q, phi + 1);

    /// <summary>
    /// Exact integer Polar-to-Cartesian map: (M, φ) ↦ (X, Y) = (M * C_Q(φ), M * S_Q(φ)).
    /// </summary>
    public static (long X, long Y) PolarToCartQ(long q, long mRad, long phi)
        => (mRad * ProjCQ(q, phi), mRad * ProjSQ(q, phi));

    /// <summary>
    /// Root-free Cartesian-to-Polar radius recovery: M = (|X| + |Y|) / Q.
    /// </summary>
    public static long CartToPolarRadiusQ(long q, long x, long y)
        => (Math.Abs(x) + Math.Abs(y)) / q;

    /// <summary>
    /// Series-free L¹ inverse tangent atan2_L1(Q, Y, X) ∈ [0, 4Q) and inverse cotangent acot2_L1(Q, X, Y) ∈ [0, 4Q).
    /// </summary>
    public static long Atan2L1RingQ(long q, long y, long x)
    {
        long l1 = Math.Abs(x) + Math.Abs(y);
        long yAbs = Math.Abs(y);
        if (y >= 0)
            return x >= 0 ? (q * yAbs) / l1 : 2 * q - (q * yAbs) / l1;
        return x < 0 ? 2 * q + (q * yAbs) / l1 : 4 * q - (q * yAbs) / l1;
    }

    public static long Acot2L1RingQ(long q, long x, long y)
        => Atan2L1RingQ(q, y, x);

    /// <summary>
    /// Exact root-free and series-free Cartesian-to-Polar bijection: (X, Y) ↦ (M, φ).
    /// </summary>
    public static (long RadiusM, long AnglePhi) CartToPolarQ(long q, long x, long y)
        => (CartToPolarRadiusQ(q, x, y), Atan2L1RingQ(q, y, x));

    /// <summary>
    /// Weierstrass stereographic lift (X_T, Y_T, R_T) = (C² - S², 2CS, C² + S²) on S¹(ℚ) (X_T² + Y_T² = R_T²).
    /// </summary>
    public static (T X, T Y, T R) WeierstrassLift<T>(T c, T s) where T : IRing<T>
        => (c * c - s * s, (c + c) * s, c * c + s * s);

    /// <summary>
    /// Gudermann–Minkowski hyperbolic triple (Ch_Q, Sh_Q, D_hyp) = (C² + S², 2CS, C² - S²)
    /// satisfying Ch_Q² - Sh_Q² ≡ D_hyp² for all Q, φ.
    /// </summary>
    public static (long Ch, long Sh, long DHyp) HyperbolicTripleQ(long q, long phi)
    {
        long c = ProjCQ(q, phi);
        long s = ProjSQ(q, phi);
        return (c * c + s * s, 2 * c * s, c * c - s * s);
    }

    /// <summary>
    /// Root-free and logarithm-free inverse hyperbolic operator invHyp_Q(Ch, Sh, D_hyp) = (Ch + Sh - D_hyp) / (2Q) ≡ φ.
    /// </summary>
    public static long InvHypQ(long q, long ch, long sh, long dHyp)
        => (ch + sh - dHyp) / (2 * q);
}
