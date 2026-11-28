using System.Numerics;

namespace Guiders.Mathematics;

/// <summary>
/// Monoid of Padé–SL₂(ℤ) Approximant Towers (P_R(U, V) : Q_R(U, V)) on the Isotropic Cone
/// (Book V, Chapter 2 / Theorems 6, 7, 10, 11 in Constructive/PillaiDiophantine.lean).
/// </summary>
public readonly record struct PadeTowerPoint(BigInteger P, BigInteger Q) :
    IProjectable<PadeTowerPoint, QVal>
{
    /// <summary>
    /// Inductive floor step (P, Q) ↦ (P + (r - 1)*Q, (r - 1)*P + Q) along floor parameter r ∈ ℤ.
    /// </summary>
    public PadeTowerPoint StepFloor(long r)
    {
        BigInteger rm1 = r - 1;
        return new(P + rm1 * Q, rm1 * P + Q);
    }

    /// <summary>
    /// Folds the Padé–SL₂(ℤ) tower across an arbitrary list of floors R = [r_1, ..., r_M] starting from (U, V).
    /// Satisfies:
    /// - P_R + Q_R = (∏_{r ∈ R} r) * (U + V)
    /// - P_R - Q_R = (∏_{r ∈ R} (2 - r)) * (U - V)
    /// (Theorem 2.1(2) in Book V).
    /// </summary>
    public static PadeTowerPoint FoldTower(BigInteger u, BigInteger v, params ReadOnlySpan<long> floors)
    {
        var cur = new PadeTowerPoint(u, v);
        foreach (long r in floors)
            cur = cur.StepFloor(r);
        return cur;
    }

    /// <summary>
    /// Base floor [3] root-free cubic Padé compression for (U / V)^{1/3}:
    /// P_[3] = U + 2V, Q_[3] = 2U + V, satisfying U * P_[3]³ - V * Q_[3]³ ≡ (U - V)³ * (U + V) (Theorem 10).
    /// </summary>
    public static PadeTowerPoint CubicRootFloor3(BigInteger u, BigInteger v)
        => new(u + 2 * v, 2 * u + v);

    public static QVal ProjectTo(PadeTowerPoint pt) => new(pt.P, pt.Q);
}
