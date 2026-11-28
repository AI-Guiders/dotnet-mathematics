namespace Guiders.Mathematics;

/// <summary>
/// Gaussian / Complex field extension F(i) = { Re + i * Im } over any base field <typeparamref name="F"/>.
/// - Complex&lt;Frac&lt;BigIntRing&gt;&gt; is the exact Gaussian rational field ℚ(i).
/// - Complex&lt;Frac&lt;Poly&lt;Q&gt;&gt;&gt; is the complex rational function field ℚ(i)(x).
/// </summary>
public readonly record struct Complex<F>(F Re, F Im) : IField<Complex<F>>
    where F : IField<F>
{
    public static Complex<F> Zero => new(F.Zero, F.Zero);
    public static Complex<F> One => new(F.One, F.Zero);
    public static Complex<F> I => new(F.Zero, F.One);
    public bool IsZero => Re.IsZero && Im.IsZero;
    public static Complex<F> FromInt(long value) => new(F.FromInt(value), F.Zero);

    public Complex<F> Conjugate() => new(Re, -Im);
    public F NormSquared() => Re * Re + Im * Im;

    public Complex<F> Reciprocal()
    {
        F normSq = NormSquared();
        if (normSq.IsZero)
            throw new DivideByZeroException("Cannot invert 0 in Complex<F>.");
        return new(Re / normSq, (-Im) / normSq);
    }

    public static Complex<F> operator +(Complex<F> left, Complex<F> right)
        => new(left.Re + right.Re, left.Im + right.Im);

    public static Complex<F> operator -(Complex<F> left, Complex<F> right)
        => new(left.Re - right.Re, left.Im - right.Im);

    public static Complex<F> operator -(Complex<F> value)
        => new(-value.Re, -value.Im);

    public static Complex<F> operator *(Complex<F> left, Complex<F> right)
        => new(left.Re * right.Re - left.Im * right.Im, left.Re * right.Im + left.Im * right.Re);

    public static Complex<F> operator /(Complex<F> left, Complex<F> right)
        => left * right.Reciprocal();

    public static implicit operator Complex<F>(F real) => new(real, F.Zero);
    public static implicit operator Complex<F>(long real) => FromInt(real);

    public override string ToString() => Im.IsZero ? $"{Re}" : $"({Re} + {Im}*i)";
}

/// <summary>
/// Projective carrier Project&lt;TSource, TTarget&gt; representing a homogeneous pair [U : V] on ℙ¹(TSource)
/// (including the point at infinity [1 : 0] where V = 0) together with functorial projection into <typeparamref name="TTarget"/>.
/// </summary>
public readonly record struct Project<TSource, TTarget>(TSource U, TSource V)
    where TSource : IRing<TSource>
    where TTarget : IField<TTarget>
{
    public bool IsInfinity => V.IsZero && !U.IsZero;
    public bool IsZero => U.IsZero && !V.IsZero;

    public static Project<TSource, TTarget> Zero => new(TSource.Zero, TSource.One);
    public static Project<TSource, TTarget> One => new(TSource.One, TSource.One);
    public static Project<TSource, TTarget> Infinity => new(TSource.One, TSource.Zero);

    /// <summary>
    /// Projective inversion [U : V] ↦ [V : U] exchanging 0 = [0 : 1] and ∞ = [1 : 0] without division by zero.
    /// </summary>
    public Project<TSource, TTarget> Invert() => new(V, U);

    /// <summary>
    /// Linear fractional (Möbius / SL₂) transformation [a*U + b*V : c*U + d*V].
    /// </summary>
    public Project<TSource, TTarget> Mobius(TSource a, TSource b, TSource c, TSource d)
        => new(a * U + b * V, c * U + d * V);

    /// <summary>
    /// Stereographic Weierstrass circle point ((V² - U²) / (V² + U²), 2UV / (V² + U²)) on S¹
    /// (maps Infinity [1 : 0] smoothly to (-1, 0) without NaN or division by zero!).
    /// </summary>
    public (Project<TSource, TTarget> Cos, Project<TSource, TTarget> Sin) StereographicCircle()
    {
        TSource u2 = U * U;
        TSource v2 = V * V;
        TSource r = v2 + u2;
        return (new(v2 - u2, r), new((U + U) * V, r));
    }

    /// <summary>
    /// Projects homogeneous coordinates [U : V] into the affine chart of <typeparamref name="TTarget"/> via a ring homomorphism π : TSource → TTarget.
    /// </summary>
    public TTarget Eval(Func<TSource, TTarget> hom)
        => hom(U) / hom(V);

    public static Project<TSource, TTarget> operator +(Project<TSource, TTarget> left, Project<TSource, TTarget> right)
        => new(left.U * right.V + right.U * left.V, left.V * right.V);

    public static Project<TSource, TTarget> operator -(Project<TSource, TTarget> left, Project<TSource, TTarget> right)
        => new(left.U * right.V - right.U * left.V, left.V * right.V);

    public static Project<TSource, TTarget> operator -(Project<TSource, TTarget> value)
        => new(-value.U, value.V);

    public static Project<TSource, TTarget> operator *(Project<TSource, TTarget> left, Project<TSource, TTarget> right)
        => new(left.U * right.U, left.V * right.V);

    public static Project<TSource, TTarget> operator /(Project<TSource, TTarget> left, Project<TSource, TTarget> right)
        => new(left.U * right.V, left.V * right.U);
}

/// <summary>
/// Functorial Mal'cev homomorphisms lifting base projections π : S → T across Polynomials, Fractions, and Differential Functions.
/// </summary>
public static class MalcevProjector
{
    public static Poly<TTarget> ProjectPoly<TSource, TTarget>(Poly<TSource> poly, Func<TSource, TTarget> hom)
        where TSource : IField<TSource>
        where TTarget : IField<TTarget>
    {
        if (poly.IsZero) return Poly<TTarget>.Zero;
        ReadOnlySpan<TSource> src = poly.Coeffs;
        TTarget[] dst = new TTarget[src.Length];
        for (int i = 0; i < src.Length; i++)
            dst[i] = hom(src[i]);
        return new Poly<TTarget>(dst);
    }

    public static Frac<Poly<TTarget>> ProjectRatFunc<TSource, TTarget>(Frac<Poly<TSource>> rat, Func<TSource, TTarget> hom)
        where TSource : IField<TSource>
        where TTarget : IField<TTarget>
        => new(ProjectPoly(rat.Num, hom), ProjectPoly(rat.Den, hom));

    public static DiffFunc<TTarget> ProjectFunc<TSource, TTarget>(DiffFunc<TSource> fn, Func<TSource, TTarget> hom)
        where TSource : IRing<TSource>
        where TTarget : IRing<TTarget>
        => new(x => hom(fn[x]));
}
