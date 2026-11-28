namespace Guiders.Mathematics.Symbolic

open System
open System.Numerics
open Guiders.Mathematics

/// Symbolic expression tree on the Polar-Projective Manifold M (Book V).
/// Every operation (+, -, *, /, ^, D<n>) evaluates on the manifold without division,
/// and projects to Q, R, or C only via Project<M, T>.
type ManifoldExpr =
    | Polar of PolarPoint
    | Gauss of GaussManifoldPoint
    | Var of string
    | Add of ManifoldExpr * ManifoldExpr
    | Sub of ManifoldExpr * ManifoldExpr
    | Neg of ManifoldExpr
    | Mul of ManifoldExpr * ManifoldExpr
    | Div of ManifoldExpr * ManifoldExpr
    | Power of ManifoldExpr * int
    | Deriv of int * ManifoldExpr

    static member (+) (a: ManifoldExpr, b: ManifoldExpr) = Add(a, b)
    static member (-) (a: ManifoldExpr, b: ManifoldExpr) = Sub(a, b)
    static member (~-) (a: ManifoldExpr) = Neg(a)
    static member (*) (a: ManifoldExpr, b: ManifoldExpr) = Mul(a, b)
    static member (/) (a: ManifoldExpr, b: ManifoldExpr) = Div(a, b)
    static member Pow (a: ManifoldExpr, n: int) = Power(a, n)

module ManifoldDsl =

    /// Prefix n-th order derivative operator D<n> on any IManifoldDiff<'T> (ManifoldFunc, PochhammerPoly).
    let inline D (n: int) (f: 'T when 'T :> IManifoldDiff<'T>) : 'T =
        f.D(n)

    /// Prefix 1st order derivative operator D<1> on any IManifoldDiff<'T>.
    let inline D1 (f: 'T when 'T :> IManifoldDiff<'T>) : 'T =
        f.D(1)

    /// Universal Mal'cev projection Project<TManifold, TTarget> from manifold M into QVal, RBracket, or CVal.
    let inline Project<'TManifold, 'TTarget when 'TManifold :> IProjectable<'TManifold, 'TTarget>> (m: 'TManifold) : 'TTarget =
        Operators.Project<'TManifold, 'TTarget>(m)

    /// Evaluates a symbolic ManifoldExpr on the division-free Gaussian manifold GaussManifoldPoint (X : Y : R),
    /// where Polar points lift via Brahmagupta–Weierstrass and division uses gaussFieldInv(X, Y, R) = (R*X, -R*Y, X² + Y²).
    let rec evalOnGaussManifold (varVal: GaussManifoldPoint) (expr: ManifoldExpr) : GaussManifoldPoint =
        match expr with
        | Polar p -> p.ToWeierstrass()
        | Gauss g -> g
        | Var _ -> varVal
        | Neg e -> -(evalOnGaussManifold varVal e)
        | Add(a, b) -> (evalOnGaussManifold varVal a) + (evalOnGaussManifold varVal b)
        | Sub(a, b) -> (evalOnGaussManifold varVal a) - (evalOnGaussManifold varVal b)
        | Mul(a, b) -> (evalOnGaussManifold varVal a) * (evalOnGaussManifold varVal b)
        | Div(a, b) -> (evalOnGaussManifold varVal a) / (evalOnGaussManifold varVal b)
        | Power(Polar p, n) -> (PolarPoint.op_ExclusiveOr(p, n)).ToWeierstrass()
        | Power(a, n) -> GaussManifoldPoint.op_ExclusiveOr(evalOnGaussManifold varVal a, n)
        | Deriv _ -> varVal

    /// Converts a symbolic ManifoldExpr in variable x directly into a pole-free ManifoldFunc (Numer : Denom),
    /// where D(n) executes the quotient derivative tower N_{k+1}(x) = N_k(x+1)*g(x) - N_k(x)*g(x+k+1), G_n(x) = ∏ g(x+j).
    let rec toManifoldFunc (expr: ManifoldExpr) : ManifoldFunc =
        match expr with
        | Polar p -> ManifoldFunc.Constant(p.X)
        | Gauss g -> ManifoldFunc(Func<int64, BigInteger>(fun _ -> g.X), Func<int64, BigInteger>(fun _ -> g.R))
        | Var _ -> ManifoldFunc.X
        | Neg e -> -(toManifoldFunc e)
        | Add(a, b) -> (toManifoldFunc a) + (toManifoldFunc b)
        | Sub(a, b) -> (toManifoldFunc a) - (toManifoldFunc b)
        | Mul(a, b) -> (toManifoldFunc a) * (toManifoldFunc b)
        | Div(a, b) -> (toManifoldFunc a) / (toManifoldFunc b)
        | Power(a, n) ->
            let fa = toManifoldFunc a
            let mutable acc = ManifoldFunc.Constant(1L)
            for _ in 1 .. n do
                acc <- acc * fa
            acc
        | Deriv(n, inner) -> (toManifoldFunc inner).D(n)
