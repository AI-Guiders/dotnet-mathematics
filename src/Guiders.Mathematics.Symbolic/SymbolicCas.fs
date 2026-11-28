namespace Guiders.Mathematics.Symbolic

open System
open Guiders.Mathematics

/// Symbolic expression tree over any Generic Math field 'F :> IField<'F>.
type Expr<'F when 'F :> IField<'F> and 'F : equality> =
    | Const of 'F
    | Var of string
    | Add of Expr<'F> * Expr<'F>
    | Sub of Expr<'F> * Expr<'F>
    | Neg of Expr<'F>
    | Mul of Expr<'F> * Expr<'F>
    | Div of Expr<'F> * Expr<'F>

    static member (+) (a: Expr<'F>, b: Expr<'F>) = Add(a, b)
    static member (-) (a: Expr<'F>, b: Expr<'F>) = Sub(a, b)
    static member (~-) (a: Expr<'F>) = Neg(a)
    static member (*) (a: Expr<'F>, b: Expr<'F>) = Mul(a, b)
    static member (/) (a: Expr<'F>, b: Expr<'F>) = Div(a, b)

module SymbolicCas =

    /// Bottom-up algebraic simplification via F# pattern matching over any field 'F.
    let rec simplify<'F when 'F :> IField<'F> and 'F : equality> (expr: Expr<'F>) : Expr<'F> =
        match expr with
        | Const _ | Var _ -> expr
        | Neg e ->
            match simplify e with
            | Const c -> Const(-c)
            | Neg inner -> inner
            | s -> Neg s
        | Add(a, b) ->
            match simplify a, simplify b with
            | Const ca, Const cb -> Const(ca + cb)
            | Const c, r when c.IsZero -> r
            | l, Const c when c.IsZero -> l
            | l, r -> Add(l, r)
        | Sub(a, b) ->
            match simplify a, simplify b with
            | Const ca, Const cb -> Const(ca - cb)
            | Const c, r when c.IsZero -> simplify (Neg r)
            | l, Const c when c.IsZero -> l
            | l, r when l = r -> Const('F.Zero)
            | l, r -> Sub(l, r)
        | Mul(a, b) ->
            match simplify a, simplify b with
            | Const ca, _ when ca.IsZero -> Const('F.Zero)
            | _, Const cb when cb.IsZero -> Const('F.Zero)
            | Const ca, Const cb -> Const(ca * cb)
            | Const ca, r when ca.Equals('F.One) -> r
            | l, Const cb when cb.Equals('F.One) -> l
            | l, r -> Mul(l, r)
        | Div(a, b) ->
            match simplify a, simplify b with
            | Const ca, _ when ca.IsZero -> Const('F.Zero)
            | Const ca, Const cb -> Const(ca / cb)
            | l, Const cb when cb.Equals('F.One) -> l
            | l, r when l = r -> Const('F.One)
            | l, r -> Div(l, r)

    /// First symbolic derivative D^1 with respect to variable varName.
    let rec diff1<'F when 'F :> IField<'F> and 'F : equality> (varName: string) (expr: Expr<'F>) : Expr<'F> =
        match expr with
        | Const _ -> Const('F.Zero)
        | Var v -> if v = varName then Const('F.One) else Const('F.Zero)
        | Neg e -> simplify (Neg(diff1 varName e))
        | Add(a, b) -> simplify (Add(diff1 varName a, diff1 varName b))
        | Sub(a, b) -> simplify (Sub(diff1 varName a, diff1 varName b))
        | Mul(a, b) ->
            simplify (Add(Mul(diff1 varName a, b), Mul(a, diff1 varName b)))
        | Div(a, b) ->
            let da = diff1 varName a
            let db = diff1 varName b
            simplify (Div(Sub(Mul(da, b), Mul(a, db)), Mul(b, b)))

    /// n-th order symbolic derivative D^n with respect to variable varName.
    let rec D<'F when 'F :> IField<'F> and 'F : equality> (n: int) (varName: string) (expr: Expr<'F>) : Expr<'F> =
        if n < 0 then raise (ArgumentOutOfRangeException(nameof n))
        elif n = 0 then simplify expr
        else D (n - 1) varName (diff1 varName expr)

    /// Evaluates a symbolic expression at a single variable value x = value in 'F.
    let rec evalAt<'F when 'F :> IField<'F> and 'F : equality> (varName: string) (value: 'F) (expr: Expr<'F>) : 'F =
        match expr with
        | Const c -> c
        | Var v -> if v = varName then value else 'F.Zero
        | Neg e -> -(evalAt varName value e)
        | Add(a, b) -> (evalAt varName value a) + (evalAt varName value b)
        | Sub(a, b) -> (evalAt varName value a) - (evalAt varName value b)
        | Mul(a, b) -> (evalAt varName value a) * (evalAt varName value b)
        | Div(a, b) -> (evalAt varName value a) / (evalAt varName value b)

    /// Projects a univariate symbolic expression in varName directly into the canonical Generic Math
    /// rational function field Frac<Poly<'F>> (with automatic Euclidean polynomial GCD reduction!).
    let rec toRatFunc<'F when 'F :> IField<'F> and 'F : equality> (varName: string) (expr: Expr<'F>) : Frac<Poly<'F>> =
        match expr with
        | Const c -> Frac<Poly<'F>>(Poly<'F>.Constant(c), Poly<'F>.One)
        | Var v ->
            if v = varName then Frac<Poly<'F>>(Poly<'F>.X, Poly<'F>.One)
            else raise (ArgumentException($"Unexpected variable '{v}' when projecting to univariate {varName}."))
        | Neg e -> -(toRatFunc varName e)
        | Add(a, b) -> (toRatFunc varName a) + (toRatFunc varName b)
        | Sub(a, b) -> (toRatFunc varName a) - (toRatFunc varName b)
        | Mul(a, b) -> (toRatFunc varName a) * (toRatFunc varName b)
        | Div(a, b) -> (toRatFunc varName a) / (toRatFunc varName b)

    /// SRTP inline Weierstrass circle lift working identically on numbers, Poly<'F>, Frac<Poly<'F>>, DiffFunc<'F>, and Expr<'F>.
    let inline weierstrass (c: ^T) (s: ^T) : ^T * ^T * ^T =
        (c * c - s * s, (c + c) * s, c * c + s * s)

    /// SRTP inline Padé-SL2(Z) tower floor step (P, Q) -> (P + (r - 1)*Q, (r - 1)*P + Q).
    let inline padeFloorStep (rMinus1: ^T) (p: ^T, q: ^T) : ^T * ^T =
        (p + rMinus1 * q, rMinus1 * p + q)
