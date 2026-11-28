namespace Guiders.Mathematics

open System
open Guiders.Mathematics.ManifoldCalculus
open Guiders.Mathematics.Operators

/// Symbolic vector over Expr on the manifold M_inf (ADR-0002 §3).
type ManifoldVector(components: Expr array) =
    member _.Components = components
    member _.Dimension = components.Length
    member _.Item with get(i: int) = components.[i]

    static member (+) (u: ManifoldVector, v: ManifoldVector) =
        if u.Dimension <> v.Dimension then invalidArg (nameof v) "Vector dimensions must match."
        ManifoldVector(Array.init u.Dimension (fun i -> canonicalMultiExpr (u.[i] + v.[i])))

    static member (-) (u: ManifoldVector, v: ManifoldVector) =
        if u.Dimension <> v.Dimension then invalidArg (nameof v) "Vector dimensions must match."
        ManifoldVector(Array.init u.Dimension (fun i -> canonicalMultiExpr (u.[i] - v.[i])))

    static member (*) (c: Expr, u: ManifoldVector) =
        ManifoldVector(u.Components |> Array.map (fun x -> canonicalMultiExpr (c * x)))

    static member Dot (u: ManifoldVector, v: ManifoldVector) : Expr =
        if u.Dimension <> v.Dimension then invalidArg (nameof v) "Vector dimensions must match."
        let mutable acc = Rat qZero
        for i in 0 .. u.Dimension - 1 do
            acc <- acc + (u.[i] * v.[i])
        canonicalMultiExpr acc

/// Symbolic matrix over Expr on the manifold M_inf with division-free Faddeev-LeVerrier inversion,
/// adjugate, characteristic polynomial, and resolvent (ADR-0002 §3).
type ManifoldMatrix(entries: Expr[,]) =
    let rows = Array2D.length1 entries
    let cols = Array2D.length2 entries

    member _.Entries = entries
    member _.Rows = rows
    member _.Cols = cols
    member _.Item with get(r: int, c: int) = entries.[r, c]

    static member Identity(n: int) =
        ManifoldMatrix(Array2D.init n n (fun r c -> if r = c then Rat qOne else Rat qZero))

    static member Zero(r: int, c: int) =
        ManifoldMatrix(Array2D.create r c (Rat qZero))

    member _.Trace() : Expr =
        if rows <> cols then invalidOp "Trace requires a square matrix."
        let mutable acc = Rat qZero
        for i in 0 .. rows - 1 do
            acc <- acc + entries.[i, i]
        canonicalMultiExpr acc

    static member (+) (a: ManifoldMatrix, b: ManifoldMatrix) =
        if a.Rows <> b.Rows || a.Cols <> b.Cols then invalidArg (nameof b) "Matrix dimensions must match."
        ManifoldMatrix(Array2D.init a.Rows a.Cols (fun r c -> canonicalMultiExpr (a.[r, c] + b.[r, c])))

    static member (-) (a: ManifoldMatrix, b: ManifoldMatrix) =
        if a.Rows <> b.Rows || a.Cols <> b.Cols then invalidArg (nameof b) "Matrix dimensions must match."
        ManifoldMatrix(Array2D.init a.Rows a.Cols (fun r c -> canonicalMultiExpr (a.[r, c] - b.[r, c])))

    static member (*) (scalar: Expr, a: ManifoldMatrix) =
        ManifoldMatrix(Array2D.init a.Rows a.Cols (fun r c -> canonicalMultiExpr (scalar * a.[r, c])))

    static member (*) (a: ManifoldMatrix, b: ManifoldMatrix) =
        if a.Cols <> b.Rows then invalidArg (nameof b) "Inner matrix dimensions must match for multiplication."
        ManifoldMatrix(Array2D.init a.Rows b.Cols (fun r c ->
            let mutable s = Rat qZero
            for k in 0 .. a.Cols - 1 do
                s <- s + (a.[r, k] * b.[k, c])
            canonicalMultiExpr s))

    static member (*) (a: ManifoldMatrix, v: ManifoldVector) =
        if a.Cols <> v.Dimension then invalidArg (nameof v) "Matrix columns must match vector dimension."
        ManifoldVector(Array.init a.Rows (fun r ->
            let mutable s = Rat qZero
            for k in 0 .. a.Cols - 1 do
                s <- s + (a.[r, k] * v.[k])
            canonicalMultiExpr s))

    /// Division-free Faddeev-LeVerrier recursion:
    /// B_1 = I, c_{n-1} = -Tr(A B_1), ..., B_k = A B_{k-1} + c_{n-k+1} I, c_{n-k} = -(1/k) Tr(A B_k).
    /// Returns (AdjugateMatrix Adj(A), Determinant det(A), CharacteristicPolynomialCoeffs [c_0 .. c_n], B_matrices [B_1 .. B_n])
    /// such that A * Adj(A) === det(A) * I_n without pivot branches!
    member this.FaddeevLeVerrier() : ManifoldMatrix * Expr * Expr array * ManifoldMatrix array =
        if rows <> cols then invalidOp "Faddeev-LeVerrier requires a square matrix."
        let n = rows
        let idMat = ManifoldMatrix.Identity n
        let bMats = Array.zeroCreate<ManifoldMatrix> n
        let charCoeffs = Array.create (n + 1) (Rat qZero)
        charCoeffs.[n] <- Rat qOne

        let mutable bCur = idMat
        for k in 1 .. n do
            bMats.[k - 1] <- bCur
            let ab = this * bCur
            let cNext = canonicalMultiExpr (-(ab.Trace()) / k)
            charCoeffs.[n - k] <- cNext
            if k < n then
                bCur <- ab + (cNext * idMat)

        let signDet = if n % 2 = 0 then Rat qOne else Rat(qNeg qOne)
        let signAdj = if (n - 1) % 2 = 0 then Rat qOne else Rat(qNeg qOne)
        let detA = canonicalMultiExpr (signDet * charCoeffs.[0])
        let adjA = signAdj * bMats.[n - 1]
        (adjA, detA, charCoeffs, bMats)

    member this.Det() : Expr =
        let (_, detA, _, _) = this.FaddeevLeVerrier()
        detA

    member this.Adjugate() : ManifoldMatrix =
        let (adjA, _, _, _) = this.FaddeevLeVerrier()
        adjA

    /// Homogeneous projective inverse pair (Adj(A) : Det(A)) valid even when Det(A) = 0.
    member this.ProjectiveInverse() : ManifoldMatrix * Expr =
        let (adjA, detA, _, _) = this.FaddeevLeVerrier()
        (adjA, detA)

    /// Exact symbolic inverse matrix A^(-1) = (1 / Det(A)) * Adj(A).
    member this.Inverse() : ManifoldMatrix =
        let (adjA, detA, _, _) = this.FaddeevLeVerrier()
        ManifoldMatrix(Array2D.init rows cols (fun r c -> canonicalMultiExpr (adjA.[r, c] / detA)))

    /// Solves the linear system A * x = b as x = (Adj(A) * b) / Det(A) without Gaussian pivoting.
    member this.Solve(b: ManifoldVector) : ManifoldVector =
        let (adjA, detA, _, _) = this.FaddeevLeVerrier()
        let numVec = adjA * b
        ManifoldVector(numVec.Components |> Array.map (fun comp -> canonicalMultiExpr (comp / detA)))

    /// Matrix resolvent (zVar * I - A)^(-1) = (sum_{k=1}^n zVar^{n-k} B_k) / chi_A(zVar) via Faddeev-LeVerrier.
    member this.Resolvent(zVar: Expr) : ManifoldMatrix * Expr =
        let n = rows
        let (_, _, charCoeffs, bMats) = this.FaddeevLeVerrier()
        let mutable chiZ = Rat qZero
        for i in 0 .. n do
            let zPow = if i = 0 then Rat qOne elif i = 1 then zVar else (zVar ^ i)
            chiZ <- chiZ + (charCoeffs.[i] * zPow)
        let mutable numMat = ManifoldMatrix.Zero(n, n)
        for k in 1 .. n do
            let p = n - k
            let zPow = if p = 0 then Rat qOne elif p = 1 then zVar else (zVar ^ p)
            numMat <- numMat + (zPow * bMats.[k - 1])
        (numMat, canonicalMultiExpr chiZ)

    static member (/) (a: ManifoldMatrix, b: ManifoldMatrix) =
        a * b.Inverse()

/// Exterior Differential k-Form omega = sum_{i_1 < ... < i_k} f_I(x_1, ..., x_d) dx_{i_1} ^ ... ^ dx_{i_k} (ADR-0002 §4.2).
type DiffForm(terms: Map<int list, Expr>) =
    let cleanTerms =
        terms
        |> Map.map (fun _ c -> canonicalMultiExpr c)
        |> Map.filter (fun _ c ->
            match c with
            | Rat q when qIsZero q -> false
            | _ -> true)

    member _.Terms = cleanTerms
    member _.IsZero = Map.isEmpty cleanTerms

    static member Zero = DiffForm(Map.empty)
    static member Scalar(f: Expr) = DiffForm(Map.ofList [ ([], canonicalMultiExpr f) ])
    static member Dx(i: int, ?coeff: Expr) =
        let c = defaultArg coeff (Rat qOne)
        DiffForm(Map.ofList [ ([ i ], canonicalMultiExpr c) ])

    /// Canonicalizes an index tuple [i_1; ...; i_k] by sorting and tracking permutation parity (-1)^inv;
    /// returns None if any two indices are equal (since dx_i ^ dx_i === 0).
    static member CanonicalizeBasis(indices: int list) : (int * int list) option =
        let arr = List.toArray indices
        let mutable sign = 1
        let mutable duplicate = false
        for i in 0 .. arr.Length - 1 do
            for j in 0 .. arr.Length - 2 - i do
                if arr.[j] = arr.[j + 1] then
                    duplicate <- true
                elif arr.[j] > arr.[j + 1] then
                    let tmp = arr.[j]
                    arr.[j] <- arr.[j + 1]
                    arr.[j + 1] <- tmp
                    sign <- -sign
        if duplicate then None else Some(sign, Array.toList arr)

    static member (+) (w1: DiffForm, w2: DiffForm) =
        let merged =
            (w1.Terms, w2.Terms)
            ||> Map.fold (fun acc idx c ->
                let cur = Map.tryFind idx acc |> Option.defaultValue (Rat qZero)
                Map.add idx (canonicalMultiExpr (cur + c)) acc)
        DiffForm(merged)

    static member (-) (w1: DiffForm, w2: DiffForm) =
        let merged =
            (w1.Terms, w2.Terms)
            ||> Map.fold (fun acc idx c ->
                let cur = Map.tryFind idx acc |> Option.defaultValue (Rat qZero)
                Map.add idx (canonicalMultiExpr (cur - c)) acc)
        DiffForm(merged)

    /// Exterior wedge product omega ^ eta with automatic antisymmetrization and dx_i ^ dx_i = 0.
    static member Wedge (w1: DiffForm, w2: DiffForm) : DiffForm =
        let mutable acc = Map.empty<int list, Expr>
        for KeyValue(idx1, c1) in w1.Terms do
            for KeyValue(idx2, c2) in w2.Terms do
                match DiffForm.CanonicalizeBasis(idx1 @ idx2) with
                | None -> ()
                | Some(sgn, canonIdx) ->
                    let prod = if sgn > 0 then c1 * c2 else -(c1 * c2)
                    let cur = Map.tryFind canonIdx acc |> Option.defaultValue (Rat qZero)
                    acc <- Map.add canonIdx (canonicalMultiExpr (cur + prod)) acc
        DiffForm(acc)

/// Unified Multivariate Vector Calculus & Exterior de Rham Operators (ADR-0002 §4).
[<AutoOpen>]
module VectorAndFormCalculus =

    /// Gradient vector Grad [x_1; ...; x_d] f = [df/dx_1; ...; df/dx_d].
    let Grad (coords: Expr list) (f: Expr) : ManifoldVector =
        ManifoldVector(coords |> List.toArray |> Array.map (fun v -> D 1 v f))

    /// Divergence Div [x_1; ...; x_d] F = sum_{i=1}^d dF_i / dx_i.
    let Div (coords: Expr list) (vecField: ManifoldVector) : Expr =
        if coords.Length <> vecField.Dimension then invalidArg (nameof vecField) "Coordinate count must match vector field dimension."
        let mutable acc = Rat qZero
        for i in 0 .. coords.Length - 1 do
            acc <- acc + D 1 coords.[i] vecField.[i]
        canonicalMultiExpr acc

    /// 3D Curl (rotor) Curl3D [x; y; z] [Fx; Fy; Fz] = [dFz/dy - dFy/dz; dFx/dz - dFz/dx; dFy/dx - dFx/dy].
    let Curl3D (coords: Expr list) (vecField: ManifoldVector) : ManifoldVector =
        if coords.Length <> 3 || vecField.Dimension <> 3 then invalidArg (nameof vecField) "Curl3D requires 3 coordinates and a 3D vector field."
        let cx, cy, cz = coords.[0], coords.[1], coords.[2]
        let fx, fy, fz = vecField.[0], vecField.[1], vecField.[2]
        ManifoldVector([|
            canonicalMultiExpr (D 1 cy fz - D 1 cz fy)
            canonicalMultiExpr (D 1 cz fx - D 1 cx fz)
            canonicalMultiExpr (D 1 cx fy - D 1 cy fx)
        |])

    /// Jacobian matrix J_{i, j} = dF_i / dx_j.
    let Jacobian (coords: Expr list) (vecField: ManifoldVector) : ManifoldMatrix =
        let cArr = List.toArray coords
        ManifoldMatrix(Array2D.init vecField.Dimension cArr.Length (fun i j -> D 1 cArr.[j] vecField.[i]))

    /// Hessian matrix H_{i, j} = d^2 f / (dx_i dx_j).
    let Hessian (coords: Expr list) (f: Expr) : ManifoldMatrix =
        let cArr = List.toArray coords
        ManifoldMatrix(Array2D.init cArr.Length cArr.Length (fun i j -> D 1 cArr.[i] (D 1 cArr.[j] f)))

    /// d-dimensional Laplacian Delta f = sum_{i=1}^d d^2 f / dx_i^2.
    let Laplacian (coords: Expr list) (f: Expr) : Expr =
        let mutable acc = Rat qZero
        for v in coords do
            acc <- acc + D 2 v f
        canonicalMultiExpr acc

    /// Exterior de Rham differential d(omega) = sum_{j=0}^{d-1} sum_I (df_I / dx_j) dx_j ^ dx_I.
    /// Unifies Grad (on 0-forms), Curl (on 1-forms), and Div (on (d-1)-forms), satisfying d(d(omega)) === 0!
    let ExteriorD (coords: Expr list) (omega: DiffForm) : DiffForm =
        let cArr = List.toArray coords
        let mutable acc = Map.empty<int list, Expr>
        for KeyValue(idxList, coeff) in omega.Terms do
            for j in 0 .. cArr.Length - 1 do
                match DiffForm.CanonicalizeBasis(j :: idxList) with
                | None -> ()
                | Some(sgn, canonIdx) ->
                    let dCoeff = D 1 cArr.[j] coeff
                    let term = if sgn > 0 then dCoeff else -dCoeff
                    let cur = Map.tryFind canonIdx acc |> Option.defaultValue (Rat qZero)
                    acc <- Map.add canonIdx (canonicalMultiExpr (cur + term)) acc
        DiffForm(acc)
