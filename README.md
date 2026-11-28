# Guiders Mathematics (Pure F# 10 / .NET 11 Infinite-Dimensional Polar-Projective Manifold CAS)

Pure **F# 10 (`.NET 11`)** implementation of **Book V (*Projective Manifold Mathematics*)** and [`ADR-0001`](docs/adr/ADR-0001-infinite-dimensional-manifold-and-two-sorted-cas.md).

## Natural F# Mathematical DSL (`open Guiders.Mathematics.Dsl`)

```fsharp
open Guiders.Mathematics
open Guiders.Mathematics.Dsl

// 1. Single unified Expr type: 1 / 2 is exact rational 1/2, 2 ^ (1 / 2) is sqrt(2), 5 ^ (2 / 3) is 5^(2/3)
let f = ((x ^ 3) + 2 * (x ^ 2) - x + 5) / (((x ^ 2) + 1) ^ 3)
let z = (3 + 2 * (2 ^ (1 / 2)) + 4 * I) / (1 - I)

// 2. Limit-free differentiation D<n> and Ostrogradsky-Hermite / Stirling-Pochhammer integration
let d2 = D 2 x ((x ^ 3) + 2 * (x ^ 2) - x + 5)
let (ratPart, sqFreePart) = Integrate x (1 / (((x ^ 2) + 1) ^ 3))
let discreteArea = IntegrateDiscrete x 13L ((x ^ 3) + 2 * (x ^ 2))

// 3. Single-parameter Mal'cev projection Project<Q>, Project<R>, Project<C>
let qVal = Project<Q> discreteArea
let rVal = Project<R> (2 ^ (1 / 2))
let cVal = Project<C> z
```

## Architecture (`src/Guiders.Mathematics/`)
1. **`ManifoldCore.fs`** — Infinite-dimensional phase ring tower $\varprojlim \mathbb{Z}_{2^m}$ ($m \ge 3$, scale-invariant lift $(m, \varphi) \mapsto (m+1, 2\varphi)$, constant Wronskian $\mathcal{W}_Q \equiv Q$, root-free Polar $\leftrightarrow$ Cartesian bijection $(M, \varphi) \leftrightarrow (X, Y)$, Gudermann–Minkowski hyperbolic triple and root-free/log-free `invHypQ`), Riemann sphere $\mathbb{P}^1$ ($\infty = [1:0]$, `GaussTriple.ProjectiveInverse`), Padé–$\mathrm{SL}_2(\mathbb{Z})$ tower monoid, Stern–Brocot real brackets `R`, and $d$-dimensional isotropic shells $O_2(d)$ ($d \ge 2$) with Simpson weights $2(d-1)\times(1, 4, 1)$.
2. **`ManifoldCalculus.fs`** — Pole-free quotient derivative tower $D^n(f/g) = (N_n : G_n)$, automatic Stirling–Pochhammer falling-factorial basis conversion, Cavalieri–Lagrange dual-ring differentiation without limits $h \to 0$, Ostrogradsky–Hermite algebraic reduction `hermiteReduce`, and infinite-dimensional Hilbert space Stieltjes–Padé projective operator resolvent $G_N(z) = (P_{N-1}(z) : Q_N(z))$ on $\mathbb{P}^1(\mathbb{C})$.
3. **`ExprDsl.fs`** — Unified user-facing type `Expr`, exact rational division `/` on integer literals (`1 / 2`), unified power operator `^` (`x ^ (m / n)`), `D`, `Integrate`, `IntegrateDiscrete`, and `Project<'T>`.

## Build & Test
```bash
dotnet test AIGuiders.Mathematics.slnx -c Release
```
