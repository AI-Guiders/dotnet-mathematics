# Guiders Mathematics (.NET 11 Universal Algebraic CAS & Polar-Projective Calculus)

Recursive algebraic rings, fields, polynomial rings $F[x]$, rational function fields $F(x) = \mathrm{Frac}(F[x])$, differential function rings, and root-free Polar–Cartesian Rotator Calculus built on **.NET 11 Generic Math** (`static abstract` operator interfaces).

## Core Architecture (`src/Guiders.Mathematics/`)
1. **`AlgebraicInterfaces.cs`** — `IRing<TSelf>`, `IEuclideanRing<TSelf>`, `IField<TSelf>`, `IDiffRing<TSelf>`, and universal `EuclideanAlgorithms.Gcd<T>` / `ExtGcd<T>` shared across integers $\mathbb{Z}$ and polynomial rings $F[x]$.
2. **`Frac.cs`** — `BigIntRing` ($\mathbb{Z}$) and the universal fraction field constructor `Frac<T> where T : IEuclideanRing<T>`:
   - `Frac<BigIntRing>` is the exact rational field $\mathbb{Q}$;
   - `Frac<Poly<F>>` is the exact rational function field $F(x) = \{P(x)/Q(x)\}$ with automatic polynomial GCD reduction.
3. **`Poly.cs`** — `Poly<F> where F : IField<F>` ($F[x]$ with `P1 + P2`, `P1 - P2`, `P1 * P2`, `P1 / P2`, `P1 % P2`, `P1.D()`, Horner evaluation `P[x]`, and Ostrogradsky–Hermite algebraic reduction `HermiteReduce` via `ExtGcd`).
4. **`DiffFunc.cs`** — `DiffFunc<T>` functional differential ring (`f + g`, `f - g`, `f * g`, `f / g`, `f.D(n)`, Wronskian, and the pole-free quotient derivative tower $D^n(f/g) = N_n(x)/G_n(x)$).
5. **`PolarRotator.cs`** — Exact integer Polar $\leftrightarrow$ Cartesian bijection $(M, \varphi) \leftrightarrow (X, Y)$ without square roots or series, constant Wronskian $W_Q(\varphi) \equiv Q$, Weierstrass $S^1$ lift, and root-free / log-free Gudermann–Minkowski hyperbolic functions (`HyperbolicTripleQ`, `InvHypQ`).

## Build & Test
```bash
dotnet test AIGuiders.Mathematics.slnx -c Release
```
