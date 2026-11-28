# Guiders Mathematics (.NET 11 Polar-Projective Manifold Calculus & Symbolic DSL)

Direct `.NET 11` (C# 15 Generic Math + F# 10 Symbolic DSL) realization of **Book V (*Projective Manifold Mathematics*)** and [`AI-Guiders/dqm-lean`](https://github.com/AI-Guiders/dqm-lean) (`Constructive/`).

All algebraic, trigonometric, hyperbolic, differential, and integral operations (`+`, `-`, `*`, `/`, `^`, `D(n, f)`, `Integrate`) execute **inside the polar-projective manifold $\mathcal{M}$ over $\mathbb{Z}$ without division**, and project to standard $\mathbb{Q}$, $\mathbb{R}$, or $\mathbb{C}$ via the Mal'cev homomorphism `Project<TManifold, TTarget>`:

## Modules
1. **`ManifoldContracts.cs`** — `IManifoldAlgebra<TSelf>`, `IManifoldDiff<TSelf>`, `IProjectable<TManifold, TTarget>`, target sorts `QVal` ($\mathbb{Q}$), `RBracket` ($\mathbb{R}$ as a Stern–Brocot / $\mathrm{SL}_2(\mathbb{Z})$ bracket with Wronskian $\Delta$), `CVal` ($\mathbb{C}$), and prefix operators `D(n, f)` and `Project<TManifold, TTarget>(m)`.
2. **`PolarManifold.cs`** — Natural polar manifold coordinates `PolarPoint(Q, M, φ)` ($\mathbb{N}^+ \times \mathbb{Z}_{4Q}$):
   - $O(1)$ de Moivre polar exponentiation `pt ^ n` ($\varphi \mapsto (n\cdot\varphi) \bmod 4Q$),
   - Root-free and series-free Polar $\leftrightarrow$ Cartesian bijection $(M, \varphi) \leftrightarrow (X, Y)$ (`FromCartesian`, `Atan2L1RingQ`, `Acot2L1RingQ`),
   - Identically constant difference Wronskian $W_Q(\varphi) \equiv Q$,
   - Brahmagupta–Weierstrass lift `ToWeierstrass()` and root-free inverse descent `FromWeierstrassFirstQuad(Q, X)` ($2QC = Q^2 + X$, $2QS = Q^2 - X$),
   - Gudermann–Minkowski hyperbolic triple `ToHyperbolic()` ($\mathcal{Ch}_Q^2 - \mathcal{Sh}_Q^2 \equiv D_{\mathrm{hyp}}^2$) and root-free / log-free `InvHypQ`.
3. **`ProjectiveFields.cs`** — Division-free homogeneous manifold fields:
   - `GaussManifoldPoint(X, Y, R)` ($\mathbb{Q}(i)$, division via `ProjectiveInverse() = (R*X, -R*Y, X² + Y²)`),
   - `QuadManifoldPoint(A, B, D, m)` ($\mathbb{Q}(\sqrt{m})$, division via `ProjectiveInverse() = (D*A, -D*B, A² - m*B²)`),
   - `Cyclotomic8Point(A0, A1, A2, A3, D)` ($\mathbb{Q}(\zeta_8) = \mathbb{Q}(i, \sqrt{2})$).
4. **`ManifoldCalculus.cs`** — Pole-free quotient derivative towers and cuboctahedron cubature:
   - `ManifoldFunc` (`+`, `-`, `*`, `/`, and arbitrary-order derivative `D(n)` via $N_{k+1}(x) = N_k(x+1)g(x) - N_k(x)g(x+k+1)$, $G_n(x) = \prod_{j=0}^n g(x+j)$),
   - `PochhammerPoly` (falling-factorial basis $x^{\underline{k}}$ where $D^n(x^{\underline{k}}) = k^{\underline{n}}x^{\underline{k-n}}$ and $\sum_{x=0}^{N-1} x^{\underline{k}} = \frac{N^{\underline{k+1}}}{k+1}$ are exact index shifts without remainder),
   - `CuboctahedronCubature` (3D Archimedes-belt Simpson cubature on $O_2(3)$ with weights `4 : 16 : 4` and general scale-$b$ Fresnel–Gauss–Plancherel law $\mathcal{C}_{\mathrm{Fresnel}}(b) = 4b^3$).
5. **`PadeSl2Tower.cs`** — Monoid of Padé–$\mathrm{SL}_2(\mathbb{Z})$ approximant towers `PadeTowerPoint(P, Q)` and cubic root compression.
6. **`Guiders.Mathematics.Symbolic/SymbolicCas.fs`** — F# 10 symbolic DSL `ManifoldExpr` and `ManifoldDsl` (`D`, `Project`, `evalOnGaussManifold`, `toManifoldFunc`).

## Build & Test
```bash
dotnet test AIGuiders.Mathematics.slnx -c Release
```
