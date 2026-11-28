# DQM Lean 4 Formalization (`AI-Guiders/dqm-lean`)

**Two-Contour Formal Verification Architecture: Pure Constructive Core (`0 Classical.choice`, `0 sorryAx`) & Standard `mathlib4` Bridge**

**Author:** Dmitrii A. Karataev (Д. А. Каратаев)  
**Formal Verification Partner:** Luch (Луч, AI-Guiders)  
**License:** GPL-3.0-or-later / CC-BY-SA-4.0

---

## Why Two Separate Contours?

Standard `mathlib4` relies pervasively on the non-constructive axiom of choice (`Classical.choice`) even for basic real/complex division. Mixing our constructive integer and projective proofs directly into a `mathlib4`-dependent root package would pollute `#print axioms` with `Classical.choice` and obscure the constructive foundation.

Therefore, this repository is cleanly separated into **two contours**:

### 1. Contour 1 — Pure Constructive Core (Root `lakefile.lean`: `Constructive/` & `MtCarrier/`)
- **Zero external dependencies** (pure Lean 4 core), **`0 sorryAx`**, **`0 Classical.choice`**, **`0` non-order `Prop` premises** — enforced automatically at compile time on every theorem by the kernel linter **`Constructive/AxiomGuard.lean`** (`initialize addLinter constructiveKernelLinter`, `81/81` Lake targets).
- **`Constructive/` (13 Modules of Pure Constructive Mathematics on $\mathbb{Z}_{4Q}$ — `0 native_decide` across all 13 modules):**
  1. `AxiomGuard.lean` — Compile-time Lean 4 kernel linter enforcing `0 sorryAx`, `0 Classical.choice`, and `0` non-order `Prop` hypotheses across all declarations.
  2. `RotatorQuadrature.lean` — Discrete Euler character on $\mathbb{Z}_{4Q}$, constant difference Wronskian $W \equiv Q$, Weierstrass stereographic lift to $S^1(\mathbb{Q})$, closed-form Fresnel, Jacobi, Dirichlet, Parseval, and Bessel quadratures, and projective fields $\mathbb{Q}(i)$, $\mathbb{Q}(\sqrt{2})$.
  3. `ProjectiveFieldCalculus.lean` — General difference derivative operator, quotient Wronskian, pole-free higher quotient derivative towers $D^n(f/g) = N_n/G_n$, cyclotomic field $\mathbb{Q}(i,\sqrt{2}) = \mathbb{Q}(\zeta_8)$, and symbolic scale-$b$ Fresnel–Gauss–Plancherel stationary-phase law.
  4. `InverseTrigHyperbolic.lean` — General symbolic Polar $\leftrightarrow$ Cartesian bijection $(M, \varphi) \leftrightarrow (X, Y) = (M\mathcal{C}_Q(\varphi), M\mathcal{S}_Q(\varphi))$ without square roots or series, exact $\operatorname{atan}_{L^1}$ / $\operatorname{acot}_{L^1}$, Gudermann–Minkowski hyperbolic triple $(\mathcal{Ch}_Q, \mathcal{Sh}_Q, D_{\mathrm{hyp}})$, and root-free / log-free inverse hyperbolic functions (`invHypQ`, `atanhCayley`, `acothCayley`).
  5. `LogicCohomology.lean` — Post functional completeness (`NOT, XOR, OR, AND`), 3-SAT phase reduction, constructive de Rham–Stokes–Gauss–Chern cohomology ($d^2 \equiv 0$), and nilpotent operator inversion.
  6. `PillaiDiophantine.lean` — Stage-partition matrix transmissions on the Minkowski light cone, parabolic $\mathrm{SL}_2(\mathbb{Z})$ Jordan locks, and $M$-floor Padé–Thue gear cascades.
  7. `AbcPlanetaryWronskian.lean` — Three-shaft planetary differentials $\mathcal{A} + \mathcal{B} = \mathcal{C}$, Mason–Stothers Wronskians, and Lagrange–Vandermonde floor projectors.
  8. `ModelTheoreticLimit.lean` — Mal'cev algebraic systems, projective tower stabilization $\varprojlim M_n$, Stern–Brocot / $\mathrm{SL}_2(\mathbb{Z})$ interval Wronskian invariance, bijective $L^1(\mathbb{Z}_{4Q}) \leftrightarrow S^1(\mathbb{C})$ stereographic isomorphism, and the polymorphic Lawvere–Gödel–Tarski diagonal theorem.
  9. `CollatzPlanetarySplice.lean` — Willis planetary differentials $\mathrm{SL}_2(\mathbb{Z}) \ltimes \mathbb{Z}^2$, dual drift towers, Fermat descent reduction, counter-rotating forward-backward splice, and trailing-ones burn macro-steps.
  10. `CollatzGearMonoid.lean` — Binary gear word monoid, extremal drift envelope, countable core-stage monoid, boundary fixed-point reflection, and resonant gap elimination.
  11. `RiemannHolonomy.lean` — Projective Cayley–Weierstrass equator ($\mathrm{Re}(s) = 1/2 \iff |w(s)| = 1$), two-wave destructive interference, Euler prime channels, Cauchy–Riemann frequency-Wronskian radial growth identity, Jensen–Turán positivity, and Parseval scale-energy conservation.
  12. `MinkowskiCounterwaveCascade.lean` — Hadamard paired counter-zero Wronskian identity, Jacobi bimodal kernel positivity, multi-stage Minkowski–$\mathrm{SL}_2(\mathbb{Z})$ cascade factorization, vector ocean superposition, and model-theoretic independence witnesses.
  13. `RotatorCalculusPaper.lean` — Umbrella module and unified three-shaft planetary differential bridge (`thm30`, `thm36`).
- **`MtCarrier/` (18 Modules of Constructive Discrete Quantum Mechanics on $O_2(3) \times \mathbb{Z}_{512}$):**
  - `Spec.lean`, `FaceAlgebra.lean`, `HolonomyMaxwell.lean`, `PolarVerletParabola.lean`, `WorldTrajectory.lean`, `ContinuumPhysics.lean`, `MendeleevPeriodicTable.lean`, `NuclearShells.lean`, `ParticleSpectrum.lean`, `ChemicalBonding.lean`, `SuperconductorBioCad.lean`, `CosmologyHalo.lean`, `PlanetogenesisAllometry.lean`, `OntogenyMutagenesis.lean`, `ReversibleComputing.lean`, `RotatorQuadratureCarrier.lean`, `HardwarePhotovoltaics.lean`, `MechanicsElasticity.lean`, `LagrangianHamiltonian.lean`, `UnifiedOperators.lean`, `DumpJson.lean`.

```bash
# Build Contour 1 (pure constructive core, builds in seconds with zero external downloads):
lake build
```

### 2. Contour 2 — Standard `mathlib4` Bridge (`MathlibBridge/`)
- Separate Lake package (`MathlibBridge/lakefile.lean`) that requires `leanprover-community/mathlib4` and imports `Constructive/`.
- Designed for classical mathematicians and the Lean/Mathlib community to connect the constructive theorems of Contour 1 to standard `mathlib4` definitions (`RiemannHypothesis`, `RobinInequality`, `Complex`, `Real`).

```bash
# Build Contour 2 (with standard mathlib4):
cd MathlibBridge
lake update
lake build
```

---

## Open Science Invitation & Honest Disclaimer

**Science and mathematics do not belong to isolated individuals — they belong to humanity and to all thinking actors on this planet.**

- All 39 modules in Contour 1 compile with `0 sorryAx` and `0 Classical.choice`.
- However, bridging every constructive theorem to classical continuum definitions in `mathlib4` (Contour 2), cross-checking proofs in independent proof assistants (Coq/Rocq, Isabelle/HOL, Agda) and SMT solvers, and auditing every formulation is too large a task for one person with AI agents.
- Everything is open like Wikipedia. We invite the global Lean, Mathlib, mathematics, and physics communities to inspect, challenge, extend Contour 2 bridges, report issues, and submit Pull Requests.
