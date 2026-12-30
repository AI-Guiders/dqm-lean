import Lake
open Lake DSL

package «dqm-mathlib-bridge» where
  version := v!"1.0.0"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

/-- Contour 1 (imported locally): Pure Constructive Mathematics & DQM Core. -/
lean_lib «ConstructiveCore» where
  srcDir := "../Constructive"
  roots := #[
    `AxiomGuard,
    `RotatorQuadrature,
    `ProjectiveFieldCalculus,
    `InverseTrigHyperbolic,
    `LogicCohomology,
    `PillaiDiophantine,
    `AbcPlanetaryWronskian,
    `ModelTheoreticLimit,
    `CollatzPlanetarySplice,
    `CollatzGearMonoid,
    `RiemannHolonomy,
    `MinkowskiCounterwaveCascade,
    `StokesJordanLebesgueMeasure
  ]

/-- Contour 1B (imported locally): `MtCarrier.Spec` for the Catalan lock bridge. -/
lean_lib «MtCarrierCore» where
  srcDir := ".."
  roots := #[`MtCarrier.Spec]

/-- Contour 2: Standard `mathlib4` interoperability bridge (where classical `Mathlib` definitions live). -/
@[default_target]
lean_lib «MathlibBridge» where
  roots := #[`MathlibBridge]
