import _native_ldh_flux_15.C30RSeatFluxEnds
import integration_tod3.SpinActualSameFoldedMarkPaysNativePlus

/-! Pulling back a scalar along an actual chart map. The only frame identification
is geometric (the image of each tangent leg), not a potential derivative. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function MeasureTheory Tod4 SpinClifford SwitchedFlux PairedGeometry RestHarmonic SpinEnd EMClassification.PairedFlux
open scoped Topology BigOperators Matrix ContDiff Manifold
noncomputable section
set_option autoImplicit false

def nativePhysicalLeg (h:SpatialCov2) (x:SpaceModel) (i:Ix3) : SpaceModel :=
  ∑ j:Ix3,(actualSpinFrame (h x) j i) • (endUnitAxis j)

theorem native_leg_evaluates_the_actual_scalar_derivative
    (h:SpatialCov2) (u:SpaceModel→ℝ) (x:SpaceModel) (i:Ix3):
    actualNativeFrameD h u x i=(fderiv ℝ u x) (nativePhysicalLeg h x i) := by
  unfold nativePhysicalLeg
  rw [map_sum]
  simp only [map_smul,smul_eq_mul]
  rfl

theorem registered_chart_lift_reads_the_physical_scalar_differential
    (h:SpatialCov2) (x:SpaceModel) (I:SpaceModel→SpaceTimeModel)
    (D:SpaceModel→L[ℝ]SpaceTimeModel) (DI:HasFDerivAt I D x)
    (u:SpaceModel→ℝ) (v:SpaceTimeModel→ℝ)
    (germ:u=ᶠ[𝓝 x] fun q=>v (I q)) (dv:DifferentiableAt ℝ v (I x))
    (i:Ix3) (leg:SpaceTimeModel) (geometric:D (nativePhysicalLeg h x i)=leg):
    actualNativeFrameD h u x i=(fderiv ℝ v (I x)) leg := by
  have eq:fderiv ℝ u x=fderiv ℝ (fun q=>v (I q)) x:=germ.fderiv_eq
  have chain:HasFDerivAt (fun q=>v (I q)) ((fderiv ℝ v (I x)).comp D) x:=
    dv.hasFDerivAt.comp x DI
  rw [native_leg_evaluates_the_actual_scalar_derivative,eq,chain.fderiv,
    ContinuousLinearMap.comp_apply,geometric]

#print axioms registered_chart_lift_reads_the_physical_scalar_differential
end
end EMClassification.Tod3.C30RSeatFlux