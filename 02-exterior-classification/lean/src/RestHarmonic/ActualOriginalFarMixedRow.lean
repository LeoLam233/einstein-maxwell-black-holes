import integration_tod3.StationaryActualAffineChartTensor
import integration_tod3.RestActualOriginalGraphTimeShear
import integration_tod3.RestActualSameGraphLapseOuterFlux

/-! The actual mixed row in the one original graph is precisely
the real height-shift row -f(dv+theta); this is what controls the
ordinary spatial shift on the true tail in the no-inner proof. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 760000

theorem rest_mass_actual_graph_shear_first_axis_vectors
    (v : SpaceModel→ℝ) (z : SpaceTimeModel)
    (dv : DifferentiableAt ℝ v (restActualGraphProjection z)) :
    fderiv ℝ (restActualGraphTimeShear v) z (eAxis 0)=eAxis 0 ∧
    ∀ i : Ix3,fderiv ℝ (restActualGraphTimeShear v) z (eAxis i.succ)=
      eAxis i.succ+(normCutSpatialPartial v (restActualGraphProjection z) i) • eAxis 0 := by
  let P := restActualGraphProjection
  let L := ContinuousLinearMap.toSpanSingleton ℝ (eAxis 0)
  have h := dv.hasFDerivAt.comp z P.hasFDerivAt
  have D : HasFDerivAt (restActualGraphTimeShear v)
      (ContinuousLinearMap.id ℝ SpaceTimeModel+L.comp ((fderiv ℝ v (P z)).comp P)) z :=
    (hasFDerivAt_id (𝕜:=ℝ) z).add (L.hasFDerivAt.comp z h)
  have E (d : SpaceTimeModel) : fderiv ℝ (restActualGraphTimeShear v) z d=
      d+((fderiv ℝ v (P z)) (P d)) • eAxis 0 := by
    rw [D.fderiv]
    rfl
  refine ⟨?_,?_⟩
  · rw [E,rest_actual_graph_projection_axis0,map_zero,zero_smul,add_zero]
  · intro i
    rw [E,rest_actual_graph_projection_axes]
    rfl

theorem rest_mass_actual_original_graph_written_mixed_row
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V) (τ : ℝ)
    (v : SpaceModel→ℝ) (x : SpaceModel) (z : SpaceTimeModel)
    (same : restActualGraphProjection z=x) (dv : DifferentiableAt ℝ v x)
    (stat : C.metric (restActualGraphTimeShear v z)=C.metric (restTimeWrittenSlice τ x))
    (f0 : restMassSameWrittenF C τ x≠0) (i : Ix3) :
    (actualCoordinatePull (restActualGraphTimeShear v) C.metric z) 0 i.succ=
      -restMassSameWrittenF C τ x * restMassSamePhysicalGraphShift C τ v x i := by
  let Φ := restActualGraphTimeShear v
  have dV : DifferentiableAt ℝ v (restActualGraphProjection z) := same.symm ▸ dv
  have J := rest_mass_actual_graph_shear_first_axis_vectors v z dV
  have hd : DifferentiableAt ℝ Φ z := by
    unfold Φ restActualGraphTimeShear
    exact differentiableAt_id.add ((dV.comp z restActualGraphProjection.differentiableAt).smul (differentiableAt_const _))
  have K := actual_coordinatePull_chartB Φ C.metric z hd 0 i.succ
  change (actualCoordinatePull Φ C.metric z) 0 i.succ=_
  rw [K,J.1,J.2 i,same,map_add,map_smul,smul_eq_mul,chartB_axes,chartB_axes]
  rw [stat]
  unfold restMassSamePhysicalGraphShift restActualPhysicalOrbitShift
  rw [rest_mass_same_written_f_is_Killing_norm] at f0 ⊢
  have g0 : C.metric (restTimeWrittenSlice τ x) 0 0≠0 := neg_ne_zero.mp f0
  field_simp [g0]
  ring

#print axioms rest_mass_actual_graph_shear_first_axis_vectors
#print axioms rest_mass_actual_original_graph_written_mixed_row
end
end EMClassification.Tod3.RestHarmonic
