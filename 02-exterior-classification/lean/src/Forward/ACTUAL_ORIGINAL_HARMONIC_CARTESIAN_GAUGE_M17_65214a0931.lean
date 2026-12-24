import TOD2_FORWARD_ACTUAL_ANY_NORMALIZED_TRUE_CARTESIAN_STATIONARY_CHART_INTEGRATES_THE_FULL_FLOW_M17
import integration_tod3.RecoveryActualMatchingMPChartReadsTrueRawHarmonicDevelopedOrbit

/-! Spatial registration with the original ADM harmonic orbit chart
for any actual Cartesian stationary gauge, in particular the genuine
rotating KN rest chart of an arbitrary original solution. -/
namespace EMClassification.ConverseGlue
open Set Filter Function Topology Tod3.Recovery Tod3.RestHarmonic MPCenters
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1950000
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def actualMatchedCartesianSpatialDevelopment
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    {U:Set SpaceTimeModel} (C : ChartDiffeo H.outside U) (q : OrbitSpace H.flow H.outside) : SpaceModel :=
  actualSingleCoulombSpatialProjection (C.toFun (D.product (0,q)).val)

theorem actual_same_stationary_Cartesian_chart_reads_developed_orbit
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    {U:Set SpaceTimeModel} (α:ℝ) (C : ChartDiffeo H.outside U)
    (flow:∀(x:M),x∈H.outside→∀t:ℝ,C.toFun (H.flow.eval t x)=C.toFun x+(t/α) • eAxis 0) (x : H.actualOutsideOpen) :
    actualSingleCoulombSpatialProjection (C.toFun x.val)=actualMatchedCartesianSpatialDevelopment H τ D C (H.actualOrbitProjection x) := by
  let z := D.product.symm x
  have e : D.product z=x := D.product.apply_symm_apply x
  have proj : H.actualOrbitProjection x=z.2 := by rw [←e];exact D.orbit z.1 z.2
  let v := (D.product (0,z.2)).val
  have f : x.val=H.flow.eval z.1 v := (congrArg (fun y:H.actualOutsideOpen=>y.val) e).symm.trans (D.flow z.1 z.2)
  rw [proj]
  change actualSingleCoulombSpatialProjection (C.toFun x.val)=actualSingleCoulombSpatialProjection (C.toFun v)
  rw [f]
  rw [flow v (D.product (0,z.2)).property z.1,map_add,map_smul,(mp_actual_one_pole_spatial_projection_slots 0).1,smul_zero,add_zero]

theorem actual_stationary_Cartesian_chart_has_the_original_harmonic_end_spatial_registration
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    (p : NNReal) (p1 : p<1) (lip : LipschitzWith p (normOriginalRestHarmonicSpatialDisplacement D.u))
    {U:Set SpaceTimeModel} (α:ℝ) (C : ChartDiffeo H.outside U)
    (flow:∀(x:M),x∈H.outside→∀t:ℝ,C.toFun (H.flow.eval t x)=C.toFun x+(t/α) • eAxis 0) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    ∃ R≥D.productRadius,∃ e : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel,
      e.target={y|R<‖y‖} ∧ ContMDiffOn CutModel CutModel ∞ e e.source ∧
      ContMDiffOn CutModel CutModel ∞ e.symm e.target ∧
      ∃ R₀:ℝ,∀ x:SpaceModel,R₀<‖x‖→
        actualSingleCoulombSpatialProjection (C.toFun (H.selectedEnd.ι x))=
          (actualMatchedCartesianSpatialDevelopment H τ D C ∘ e.symm) (restMassActualHarmonicSpatialForwardFromRaw D.m D.u x) := by
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  obtain ⟨R,lb,e,tar,ef,inv,orbit⟩ := actual_recovery_true_original_selected_orbit_has_harmonic_address H τ D
  let b := ‖normOriginalRestHarmonicSpatialDisplacement D.u 0‖
  let a := 1-(p:ℝ)
  have a0 : 0<a := sub_pos.mpr (show (p:ℝ)<1 from p1)
  refine ⟨R,lb,e,tar,ef,inv,max H.R ((R+b)/a),?_⟩
  intro x hx
  let k : H.FarLabel := ⟨x,(le_max_left _ _).trans_lt hx⟩
  let G := restMassActualHarmonicSpatialForwardFromRaw D.m D.u
  have big : R+b<a*‖x‖ := by rw [mul_comm];exact (div_lt_iff₀ a0).mp ((le_max_right _ _).trans_lt hx)
  have low := actual_recovery_solved_harmonic_forward_coercive_on_original_radius D.m D.u p p1 lip x
  have far : R<‖G x‖ := by change a*‖x‖-b≤‖G x‖ at low;linarith only [low,big]
  obtain ⟨src,r⟩ := orbit k far
  change e (H.actualTailQuotient k)=G x at r
  have q : e.symm (G x)=H.actualTailQuotient k := by rw [←r,e.left_inv src]
  have left := actual_same_stationary_Cartesian_chart_reads_developed_orbit H τ D α C flow (H.actualTailCut k).val
  rw [H.actualTailCut_val] at left
  change _=actualMatchedCartesianSpatialDevelopment H τ D C (e.symm (G x))
  rw [q]
  exact left


end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.actual_stationary_Cartesian_chart_has_the_original_harmonic_end_spatial_registration
