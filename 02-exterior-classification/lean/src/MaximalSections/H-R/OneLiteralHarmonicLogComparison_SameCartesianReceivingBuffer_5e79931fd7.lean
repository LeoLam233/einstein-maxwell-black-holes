import C30RTod5TheOriginalHarmonicLogReceivingChartPaysTheActualSpatialProjectionAndFirstDerivativeInTheSameCartesianAxes
import C30RTod5TheActualNonstationaryRindlerRectanglePaysTheSameOldGraphItsOriginalCentralTimeAngleWithoutAnyBoundarySlopeR4

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel

def c30rTod5HarmonicComparisonOpenSpacetimeBox:Set E :=
  {z|axisRead 0 z∈Ioo (-2:ℝ) 2 ∧ axisRead 1 z∈Ioo (Real.exp (-18)) (Real.exp 18) ∧
    axisRead 2 z∈Ioo (-18:ℝ) 18 ∧ axisRead 3 z∈Ioo (-18:ℝ) 18}

def c30rTod5HarmonicComparisonOpenSpatialBox:Set V :=
  {y|y 0∈Ioo (Real.exp (-18)) (Real.exp 18) ∧ y 1∈Ioo (-18:ℝ) 18 ∧ y 2∈Ioo (-18:ℝ) 18}

/-- The fixed true compact log wall box sits inside the same
large Cartesian receiving patch, uniformly in the original far
center. Its ordinary open recut contains the full comparison graph,
including all three of its finite walls. -/
theorem c30rTod5_the_true_old_harmonic_log_box_sits_inside_the_actual_cartesian_buffer_and_receives_its_same_small_height_graph
    (u:V→ℝ)(Ubound:∀x∈c30rTod5HarmonicComparisonOpenSpatialBox,|u x|≤(1:ℝ)):
    let K:=c30rTod5ClosedRectangularPhysicalComparisonBox 2 18 18
    let W:=c30rTod5HarmonicComparisonOpenSpacetimeBox
    let U:=c30rTod5HarmonicComparisonOpenSpatialBox
    IsCompact K ∧ (∀z∈K,0<axisRead 1 z) ∧
    MapsTo c30rTod5HarmonicLogSpatialReceiver K (ball (0:V) 64) ∧
    IsOpen W ∧ IsOpen U ∧ W⊆K ∧
    c30rTod5ClosedRectangularPhysicalComparisonBox 1 17 17⊆W ∧
    MapsTo (actualGraphTiltedRepackImmersion u) U W:=by
  intro K W U
  have kc:IsCompact K:=c30rTod5_the_actual_four_dimensional_comparison_box_is_compact_in_the_true_linear_physical_slots _ _ _
  have kp(z:E)(Z:z∈K):0<axisRead 1 z:=(Real.exp_pos _).trans_le Z.2.1.1
  have Wopen:IsOpen W:=
    (isOpen_Ioo.preimage (axisRead 0).continuous).inter
      ((isOpen_Ioo.preimage (axisRead 1).continuous).inter
        ((isOpen_Ioo.preimage (axisRead 2).continuous).inter (isOpen_Ioo.preimage (axisRead 3).continuous)))
  have Uopen:IsOpen U:=
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _:Ix3=>ℝ) 0)).inter
      ((isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _:Ix3=>ℝ) 1)).inter
        (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _:Ix3=>ℝ) 2)))
  have UK:W⊆K:=fun z Z=>⟨Ioo_subset_Icc_self Z.1,Ioo_subset_Icc_self Z.2.1,Ioo_subset_Icc_self Z.2.2.1,Ioo_subset_Icc_self Z.2.2.2⟩
  refine ⟨kc,kp,?_,Wopen,Uopen,UK,?_,?_⟩
  · intro z Z
    have θ₁:|axisRead 2 z|≤(18:ℝ):=abs_le.mpr Z.2.2.1
    have θ₂:|axisRead 3 z|≤(18:ℝ):=abs_le.mpr Z.2.2.2
    have rr:|Real.log (axisRead 1 z)|≤18:=by
      apply abs_le.mpr
      constructor
      · rw [←Real.log_exp (-18)]
        exact Real.log_le_log (Real.exp_pos _) Z.2.1.1
      · rw [←Real.log_exp 18]
        exact Real.log_le_log (kp z Z) Z.2.1.2
    have axis (i:Ix3):‖endUnitAxis i‖=1:=by
      rw [endUnitAxis_basis]
      exact (EuclideanSpace.basisFun Ix3 ℝ).orthonormal.norm_eq_one i
    change dist (c30rTod5HarmonicLogSpatialReceiver z) 0<64
    rw [dist_zero_right]
    calc
      _≤(|Real.log (axisRead 1 z)|+|axisRead 2 z|)+|axisRead 3 z|:=by
        unfold c30rTod5HarmonicLogSpatialReceiver
        have hc₁:=norm_add_le (Real.log (axisRead 1 z) • endUnitAxis 0) (axisRead 2 z • endUnitAxis 1)
        have hc₂:=norm_add_le (Real.log (axisRead 1 z) • endUnitAxis 0+axisRead 2 z • endUnitAxis 1) (axisRead 3 z • endUnitAxis 2)
        simp only [norm_smul,Real.norm_eq_abs,axis,mul_one] at hc₁ hc₂
        linarith only [hc₁,hc₂]
      _<64:=by linarith only [rr,θ₁,θ₂]
  · intro z Z
    refine ⟨⟨by linarith only [Z.1.1],by linarith only [Z.1.2]⟩,
      ⟨(Real.exp_lt_exp.mpr (by norm_num)).trans_le Z.2.1.1,Z.2.1.2.trans_lt (Real.exp_lt_exp.mpr (by norm_num))⟩,
      ⟨by linarith only [Z.2.2.1.1],by linarith only [Z.2.2.1.2]⟩,
      ⟨by linarith only [Z.2.2.2.1],by linarith only [Z.2.2.2.2]⟩⟩
  · intro y Y
    have v:=abs_le.mp (Ubound y Y)
    change u y∈Ioo (-2:ℝ) 2 ∧ y 0∈Ioo (Real.exp (-18)) (Real.exp 18)∧y 1∈Ioo (-18:ℝ) 18∧y 2∈Ioo (-18:ℝ) 18
    exact ⟨⟨by linarith only [v.1],by linarith only [v.2]⟩,Y⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_old_harmonic_log_box_sits_inside_the_actual_cartesian_buffer_and_receives_its_same_small_height_graph
