import C30RTod5OneOriginalPhysicalZoomReadsAllActualLateExtremeRoofsOnTheirBufferedUncutDepthWindowsAndTheirSameGaussianEvents

namespace EMClassification.Tod4
open Set Filter Function Topology Metric ContinuousLinearMap C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "Ω" => (ℝ×ℝ)

def c30rTod5ExtremeRatioOneSpatialFoot (z:Ω):V:=
  endUnitAxis 0+z.1•endUnitAxis 1+z.2•endUnitAxis 2

theorem c30rTod5_the_ratio_one_spatial_foot_reads_the_original_radial_and_angular_columns (z:Ω):
    (c30rTod5ExtremeRatioOneSpatialFoot z) 0=1 ∧
      ((c30rTod5ExtremeRatioOneSpatialFoot z) 1,(c30rTod5ExtremeRatioOneSpatialFoot z) 2)=z:=by
  simp [c30rTod5ExtremeRatioOneSpatialFoot,endUnitAxis,PiLp.add_apply,PiLp.smul_apply]

theorem c30rTod5_the_ratio_one_spatial_foot_is_the_literal_native_coordinate_vector (z:Ω):
    c30rTod5ExtremeRatioOneSpatialFoot z=WithLp.toLp 2 ![1,z.1,z.2]:=by
  have h:=c30rTod5_the_ratio_one_spatial_foot_reads_the_original_radial_and_angular_columns z
  apply PiLp.ext
  intro i
  fin_cases i
  · exact h.1
  · exact congrArg Prod.fst h.2
  · exact congrArg Prod.snd h.2

theorem c30rTod5_one_true_fixed_alpha_spatial_comparison_ball_receives_an_open_neighborhood_in_the_same_original_angular_body
    {C:Type*}[TopologicalSpace C](a:OpenPartialHomeomorph C Ω)(i:C)(ai:i∈a.source)(r:ℝ)(rp:0<r):
    ∃U:Set C,IsOpen U ∧ i∈U ∧ U⊆a.source ∧
      ∀y∈U,c30rTod5ExtremeRatioOneSpatialFoot (a y)∈ball (c30rTod5ExtremeRatioOneSpatialFoot (a i)) r:=by
  let A:=c30rTod5ExtremeRatioOneSpatialFoot
  have Ac:Continuous A:=by
    change Continuous (fun z:Ω=>endUnitAxis 0+z.1•endUnitAxis 1+z.2•endUnitAxis 2)
    exact (continuous_const.add (continuous_fst.smul continuous_const)).add (continuous_snd.smul continuous_const)
  let W:=A ⁻¹' ball (A (a i)) r
  have Wo:IsOpen W:=isOpen_ball.preimage Ac
  let U:=a.source∩a ⁻¹' W
  have Uo:IsOpen U:=a.continuousOn.isOpen_inter_preimage a.open_source Wo
  exact ⟨U,Uo,⟨ai,mem_ball_self rp⟩,fun y hy=>hy.1,fun y hy=>hy.2⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_ratio_one_spatial_foot_is_the_literal_native_coordinate_vector
#print axioms EMClassification.Tod4.c30rTod5_one_true_fixed_alpha_spatial_comparison_ball_receives_an_open_neighborhood_in_the_same_original_angular_body
