import TOD2_FORWARD_KN_ACTUAL_THE_REAL_PROJECTED_LEVI_CIVITA_IN_A_NONLINEAR_NORMAL_QUOTIENT_ROOM_IS_THE_PULLED_VARIABLE_SPATIAL_CHRISTOFFEL_PLUS_THE__HF42585D641_M99
namespace EMClassification.Tod3.Recovery
open Tod4 SpinClifford PairedGeometry Matrix Set Filter
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
local notation "E" => SpaceTimeModel

theorem kn_actual_the_first_differential_and_value_of_the_actual_projected_connection_in_a_genuine_normal_nonlinear_quotient_chart_come_from_the_same_horizontal_Einstein_Maxwell_room
    (Ω:Set E) (O:IsOpen Ω) (G:Cov2) (e:Ix3→E→E) (Y:E→E) (π:E→SpaceModel)
    (U:Set SpaceModel) (OU:IsOpen U) (h:SpatialCov2) (X c:SpaceModel→V3)
    (hs:∀i j,ContDiffOn ℝ ∞ (fun y=>h y i j) U)
    (sy:∀y∈U,∀i j,h y i j=h y j i)
    (po:∀y∈U,∀v:Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (dπ:∀z∈Ω,DifferentiableAt ℝ π z) (maps:∀z∈Ω,π z∈U) (M:∀z∈Ω,MetricConnectionAt G z)
    (de:∀z∈Ω,∀i,DifferentiableAt ℝ (e i) z) (axes:∀z∈Ω,∀i,fderiv ℝ π z (e i z)=endUnitAxis i)
    (met:∀z∈Ω,∀i j,chartB G z (e i z) (e j z)=h (π z) i j)
    (shift:∀z∈Ω,∀i,chartB G z (Y z) (e i z)=(h (π z) *ᵥ X (π z)) i)
    (br:∀z∈Ω,∀i j,chartTrueFieldBracket (e i) (e j) z=
        (actualHorizontalChartDensity h (π z) • horizontalCurvatureMatrix (c (π z))) i j • Y z)
    (z:E) (hz:z∈Ω) (one:h (π z)=1) (flat:∀k i j,normCutSpatialPartial (fun y=>h y i j) (π z) k=0)
    (dX:∀i,DifferentiableAt ℝ (fun y=>X y i) (π z)) (dc:∀i,DifferentiableAt ℝ (fun y=>c y i) (π z))
    (dg:∀i j k,DifferentiableAt ℝ (actualHorizontalSpatialGammaSlots h i j k) (π z)) (i j k:Ix3):
    let P:=knActualNonlinearPhysicalRaisedHorizontalConnection G e h π i j k
    let rhs:=fun w:E=>actualHorizontalSpatialGammaSlots h i j k (π w)+horizontalContorsionSlot (X (π w)) (c (π w)) i j k
    P z=rhs z ∧ DifferentiableAt ℝ P z ∧ fderiv ℝ P z=fderiv ℝ rhs z:=by
  intro P rhs
  let B:=knActualNativeRaisedPhysicalContorsion h (actualHorizontalChartDensity h) X c i j k
  let Γ:=actualHorizontalSpatialGammaSlots h i j k
  have germ:P=ᶠ[𝓝 z](fun w=>Γ (π w)+B (π w)):=by
    filter_upwards [O.mem_nhds hz] with w hw
    exact kn_actual_each_true_nonlinear_quotient_physical_horizontal_coordinate_frame_owns_the_real_projected_connection_as_its_three_dimensional_Christoffel_plus_the_correct_metric_contorsion G Y e h π X c w
      (dπ w hw) (M w hw) (de w hw)
      (fun a b=>((hs a b).contDiffAt (OU.mem_nhds (maps w hw))).differentiableAt (by simp))
      (fun a b=>by filter_upwards [OU.mem_nhds (maps w hw)] with t ht;exact sy t ht a b)
      (axes w hw) (fun a b=>by filter_upwards [O.mem_nhds hw] with v hv;exact met v hv a b) (shift w hw) (br w hw) i j k
  have n:=kn_actual_the_physically_raised_horizontal_contorsion_with_variable_metric_and_density_has_its_true_center_value_and_entire_first_differential_equal_to_the_normal_euclidean_expression_without_equality_in_a_neighborhood U OU h hs sy po (π z) (maps z hz) one flat X c dX dc i j k
  have n0:B (π z)=horizontalContorsionSlot (X (π z)) (c (π z)) i j k:=n.1
  obtain ⟨L,dB,dcross⟩:=n.2
  have dΓ:=((dg i j k).hasFDerivAt.comp z (dπ z hz).hasFDerivAt)
  have first:=dΓ.add (dB.comp z (dπ z hz).hasFDerivAt)
  have other:=dΓ.add (dcross.comp z (dπ z hz).hasFDerivAt)
  have self:=first.congr_of_eventuallyEq germ
  exact ⟨germ.self_of_nhds.trans (congrArg (fun a:ℝ=>Γ (π z)+a) n0),self.differentiableAt,self.fderiv.trans other.fderiv.symm⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_first_differential_and_value_of_the_actual_projected_connection_in_a_genuine_normal_nonlinear_quotient_chart_come_from_the_same_horizontal_Einstein_Maxwell_room
