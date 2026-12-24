import TOD2_FORWARD_KN_ACTUAL_EVERY_ORIGINAL_MARKED_BIFURCATING_HORIZON_CORNER_PRODUCES_ITS_SMOOTH_AMBIENT_REPRESENTATIVES_OF_THE_THREE_ACTUAL_ERNST_POTENTIALS_ON_THE_SAME_PHYSICAL_EXTERIOR_SIDE_M103
import TOD2_FORWARD_KN_ACTUAL_THE_SAME_FINITE_FACE_EXTENSIONS_OF_THE_TRUE_TWO_CHARGE_POTENTIALS_AND_TWIST_PAY_A_UNIFORM_NONZERO_ERNST_DENOMINATOR_AND_SMOOTH_PHASED_CHARGE_COEFFICIENTS_M102
import integration_tod3.StationaryActualGenericChartMetric
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4300000
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
local notation "E" => SpaceTimeModel

theorem kn_actual_the_original_stationary_square_is_smooth_in_the_whole_ambient_chart_of_every_event_including_horizon_points_without_extending_a_stationary_clock_or_choosing_an_orientation
    (H:ClassificationInput (M:=M) (S:=S)) (p:M):
    let χ:=extChartAt STModel p
    let f:=fun z:E=>H.g (χ.symm z) (H.T (χ.symm z)) (H.T (χ.symm z))
    ContDiffOn ℝ ∞ f χ.target:=by
  intro χ f z hz
  let V:=writtenGenerator H.flow p
  let G:=coordTensor H.g p
  have O:IsOpen χ.target:=isOpen_extChartAt_target p
  have vs:ContDiffAt ℝ ∞ V z:=by
    have reg:=H.norm_original_written_flow_smooth p hz
    have base:ContDiffAt ℝ ∞ (fun y:E=>((0:ℝ),y)) z:=contDiffAt_const.prodMk contDiffAt_id
    exact ((reg.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const).comp z base
  have gs:ContDiffAt ℝ ∞ (chartB G) z:=((StationaryRicci.actual_chartMetricCLM_smooth G χ.target
    (actualWrittenMetric_coefficient_contDiffOn H.g H.g_smooth p)) z hz).contDiffAt (O.mem_nhds hz)
  have wf:ContDiffAt ℝ ∞ (fun y=>chartB G y (V y) (V y)) z:=(gs.clm_apply vs).clm_apply vs
  apply ContDiffAt.contDiffWithinAt
  apply wf.congr_of_eventuallyEq
  filter_upwards [O.mem_nhds hz] with y hy
  change H.g (χ.symm y) (H.T (χ.symm y)) (H.T (χ.symm y))=chartB G y (V y) (V y)
  rw [chartB_physical,show V y=mfderiv STModel 𝓘(ℝ,E) χ (χ.symm y) (H.T (χ.symm y)) from writtenGenerator_eq_actual H p y hy,physicalTangent_chart_right_inverse p y hy]

variable [MeasurableSpace M] [BorelSpace M]

theorem kn_actual_a_genuine_selected_bifurcation_chamber_returns_smooth_representatives_of_its_own_actual_projective_denominator_phased_charge_quotient_and_inverse_Gauss_mass_agreeing_on_its_single_physical_side
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (A:RestActualOriginalPhysicalEndReceipt H τ)
    {p:M} (D:H.OriginalOneSideCornerJetBox p) (sq:0≤H.g p (H.T p) (H.T p)) (c:ℂ):
    let χ:=extChartAt STModel p
    let α:=A.a⁻¹
    let f:=fun z:E=> -(α^2*H.g (χ.symm z) (H.T (χ.symm z)) (H.T (χ.symm z)))
    ∃(side:Set M) (V:Set E) (U Q:E→ℂ),IsOpen side ∧ p∈closure side ∧ side⊆H.outside ∧
      (∀ᶠ q in 𝓝 p,q∈side ↔ D.lip ((D.sameBoxOriginalWrittenToPhysical.symm q).1.1:SpaceModel)<
        (D.sameBoxOriginalWrittenToPhysical.symm q).1.2 ∧ q∈H.outside) ∧
      IsOpen V ∧ χ p∈V ∧ V⊆χ.target ∧ (∀z∈V,1/4<(U z).re ∧ (1/2:ℝ)<1-f z) ∧
      ContDiffOn ℝ ∞ U V ∧ ContDiffOn ℝ ∞ Q V ∧ ContDiffOn ℝ ∞ (fun z=>Q z/U z) V ∧
      ContDiffOn ℝ ∞ (fun z=>2*Complex.normSq (U z)/(1-f z)) V ∧
      ∀z∈V∩χ.symm ⁻¹' side,U z=(1-knActualRawPhysicalMarkedErnst H A (χ.symm z))/2 ∧
        Q z=c*knActualOriginalCoulombPotentialAt H A (χ.symm z):=by
  intro χ α f
  obtain ⟨side,W,ε,e,b,t,os,ps,hs,tag,ow,pw,cw,_,es,bs,ts,de,db,dt,_⟩:=
    kn_actual_every_one_sided_physical_corner_of_the_same_original_ADM_data_has_its_own_three_ambient_smooth_face_potentials_and_one_unchanged_spacetime_Hodge_sign_on_the_specified_true_exterior_germ H A D
  have fs:ContDiffOn ℝ ∞ f W:=(contDiffOn_const.mul ((kn_actual_the_original_stationary_square_is_smooth_in_the_whole_ambient_chart_of_every_event_including_horizon_points_without_extending_a_stationary_clock_or_choosing_an_orientation H p).mono cw)).neg
  have f0:f (χ p)≤0:=by
    change -(α^2*H.g (χ.symm (χ p)) (H.T (χ.symm (χ p))) (H.T (χ.symm (χ p))))≤0
    rw [χ.left_inv (mem_extChartAt_source p)]
    exact neg_nonpos.mpr (mul_nonneg (sq_nonneg α) sq)
  obtain ⟨V,vo,pv,sub,bd,us,qs,rr,mm⟩:=kn_actual_a_single_original_potential_extension_gives_both_uniform_projective_denominators_and_the_same_smooth_phased_charge_and_mass_reciprocal_without_any_data_on_the_opposite_side W (χ p) ow pw α c f e b t fs es bs ts f0
  refine ⟨side,V,_,_,os,ps,hs,tag,vo,pv,sub.trans cw,fun z hz=>⟨(bd z hz).2.1,(bd z hz).1⟩,us,qs,rr,mm,?_⟩
  intro z hz
  have hW:z∈W∩χ.symm ⁻¹' side:=⟨sub hz.1,hz.2⟩
  change knActualSmoothFiniteFaceUntransformedU α (f z) (e z) (b z) (t z)=_ ∧ c*knActualSmoothFiniteFaceCharge α (e z) (b z)=_
  rw [de hW,db hW,dt hW]
  have h:=kn_actual_the_two_face_polynomials_agree_coefficient_by_coefficient_with_the_original_physical_ADM_Ernst_denominator_and_Coulomb_potential_using_the_true_clock_square_and_not_a_second_choice_of_mass H A (χ.symm z)
  exact ⟨h.1,congrArg (fun v:ℂ=>c*v) h.2⟩
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_a_genuine_selected_bifurcation_chamber_returns_smooth_representatives_of_its_own_actual_projective_denominator_phased_charge_quotient_and_inverse_Gauss_mass_agreeing_on_its_single_physical_side
