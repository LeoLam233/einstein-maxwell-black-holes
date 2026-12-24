import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_SPACETIME_OWNS_SMOOTH_FIXED_SIGN_MAXWELL_AND_KOMAR_COVECTORS_AND_IDENTIFIES_THE_TRUE_ERNST_PRIMITIVE_DERIVATIVES_ON_ITS_OWN_SIDE_M100
import TOD2_FORWARD_KN_ACTUAL_THE_TWO_TRUE_MAXWELL_POTENTIALS_AND_THE_CORRECTED_ORIGINAL_GRAVITATIONAL_TWIST_EXTEND_FROM_THE_SAME_ORIENTED_FINITE_HORIZON_CHAMBER_WITHOUT_THREE_ASSUMED_BOUNDARY_TRACES_M100
import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_SPACETIME_HODGE_ORIENTATION_HAS_ONE_GENUINE_FIXED_SIGN_ON_THE_SELECTED_CORNER_SIDE_NEAR_ITS_FACE_BY_FOLLOW_HADE408B2EE_M101
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 RestHarmonic
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
local notation "E" => SpaceTimeModel

theorem kn_actual_one_original_marked_horizon_chamber_has_its_own_single_true_Hodge_label_and_ambient_smooth_electric_magnetic_and_corrected_twist_representatives_with_matching_germs_and_without_any_input_face_potentials
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ) (p:M)
    {m:ℕ} (U:Set E) (oU:IsOpen U) (intoChart:U⊆(extChartAt STModel p).target)
    (v:E) (hp:(extChartAt STModel p) p∈U) (a:Fin m→E→ℝ)
    (sm:∀i,ContDiffOn ℝ ∞ (a i) U) (az:∀i,a i ((extChartAt STModel p) p)=0)
    (into:∀i,0<fderiv ℝ (a i) ((extChartAt STModel p) p) v):
    let χ:=extChartAt STModel p
    let V: Set E:={x|x∈U ∧ ∀i,0<a i x}
    (∀x∈V,χ.symm x∈H.outside)→
    ∃(ε:ℝ) (W:Set E) (u b t:E→ℝ), (ε=1 ∨ ε= -1) ∧ IsOpen W ∧ χ p∈W ∧ W⊆U ∧
      ContDiffOn ℝ ∞ u W ∧ ContDiffOn ℝ ∞ b W ∧ ContDiffOn ℝ ∞ t W ∧
      Set.EqOn u (D.electric ∘ χ.symm) (W∩V) ∧ Set.EqOn b (D.magnetic ∘ χ.symm) (W∩V) ∧
      Set.EqOn t (D.twist ∘ χ.symm) (W∩V) ∧ ∀z∈W∩V,D.orientation.sign p z=ε:=by
  intro χ V register
  let q:=χ p
  obtain ⟨oV,W,w,ow,wq,far,_,side⟩:=
    kn_actual_finitely_many_true_smooth_defining_heights_with_one_strictly_inward_direction_produce_an_open_neighborhood_of_their_common_event_and_a_single_fixed_inward_translation_for_all_points_of_the_same_chamber U oU q v hp a sm az into
  let s:=D.orientation.sign p
  have cs:ContinuousOn s V:=(D.orientation.continuous p).mono (fun z hz=>⟨intoChart hz.1,register z hz⟩)
  have unit(z:E) (hz:z∈V):s z=1 ∨ s z= -1:=D.orientation.sign_unit p z (intoChart hz.1) (register z hz)
  let ε:=s (q+w)
  obtain ⟨eps,near⟩:=kn_actual_a_true_unit_orientation_on_the_original_side_has_a_single_face_sign_on_a_full_selected_collar_via_one_interior_comparison_value_without_assigning_a_sign_to_the_other_spacetime_germs V W oV q w s (far q wq) cs unit side
  have hood:{z:E|z∈U ∧ z∈W ∧ (z∈W∩V→s z=ε)}∈𝓝 q:=by
    filter_upwards [oU.mem_nhds hp,ow.mem_nhds wq,near] with z u w s
    exact ⟨u,w,s⟩
  obtain ⟨U',sub,op,q'⟩:=mem_nhds_iff.mp hood
  let V':Set E:={z|z∈U' ∧ ∀i,0<a i z}
  have inc:U'⊆U:=fun z hz=>(sub hz).1
  have thin:V'⊆V:=fun z hz=>⟨inc hz.1,hz.2⟩
  have un(z:E) (hz:z∈V'):s z=ε:=(sub hz.1).2.2 ⟨(sub hz.1).2.1,thin hz⟩
  have raw:=kn_actual_a_single_original_physical_ADM_receipt_on_a_native_ambient_chart_identifies_its_three_true_primitive_differentials_with_explicit_smooth_fixed_sign_Maxwell_and_Komar_rows_on_every_event_of_the_registered_original_side H D p ε
  let T:=writtenGenerator H.flow p
  let G:=coordTensor H.g p
  let F:=coordTensor H.F p
  let K:=actualExteriorOne (fun y=>H.g y (H.T y))
  let E₀:=fun z:E=>chartB F z (T z)
  let B₀:=fun z:E=>chartB (writtenFixedHodge G F ε) z (T z)
  let Ω₀:=fun z:E=>chartB (writtenFixedHodge G (coordTensor K p) ε) z (T z)
  have rr(z:E) (hz:z∈V'):=raw.2.2.2 z (intoChart (inc hz.1)) (register z (thin hz)) (un z hz)
  obtain ⟨W',u,b,t,wo,wq',wc,ur,br,tr,ue,be,te,_⟩:=
    kn_actual_the_original_electric_magnetic_and_corrected_twist_potentials_have_simultaneous_smooth_one_sided_representatives_in_one_true_open_collar_of_the_marked_finite_face_without_prescribing_any_of_their_values_on_the_boundary
      U' op q v q' a (fun i=>(sm i).mono inc) az into E₀ B₀ Ω₀ (raw.1.mono (inc.trans intoChart))
      (raw.2.1.mono (inc.trans intoChart)) (raw.2.2.1.mono (inc.trans intoChart))
      (D.electric ∘ χ.symm) (D.magnetic ∘ χ.symm) (D.twist ∘ χ.symm)
      (fun z hz=>(rr z hz).1) (fun z hz=>(rr z hz).2.1) (fun z hz=>(rr z hz).2.2)
  have take:W'∩V⊆W'∩V':=fun z hz=>⟨hz.1,wc hz.1,hz.2.2⟩
  exact ⟨ε,W',u,b,t,eps,wo,wq',wc.trans inc,ur,br,tr,ue.mono take,be.mono take,te.mono take,
    fun z hz=>un z (take hz).2⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_one_original_marked_horizon_chamber_has_its_own_single_true_Hodge_label_and_ambient_smooth_electric_magnetic_and_corrected_twist_representatives_with_matching_germs_and_without_any_input_face_potentials
