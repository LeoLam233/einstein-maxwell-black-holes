import TOD2_FORWARD_KN_ACTUAL_A_GENUINE_FINITE_ORIGINAL_HORIZON_CHAMBER_GENERATES_ONE_FIXED_HODGE_LABEL_AND_ALL_THREE_REAL_ERNST_POTENTIAL_EXTENSIONS_WITHOUT_FACE_VALUES_M101
import TOD2_FORWARD_KN_ACTUAL_EACH_SELECTED_ORIGINAL_BIFURCATING_CORNER_BOX_SUPPLIES_TWO_SMOOTH_DEFINING_HEIGHTS_AND_ONE_GENUINE_INWARD_SPACETIME_VEC_HBAA42B3B27_M98
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3700000
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]
local notation "E" => SpaceTimeModel

theorem kn_actual_every_one_sided_physical_corner_of_the_same_original_ADM_data_has_its_own_three_ambient_smooth_face_potentials_and_one_unchanged_spacetime_Hodge_sign_on_the_specified_true_exterior_germ
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (A:RestActualOriginalPhysicalEndReceipt H τ)
    {p:M} (D:H.OriginalOneSideCornerJetBox p):
    let χ:=extChartAt STModel p
    ∃(side:Set M) (W:Set E) (ε:ℝ) (u b t:E→ℝ),IsOpen side ∧ p∈closure side ∧ side⊆H.outside ∧
      (∀ᶠ q in 𝓝 p,q∈side ↔ D.lip ((D.sameBoxOriginalWrittenToPhysical.symm q).1.1:SpaceModel)<
        (D.sameBoxOriginalWrittenToPhysical.symm q).1.2 ∧ q∈H.outside) ∧
      IsOpen W ∧ χ p∈W ∧ W⊆χ.target ∧ (ε=1 ∨ ε= -1) ∧
      ContDiffOn ℝ ∞ u W ∧ ContDiffOn ℝ ∞ b W ∧ ContDiffOn ℝ ∞ t W ∧
      Set.EqOn u (A.electric ∘ χ.symm) (W∩χ.symm ⁻¹' side) ∧
      Set.EqOn b (A.magnetic ∘ χ.symm) (W∩χ.symm ⁻¹' side) ∧
      Set.EqOn t (A.twist ∘ χ.symm) (W∩χ.symm ⁻¹' side) ∧
      ∀z∈W∩χ.symm ⁻¹' side,A.orientation.sign p z=ε:=by
  intro χ
  obtain ⟨side,U,f,g,v,os,ps,sub,tag,oU,pu,chart,fp,gp,fr,gr,fv,gv,read⟩:=
    D.kn_actual_the_same_selected_finite_corner_owns_a_single_fixed_inward_direction_for_its_two_genuine_signed_original_horizon_heights_smooth_on_one_full_spacetime_neighborhood
  let q:=χ p
  have qc:q∈χ.target:=chart pu
  have back:χ.symm q=p:=χ.left_inv (mem_extChartAt_source p)
  have ci:ContinuousAt χ.symm q:=(continuousOn_extChartAt_symm p).continuousAt ((isOpen_extChartAt_target p).mem_nhds qc)
  have pull:∀ᶠ z in 𝓝 q,(χ.symm z∈side ↔ 0<f (χ (χ.symm z)) ∧ 0<g (χ (χ.symm z))):=ci.eventually (by simpa only [back] using read)
  have hood:{z:E|z∈U ∧ (χ.symm z∈side ↔ 0<f z ∧ 0<g z)}∈𝓝 q:=by
    filter_upwards [oU.mem_nhds pu,pull] with z hz h
    exact ⟨hz,by simpa only [χ.right_inv (chart hz)] using h⟩
  obtain ⟨N,small,oN,qn⟩:=mem_nhds_iff.mp hood
  have toU:N⊆U:=fun z hz=>(small hz).1
  let a:Fin 2→E→ℝ:=fun i=>if i=0 then f else g
  have sm(i:Fin 2):ContDiffOn ℝ ∞ (a i) N:=by
    fin_cases i
    · exact (show ContDiffOn ℝ ∞ f N from fr.mono toU)
    · exact (show ContDiffOn ℝ ∞ g N from gr.mono toU)
  have az(i:Fin 2):a i q=0:=by
    fin_cases i
    · simpa [a,q,χ] using fp
    · simpa [a,q,χ] using gp
  have pos(i:Fin 2):0<fderiv ℝ (a i) q v:=by
    fin_cases i
    · simpa [a,q,χ] using fv
    · simpa [a,q,χ] using gv
  let V:Set E:={z|z∈N ∧ ∀i,0<a i z}
  have equiv(z:E) (hz:z∈N):χ.symm z∈side ↔ ∀i,0<a i z:=by
    rw [(small hz).2]
    constructor
    · rintro ⟨h,k⟩ i
      fin_cases i
      · simpa [a] using h
      · simpa [a] using k
    · intro h
      exact ⟨by simpa [a] using h 0,by simpa [a] using h 1⟩
  obtain ⟨ε,W,u,b,t,ep,ow,qw,wn,su,sb,st,ue,be,te,se⟩:=
    kn_actual_one_original_marked_horizon_chamber_has_its_own_single_true_Hodge_label_and_ambient_smooth_electric_magnetic_and_corrected_twist_representatives_with_matching_germs_and_without_any_input_face_potentials H A p N oN (toU.trans chart) v qn a sm az pos (fun z hz=>sub ((equiv z hz.1).mpr hz.2))
  have take:W∩χ.symm ⁻¹' side⊆W∩V:=fun z hz=>⟨hz.1,wn hz.1,(equiv z (wn hz.1)).mp hz.2⟩
  exact ⟨side,W,ε,u,b,t,os,ps,sub,tag,ow,qw,wn.trans (toU.trans chart),ep,su,sb,st,
    ue.mono take,be.mono take,te.mono take,fun z hz=>se z (take hz)⟩
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_every_one_sided_physical_corner_of_the_same_original_ADM_data_has_its_own_three_ambient_smooth_face_potentials_and_one_unchanged_spacetime_Hodge_sign_on_the_specified_true_exterior_germ
