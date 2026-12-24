import TOD6_OTHER_END_ACTUAL_CORNER_AMBIENT_SIGNED_EXACT_FUNCTIONS
import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_CENTER_NULL_NORMALS_R2
namespace EMClassification
open Set Filter Function Tod4 Metric
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3900000
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [MeasurableSpace M] [BorelSpace M]
local notation "E" => SpaceTimeModel

theorem ClassificationInput.OriginalOneSideCornerJetBox.kn_actual_the_same_selected_finite_corner_owns_a_single_fixed_inward_direction_for_its_two_genuine_signed_original_horizon_heights_smooth_on_one_full_spacetime_neighborhood
    {H:ClassificationInput (M:=M) (S:=S)} {p:M} (D:H.OriginalOneSideCornerJetBox p):
    let χ:=extChartAt STModel p
    let z:=χ p
    ∃side:Set M,∃W:Set E,∃f g:E→ℝ,∃v:E,IsOpen side ∧ p∈closure side ∧ side⊆H.outside ∧
      (∀ᶠ q in 𝓝 p,q∈side ↔ D.lip ((D.sameBoxOriginalWrittenToPhysical.symm q).1.1:SpaceModel)<
        (D.sameBoxOriginalWrittenToPhysical.symm q).1.2 ∧ q∈H.outside) ∧
      IsOpen W ∧ z∈W ∧ W⊆χ.target ∧ f z=0 ∧ g z=0 ∧
      ContDiffOn ℝ ∞ f W ∧ ContDiffOn ℝ ∞ g W ∧
      0<fderiv ℝ f z v ∧ 0<fderiv ℝ g z v ∧
      (∀ᶠ q in 𝓝 p,q∈side ↔ 0<f (χ q) ∧ 0<g (χ q)):=by
  intro χ z
  obtain ⟨side,f,g,os,cl,sub,tag,ff,gg,fz,gz,_,_,fj,gj,eq⟩:=
    D.actual_corner_same_original_ambient_signed_defining_germ_with_exact_functions
  let L:=fun u:E=>D.frame.symm (u-z)
  let R:=originalCornerVerticalTrueRightInverse D.axis D.unit_axis
  let U:=R ⁻¹' D.room
  let W:=χ.target∩(fun u:E=>(L u).2) ⁻¹' U
  have OU:IsOpen U:=D.room_open.preimage R.continuous
  have LS:ContDiff ℝ ∞ L:=D.frame.symm.contDiff.comp (contDiff_id.sub contDiff_const)
  have OW:IsOpen W:=(isOpen_extChartAt_target p).inter (OU.preimage LS.snd.continuous)
  have zw:z∈W:=by
    refine ⟨χ.map_source (mem_extChartAt_source p),?_⟩
    change R (D.frame.symm (z-z)).2∈D.room
    rw [sub_self,map_zero,Prod.snd_zero,map_zero]
    exact D.room0
  have upper:ContDiffOn ℝ ∞ D.upperSpatialContinuation U:=(D.jp_smooth.comp R.contDiff.contDiffOn (fun _ hx=>hx)).fst
  have lower:ContDiffOn ℝ ∞ D.lowerSpatialContinuation U:=(D.jq_smooth.comp R.contDiff.contDiffOn (fun _ hx=>hx)).fst
  have fs:ContDiffOn ℝ ∞ f W:=(LS.fst.contDiffOn.sub (lower.comp LS.snd.contDiffOn (fun _ hx=>hx.2))).congr (fun u _=>ff u)
  have gs:ContDiffOn ℝ ∞ g W:=((upper.comp LS.snd.contDiffOn (fun _ hx=>hx.2)).sub LS.fst.contDiffOn).congr (fun u _=>gg u)
  let P:=D.upperLipCovector
  let Q:=D.lowerLipCovector
  let T:=D.frame (1,0)
  let e:=D.frame (0,D.axis)
  obtain ⟨pt,qt,gap,_,_⟩:=D.same_box_center_actual_normal_data
  obtain ⟨⟨_,uj⟩,⟨_,lj⟩⟩:=D.same_box_center_continuations_have_original_first_jet
  have FJ:fderiv ℝ f z=Q:=by rw [fj,lj];rfl
  have GJ:fderiv ℝ g z= -P:=by rw [gj,uj];rfl
  let v:=e-((P e+Q e)/2) • T
  have F:0<fderiv ℝ f z v:=by
    rw [FJ];change 0<Q (e-((P e+Q e)/2) • T)
    rw [map_sub,map_smul,show Q T=1 from qt,smul_eq_mul,mul_one]
    linarith only [show P e<Q e from gap]
  have G:0<fderiv ℝ g z v:=by
    rw [GJ];change 0< -P (e-((P e+Q e)/2) • T)
    rw [map_sub,map_smul,show P T=1 from pt,smul_eq_mul,mul_one]
    linarith only [show P e<Q e from gap]
  exact ⟨side,W,f,g,v,os,cl,sub,tag,OW,zw,inter_subset_left,fz,gz,fs,gs,F,G,eq⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.kn_actual_the_same_selected_finite_corner_owns_a_single_fixed_inward_direction_for_its_two_genuine_signed_original_horizon_heights_smooth_on_one_full_spacetime_neighborhood
