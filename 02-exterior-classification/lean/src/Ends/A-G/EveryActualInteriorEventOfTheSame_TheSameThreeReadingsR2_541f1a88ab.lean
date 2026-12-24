import TOD2_FORWARD_KN_ACTUAL_A_GENUINE_FINITE_ORIGINAL_HORIZON_CHAMBER_GENERATES_ONE_FIXED_HODGE_LABEL_AND_ALL_THREE_REAL_ERNST_POTENTIAL_EXTENSIONS_WITHOUT_FACE_VALUES_M101
import C30RTod5TheSameADMReceiptOwnsTheThreeSmoothSignedPotentialExtensionsFromItsTrueUncorrectedPhysicalRadialRows
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Tod3.Recovery Tod4 Tod3.RestHarmonic
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
/-- At an actual interior event, the genuine chamber statement has no boundary
defining functions. The representatives are the actual ADM primitives near that
event, not arbitrary constants or independently chosen smooth potentials. -/
theorem the_same_registered_original_ernst_primitives_are_smooth_at_every_actual_open_exterior_event
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (p:M) (live:p∈H.outside):
    ContMDiffAt STModel RModel ∞ D.electric p ∧ ContMDiffAt STModel RModel ∞ D.magnetic p ∧
    ContMDiffAt STModel RModel ∞ D.twist p:=by
  let χ:=extChartAt STModel p
  let U:=χ.target ∩ χ.symm ⁻¹' H.outside
  have ss:p∈χ.source:=mem_extChartAt_source p
  have op:IsOpen U:=(continuousOn_extChartAt_symm p).isOpen_inter_preimage
    (isOpen_extChartAt_target p) H.actualOutsideOpen.isOpen
  have h0:χ p∈U:=⟨χ.map_source ss,by change χ.symm (χ p)∈H.outside; rwa [χ.left_inv ss]⟩
  let a:Fin 0→SpaceTimeModel→ℝ:=Fin.elim0
  obtain ⟨sig,W,u,b,t,_,ow,wp,sub,su,sb,st,eu,eb,et,_⟩:=
    kn_actual_one_original_marked_horizon_chamber_has_its_own_single_true_Hodge_label_and_ambient_smooth_electric_magnetic_and_corrected_twist_representatives_with_matching_germs_and_without_any_input_face_potentials
      H D p U op (fun _ h=>h.1) 0 h0 a (fun i=>i.elim0) (fun i=>i.elim0) (fun i=>i.elim0) (fun _ h=>h.1.2)
  have cc:ContMDiffAt STModel STModel ∞ χ p:=contMDiffAt_extChartAt
  have conv (f:M→ℝ) (v:SpaceTimeModel→ℝ) (sv:ContDiffOn ℝ ∞ v W)
      (ev:EqOn v (f∘χ.symm) (W∩{x|x∈U ∧ ∀i,0<a i x})):ContMDiffAt STModel RModel ∞ f p:=by
    have vv:ContMDiffAt STModel RModel ∞ v (χ p):=contMDiffAt_iff_contDiffAt.mpr ((sv _ wp).contDiffAt (ow.mem_nhds wp))
    have near:(v∘χ)=ᶠ[𝓝 p] f:=by
      filter_upwards [cc.continuousAt.preimage_mem_nhds (ow.mem_nhds wp),(isOpen_extChartAt_source p).mem_nhds ss] with x hx hχ
      have ve:=ev (show χ x∈W∩{x|x∈U ∧ ∀i,0<a i x} from ⟨hx,sub hx,fun i=>i.elim0⟩)
      simpa only [Function.comp_apply,χ.left_inv hχ] using ve
    exact (vv.comp p cc).congr_of_eventuallyEq near.symm
  exact ⟨conv _ _ su eu,conv _ _ sb eb,conv _ _ st et⟩

/-- A positive physical material anchor needs no regularity assumptions on
three independent input scalars. Its genuine smooth writing in the original
exterior pays all three at once. -/
theorem every_genuine_smooth_positive_material_anchor_keeps_all_three_actual_ADM_ernst_potentials_smooth
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    {Z:Type*}[NormedAddCommGroup Z][NormedSpace ℝ Z] (J:Z→M) (O:Set Z) (live:MapsTo J O H.outside)
    (js:ContMDiffOn 𝓘(ℝ,Z) STModel ∞ J O):
    ContDiffOn ℝ ∞ (D.electric∘J) O ∧ ContDiffOn ℝ ∞ (D.magnetic∘J) O ∧
      ContDiffOn ℝ ∞ (D.twist∘J) O:=by
  have hh(x:Z)(hx:x∈O):=the_same_registered_original_ernst_primitives_are_smooth_at_every_actual_open_exterior_event H D (J x) (live hx)
  refine ⟨?_,?_,?_⟩
  · intro x hx;exact contMDiffWithinAt_iff_contDiffWithinAt.mp ((hh x hx).1.comp_contMDiffWithinAt x (js x hx))
  · intro x hx;exact contMDiffWithinAt_iff_contDiffWithinAt.mp ((hh x hx).2.1.comp_contMDiffWithinAt x (js x hx))
  · intro x hx;exact contMDiffWithinAt_iff_contDiffWithinAt.mp ((hh x hx).2.2.comp_contMDiffWithinAt x (js x hx))
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_registered_original_ernst_primitives_are_smooth_at_every_actual_open_exterior_event
#print axioms EMClassification.C30RSeatEnds.every_genuine_smooth_positive_material_anchor_keeps_all_three_actual_ADM_ernst_potentials_smooth
