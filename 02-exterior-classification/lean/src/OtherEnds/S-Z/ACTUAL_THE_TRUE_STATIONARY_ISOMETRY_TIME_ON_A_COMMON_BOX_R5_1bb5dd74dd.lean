import TOD6_OTHER_END_ACTUAL_AT_EVERY_ACTUAL_ORDINARY_HORIZON_EVENT_THE_SAME_NATIVE_NULL_FOLIATION_ROOM_HAS_BOTH_PHYSICAL_CHART_INVERSES_AND_READS_ITS_OWN_TWO_ANGULAR_LABELS_ON_ALL_REAL_NULL_ARCS_R4
import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_TWO_GENERATOR_LABELS_OF_ANY_SECOND_ORDINARY_HORIZON_ROOM_FACTOR_THROUGH_THE_SOURCE_SCREEN_ON_A_FULL_COMMON_BOX_WITHOUT_AN_ASSUMED_TRANSITION_ORBIT_SPACE_R3
import TOD6_OTHER_END_ACTUAL_EVERY_ORIGINAL_STATIONARY_ISOMETRY_PRESERVES_THE_GENERATOR_LABEL_EQUIVALENCE_OF_TRUE_HORIZON_ARCS_IN_A_TARGET_ORDINARY_ROOM_WITHOUT_AN_ASSUMED_ANGULAR_ACTION_R5
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

def OriginalActualOrdinaryNullLeafRoom.stationaryScreenTransition
    {H:ClassificationInput (M:=M) (S:=S)} {p q:M}
    (A:OriginalActualOrdinaryNullLeafRoom H p) (B:OriginalActualOrdinaryNullLeafRoom H q) (s:ℝ) (b:ℝ×ℝ):ℝ×ℝ :=
  (B.read (H.flow.eval s (A.toPhysical (0,(b,0))))).2.1

theorem OriginalActualOrdinaryNullLeafRoom.each_true_stationary_translation_between_two_native_generator_charts_descends_to_its_own_C2_two_dimensional_label_change_independent_of_the_source_clock
    {H:ClassificationInput (M:=M) (S:=S)} {p q:M}
    (A:OriginalActualOrdinaryNullLeafRoom H p) (B:OriginalActualOrdinaryNullLeafRoom H q) (s:ℝ) (atCenter:H.flow.eval s p=q):
    B.read q=0 ∧ (A.stationaryScreenTransition B s) 0=0 ∧ ContDiffAt ℝ (1+1) (A.stationaryScreenTransition B s) 0 ∧
      ∃r>0,∀u∈ball (0:ℝ×ℝ) r,∀t∈Ioo (-r) r,
        (B.read (H.flow.eval s (A.toPhysical (t,(u,0))))).2.1=A.stationaryScreenTransition B s u:=by
  let π:OriginalGeneratorTubeParameters→L[ℝ](ℝ×ℝ):=(ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let I:=fun y:ℝ×ℝ=>(show OriginalGeneratorTubeParameters from (0,(y,0)))
  have I0:I 0=0:=rfl
  have i2:ContDiffAt ℝ (1+1) I 0:=contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const)
  have center:A.toPhysical (I 0)=p:=I0.symm ▸ A.to_zero
  have conn:H.flow.eval s (A.toPhysical (I 0))=q:=center.symm ▸ atCenter
  have A2:ContMDiffAt 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel (1+1) A.toPhysical (I 0):=I0.symm ▸ A.to_regular
  have flow2:ContMDiffAt STModel STModel (1+1) (H.flow.eval s) (A.toPhysical (I 0)):=(H.metric_stationary s).1.contMDiffAt.of_le (by simp)
  have B2:ContMDiffAt STModel 𝓘(ℝ,OriginalGeneratorTubeParameters) (1+1) B.read (H.flow.eval s (A.toPhysical (I 0))):=conn.symm ▸ B.read_regular
  have iM:ContMDiffAt 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,OriginalGeneratorTubeParameters) (1+1) I 0:=contMDiffAt_iff_contDiffAt.mpr i2
  have cA:ContMDiffAt 𝓘(ℝ,ℝ×ℝ) STModel (1+1) (A.toPhysical ∘ I) 0:=A2.comp 0 iM
  have cF:ContMDiffAt STModel STModel (1+1) (H.flow.eval s) ((A.toPhysical ∘ I) 0):=flow2
  have cS:ContMDiffAt 𝓘(ℝ,ℝ×ℝ) STModel (1+1) (H.flow.eval s ∘ (A.toPhysical ∘ I)) 0:=cF.comp 0 cA
  have cB:ContMDiffAt STModel 𝓘(ℝ,OriginalGeneratorTubeParameters) (1+1) B.read ((H.flow.eval s ∘ (A.toPhysical ∘ I)) 0):=B2
  have sm:ContMDiffAt 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,OriginalGeneratorTubeParameters) (1+1) (B.read ∘ H.flow.eval s ∘ A.toPhysical ∘ I) 0:=
    cB.comp 0 cS
  have zero:A.stationaryScreenTransition B s 0=0:=by
    change (B.read (H.flow.eval s (A.toPhysical (I 0)))).2.1=0
    rw [conn,B.read_center]
    rfl
  refine ⟨B.read_center,zero,π.contDiff.contDiffAt.comp 0 (contMDiffAt_iff_contDiffAt.mp sm),?_⟩
  let ins:=fun b:ℝ×(ℝ×ℝ)=>(show OriginalGeneratorTubeParameters from (b.1,(b.2,0)))
  let F:=fun b:ℝ×(ℝ×ℝ)=>H.flow.eval s (A.toPhysical (ins b))
  have ins0:ins 0=0:=rfl
  have ic:Continuous ins:=continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
  have fo:F 0=q:=by change H.flow.eval s (A.toPhysical (ins 0))=q;rw [ins0,A.to_zero,atCenter]
  have fc:ContinuousAt F 0:=(H.metric_stationary s).1.continuous.continuousAt.comp
    ((show ContinuousAt A.toPhysical (ins 0) from ins0.symm ▸ A.to_regular.continuousAt).comp ic.continuousAt)
  have view:∀ᶠ b in 𝓝 (0:ℝ×(ℝ×ℝ)),F b∈B.domain:=fc.eventually (B.open_domain.mem_nhds (fo.symm ▸ B.center_mem))
  have fi:Tendsto ins (𝓝 0) (𝓝 0):=ins0 ▸ ic.continuousAt.tendsto
  apply H.the_label_of_a_second_ordinary_room_reads_only_the_two_source_screen_coordinates_on_its_full_true_null_foliation_box F (fun x=>(B.read x).2.1) B.domain _ B.angular_constant
  filter_upwards [fi.eventually A.native_face,view] with b he hb
  let c:=fun t:ℝ=>A.toPhysical (t,(b.2,0))
  have source:MDifferentiableAt RModel STModel c b.1 ∧ velocity c b.1≠0 ∧ H.g (c b.1) (velocity c b.1) (velocity c b.1)=0:=he.2.2 rfl
  have md:MDifferentiableAt STModel STModel (H.flow.eval s) (c b.1):=(H.metric_stationary s).1.contMDiffAt.mdifferentiableAt (by simp)
  have v:velocity (H.flow.eval s ∘ c) b.1=mfderiv STModel STModel (H.flow.eval s) (c b.1) (velocity c b.1):=by
    unfold velocity;rw [mfderiv_comp b.1 md source.1];rfl
  refine ⟨hb,H.actual_Hplus_closed_stationary s (he.2.1.mpr rfl),md.comp b.1 source.1,?_⟩
  change H.g (H.flow.eval s (c b.1)) (velocity (H.flow.eval s ∘ c) b.1) (velocity (H.flow.eval s ∘ c) b.1)=0
  rw [v]
  exact ((H.metric_stationary s).2 (c b.1) (velocity c b.1) (velocity c b.1)).symm.trans source.2.2
end
end EMClassification
#print axioms EMClassification.OriginalActualOrdinaryNullLeafRoom.each_true_stationary_translation_between_two_native_generator_charts_descends_to_its_own_C2_two_dimensional_label_change_independent_of_the_source_clock
