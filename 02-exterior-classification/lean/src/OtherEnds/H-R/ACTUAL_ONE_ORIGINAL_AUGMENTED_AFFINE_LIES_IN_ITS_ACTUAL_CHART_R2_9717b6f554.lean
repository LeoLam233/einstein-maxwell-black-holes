import TOD6_OTHER_END_ACTUAL_EVERY_TRUE_ADMITTED_AFFINE_SCREEN_IVP_RETURNS_THE_IDENTICAL_ORIGINAL_PHYSICAL_EXPONENTIAL_PHASE_AND_WRITTEN_POSITION_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_TRANSPORT_PHASE_CHARTS_R3
open Set Filter Function MeasureTheory Metric
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 2000000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
theorem other_end_actual_original_augmented_launch_fixes_the_true_affine_position_direction_and_generator
    (p:M) (o:SpaceTimeModel) (L:SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (q:GeodesicState) (K:SpaceTimeModel) (b:M) (v k:TVec b)
    (ht:o+L q.1∈(extChartAt STModel p).target)
    (h:generatorTransportOut p (horizonActualAffinePhase o L q,L K)=((b,v),k)) :
    let e:=extChartAt STModel p
    b∈e.source ∧ q.1=L.symm (e b-o) ∧ q.2=L.symm (chartForward p b v) ∧ K=L.symm (chartForward p b k) := by
  let e:=extChartAt STModel p
  let z:GeneratorTransportState:=(horizonActualAffinePhase o L q,L K)
  have hB : e.symm (o+L q.1)=b := congrArg (fun y:(M×SpaceTimeModel)×SpaceTimeModel => y.1.1) h
  have ha : generatorTransportIn p ((b,v),k)=z := (congrArg (generatorTransportIn p) h).symm.trans
    (generator_transport_in_out p z ht)
  have hQ : e b=o+L q.1 := congrArg (fun y:GeneratorTransportState => y.1.1) ha
  have hV : chartForward p b v=L q.2 := congrArg (fun y:GeneratorTransportState => y.1.2) ha
  have hK : chartForward p b k=L K := congrArg (fun y:GeneratorTransportState => y.2) ha
  refine ⟨hB ▸ e.map_target ht,?_,?_,?_⟩
  · rw [hQ,add_sub_cancel_left,L.symm_apply_apply]
  · rw [hV,L.symm_apply_apply]
  · rw [hK,L.symm_apply_apply]

theorem ClassificationInput.other_end_actual_each_admitted_original_affine_screen_exponential_target_belongs_to_its_true_source
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (o x:SpaceTimeModel) (L:SpaceTimeModel≃L[ℝ]SpaceTimeModel) :
    let e:=extChartAt STModel p
    let G:=nullFluxBoxMetric (coordTensor H.g p) o L
    let O:=(fun w:SpaceTimeModel => o+L w) ⁻¹' e.target
    ∀ A:ActualChartIVP G O x,∀ q∈A.domain,
      H.actualExpBase (phaseOut p (horizonActualAffinePhase o L q))∈e.source := by
  dsimp only
  intro A q hq
  let e:=extChartAt STModel p
  have hP:=(H.other_end_actual_original_exp_is_identically_the_same_affine_ivp_on_its_admitted_domain p o x L A q hq).1
  change (H.actualExpPhase (phaseOut p (horizonActualAffinePhase o L q))).1∈e.source
  rw [hP]
  change e.symm (o+L (A.unitArc q 1).1)∈e.source
  exact e.map_target (A.unitArc_true hq 1 ⟨by norm_num,le_rfl⟩).1

end
end EMClassification
#print axioms EMClassification.other_end_actual_original_augmented_launch_fixes_the_true_affine_position_direction_and_generator
#print axioms EMClassification.ClassificationInput.other_end_actual_each_admitted_original_affine_screen_exponential_target_belongs_to_its_true_source
