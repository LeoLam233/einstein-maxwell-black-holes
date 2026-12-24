import CHRONOLOGY_ACTUAL_CENTERED_DATA_R3
import TOD6_OTHER_END_ACTUAL_EVERY_ORIGINAL_LAMBDA_LABEL_PROJECTS_TO_THE_TRUE_OLD_CUT_CLOSURE_AND_THE_REAL_DOC_FRONTIER_R2
open Set Filter Function Metric
open scoped Topology Manifold Matrix ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 1450000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]


/-- A single physical timelike observer segment approaches the given
event from both chronology sides with a controlled nonzero parameter.
In particular this works at the ordinary old horizon itself. -/
theorem ClassificationInput.other_end_actual_every_original_event_has_one_local_two_sided_chronological_straight_line
    (H : ClassificationInput (M:=M) (S:=S)) (p:M) :
    ∃ c : ℝ→M, ContinuousAt c 0 ∧ c 0=p ∧
      ∃ r>0, ∀ s∈Ioc (0:ℝ) r, Chronological H.g H.timeDirection (c (-s)) p ∧
        Chronological H.g H.timeDirection p (c s) := by
  let e := extChartAt STModel p
  let o := e p
  obtain ⟨L,η,hη,r,hr,C,hmap,hE,_,_⟩ :=
    chronologyActualCenter_openingData H.g H.g_smooth H.lorentz H.timeDirection H.direction_continuous H.timelike_direction p
  let E := chronologyFixedTimeVector η
  let B := chronologyActualFrameMetric H.g p L o
  let V := chronologyActualFrameDirection H.timeDirection p L o
  let c := fun s:ℝ => chronologyActualFramePoint p L o (s • E)
  have he : p∈e.source := mem_extChartAt_source p
  have hNorm : ‖E‖=1 := chronologyFixedTime_norm_eq η hη
  have hArg : Continuous (fun s:ℝ => o+L.symm (s • E)) := continuous_const.add
    (L.symm.continuous.comp (continuous_id.smul continuous_const))
  have hArg0 : o+L.symm ((0:ℝ) • E)=o := by simp only [zero_smul,map_zero,add_zero]
  have hc : ContinuousAt c 0 :=
    ((continuousOn_extChartAt_symm p).continuousAt ((isOpen_extChartAt_target p).mem_nhds (e.map_source he))).comp_of_eq (hArg.continuousAt (x:=0)) hArg0
  have hc₀ : c 0=p := by change e.symm (o+L.symm ((0:ℝ) • E))=p; rw [hArg0]; exact e.left_inv he
  have hw₀ : chronologyActualFramePoint p L o 0=p := by simpa only [c,zero_smul] using hc₀
  refine ⟨c,hc,hc₀,r,hr,?_⟩
  intro s hs
  let K := closedBall (0:SpaceTimeModel) r
  have h0 : (0:SpaceTimeModel)∈K := mem_closedBall_self hr.le
  have hS : s • E∈K := by
    simpa only [K,Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hs.1,hNorm,mul_one] using hs.2
  have hS' : (-s) • E∈K := by
    rw [neg_smul]
    simpa only [K,Metric.mem_closedBall,dist_zero_right,norm_neg] using hS
  have hCone (z:SpaceTimeModel) (hz:z∈K) :
      B z (s • E) (s • E)<0 ∧ B z (s • E) (V z)<0 :=
    chronologyWrittenCone_positiveScale (B z) (V z) E s hs.1 (hE z hz)
  constructor
  · have h := chronologyActualFrame_chord H.g H.timeDirection p L o K (convex_closedBall ..)
      hmap ((-s) • E) 0 hS' h0 (fun z hz => by simpa only [neg_smul,zero_sub,neg_neg] using hCone z hz)
    rw [hw₀] at h
    exact Relation.TransGen.single h
  · have h := chronologyActualFrame_chord H.g H.timeDirection p L o K (convex_closedBall ..)
      hmap 0 (s • E) h0 hS (fun z hz => by simpa only [sub_zero] using hCone z hz)
    rw [hw₀] at h
    exact Relation.TransGen.single h

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_every_original_event_has_one_local_two_sided_chronological_straight_line
