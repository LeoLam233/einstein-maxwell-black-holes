import TOD6_OTHER_END_ACTUAL_THE_REAL_OBSERVER_NORMALIZED_SPACETIME_ORBIT_AND_TWO_ACTUAL_SCREEN_VECTORS_FOLLOW_ONE_SMOOTH_NATIVE_TANGENT_FRAME_EQUATION_READING_KAPPA_FROM_THE_SAME_PHYSICAL_DUAL
import TOD6_HORIZON_ACTUAL_GENUINE_PHASE_LOCAL_CONTINUITY_R2
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Project the three actual marked tangent vectors separately. In the
genuine phase topology each read is continuous, and equality of their
physical bases lets us use a single original chart. -/
theorem ClassificationInput.other_end_actual_native_compact_marked_state_is_read_continuously_with_its_true_positive_screen_clock
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} [TopologicalSpace P]
    (v U W:P→OriginalHorizonPhase M) (cv:Continuous v) (cu:Continuous U) (cw:Continuous W)
    (a:P→ℝ) (ha:Continuous a) (hu:∀ t:P,(U t).raw.1=(v t).raw.1) (hw:∀ t:P,(W t).raw.1=(v t).raw.1)
    (x:P) (p:M) (hp:(v x).raw.1∈(extChartAt STModel p).source) :
    let b:=fun t:P => (v t).raw.1
    ContinuousAt (fun t:P => (((extChartAt STModel p) (b t),chartForward p (b t) (a t • (v t).raw.2)),
      (chartForward p (b t) (U t).raw.2,chartForward p (b t) (W t).raw.2))) x := by
  let b:=fun t:P => (v t).raw.1
  have hV:ContinuousAt (fun t:P => phaseIn p (v t).raw) x:=
    (H.original_horizon_phase_chart_read_continuousAt p (v x) hp).comp (f:=v) cv.continuousAt
  have hU:ContinuousAt (fun t:P => phaseIn p (U t).raw) x:=
    (H.original_horizon_phase_chart_read_continuousAt p (U x) (by rw [hu x];exact hp)).comp (f:=U) cu.continuousAt
  have hW:ContinuousAt (fun t:P => phaseIn p (W t).raw) x:=
    (H.original_horizon_phase_chart_read_continuousAt p (W x) (by rw [hw x];exact hp)).comp (f:=W) cw.continuousAt
  have hL:ContinuousAt (fun t:P => chartForward p (b t) (a t • (v t).raw.2)) x:=by
    apply (ha.continuousAt.smul hV.snd).congr_of_eventuallyEq
    exact Eventually.of_forall (fun t:P => (chartForward p (b t)).map_smul (a t) (v t).raw.2)
  have h₁:ContinuousAt (fun t:P => chartForward p (b t) (U t).raw.2) x:=by
    apply hU.snd.congr_of_eventuallyEq
    filter_upwards [] with t
    exact congrArg (fun q:M => chartForward p q ((U t).raw.2)) (hu t).symm
  have h₂:ContinuousAt (fun t:P => chartForward p (b t) (W t).raw.2) x:=by
    apply hW.snd.congr_of_eventuallyEq
    filter_upwards [] with t
    exact congrArg (fun q:M => chartForward p q ((W t).raw.2)) (hw t).symm
  exact (hV.fst.prodMk hL).prodMk (h₁.prodMk h₂)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_native_compact_marked_state_is_read_continuously_with_its_true_positive_screen_clock
