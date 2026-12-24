import TOD6_HORIZON_GENERATOR_ACTUAL_CHART_IVP_SMOOTH_R2
import TOD6_HORIZON_ACTUAL_LOCAL_OBSERVER_PHASE_METRIC_READ
import TOD6_HORIZON_ACTUAL_AUX_METRIC_REGULAR_AT_EDGE
import GEODESIC_ACTUAL_NORMAL_BOX

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Every actual physical event where the chosen observer is timelike
has the true normal-exponential and auxiliary-metric rooms needed by
the compact cutoff argument. The observer need not be timelike on
the entire ambient manifold. -/
theorem ClassificationInput.actualS1_original_event_has_normal_room_for_same_local_observer
    (H : ClassificationInput (M:=M) (S:=S)) (V : (p : M)→TVec p) (p : M)
    (VS : ∀ j y,y∈(extChartAt STModel j).target→ContDiffAt ℝ ∞ (writtenTime V j) y)
    (T : H.g p (V p) (V p)<0) :
    let G := coordTensor H.g p
    let z := extChartAt STModel p p
    ∃ O : Set SpaceTimeModel,IsOpen O ∧ z∈O ∧
      O⊆(extChartAt STModel p).target ∧
      (∃ A : ActualChartIVP G O z,Nonempty (ActualNormalBox A)) ∧
      ChartCone G O (writtenTime H.timeDirection p) ∧ ChartCone G O (writtenTime V p) ∧
      ContinuousOn (H.originalAuxiliaryNullMetric V p) O ∧
      (∀ y∈O,∀ u : SpaceTimeModel,u≠0→0<H.originalAuxiliaryNullMetric V p y u u) := by
  intro G z
  let e := extChartAt STModel p
  let a := chartB G
  let W := writtenTime V p
  let f := fun y=>a y (W y) (W y)
  have zT : z∈e.target := e.map_source (mem_extChartAt_source p)
  have read (y : SpaceTimeModel) (Y : y∈e.target) :
      f y=H.g (e.symm y) (V (e.symm y)) (V (e.symm y)) := by
    have P := physicalPairing_inverse_chart H.g p y Y (V (e.symm y)) (V (e.symm y))
    exact (chartB_physical H.g p y _ _).trans P
  have fz : f z<0 := by
    rw [read z zT,e.left_inv (mem_extChartAt_source p)]
    exact T
  have gC : ContinuousAt a z :=
    ((actualChartB_smooth H.g H.g_smooth p).contDiffAt ((isOpen_extChartAt_target p).mem_nhds zT)).continuousAt
  have wC : ContinuousAt W z := (VS p z zT).continuousAt
  have fC : ContinuousAt f z := (gC.clm_apply wC).clm_apply wC
  have near : {y | y∈e.target ∧ f y<0}∈𝓝 z :=
    (show ∀ᶠ y in 𝓝 z,y∈e.target from (isOpen_extChartAt_target p).mem_nhds zT).and
      (fC.eventually (Iio_mem_nhds fz))
  obtain ⟨r,r0,R⟩ := Metric.mem_nhds_iff.mp near
  let O := ball z r
  have Oo : IsOpen O := isOpen_ball
  have Z : z∈O := mem_ball_self r0
  have sub : O⊆e.target := fun y Y=>(R Y).1
  have Otime (y : SpaceTimeModel) (Y : y∈O) :
      H.g (e.symm y) (V (e.symm y)) (V (e.symm y))<0 := by
    rw [←read y (sub Y)]
    exact (R Y).2
  have hW : ContinuousOn W O := fun y Y=>(VS p y (sub Y)).continuousAt.continuousWithinAt
  have hCV := actual_chart_cone_with_local_observer H.g H.g_smooth H.lorentz V p sub hW Otime
  have auxC : ContinuousOn (H.originalAuxiliaryNullMetric V p) O := by
    intro y Y
    have Z := H.original_auxiliary_metric_smooth_at_actual_observer_point V VS (Otime y Y) p (e.map_target (sub Y))
    rw [e.right_inv (sub Y)] at Z
    exact Z.continuousAt.continuousWithinAt
  obtain ⟨A,_⟩ := actualChartIVP_exists_smooth H.g H.g_smooth H.lorentz p O Oo sub z Z
  exact ⟨O,Oo,Z,sub,⟨A,A.normalBox_exists⟩,
    actualChartCone H.g H.g_smooth H.lorentz H.timeDirection H.direction_continuous H.timelike_direction p sub,
    hCV,auxC,fun y Y u U=>horizon_auxiliary_observer_form_pos hCV Y u U⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_original_event_has_normal_room_for_same_local_observer
