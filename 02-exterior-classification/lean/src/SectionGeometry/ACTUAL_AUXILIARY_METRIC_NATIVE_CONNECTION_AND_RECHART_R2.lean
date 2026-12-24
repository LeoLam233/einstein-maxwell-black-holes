import TOD4_S1_ACTUAL_GLOBAL_AUXILIARY_METRIC_TRUE_WRITTEN_ISOMETRY
import TOD4_S1_ACTUAL_SMOOTH_OBSERVER_ORIGINAL_FUTURE_NATIVE_ROOM
import NULL_AREA_STATIONARY_CONNECTION_MAP_R2

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
open EMClassification.Tod3.StationaryRicci
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem ClassificationInput.actualS1_auxiliary_written_metric_is_symmetric
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x)
    (p : M) (x u v : SpaceTimeModel) :
    chartB (H.actualS1AuxiliaryWrittenMetric V p) x u v=
      chartB (H.actualS1AuxiliaryWrittenMetric V p) x v u := by
  simp only [ClassificationInput.actualS1AuxiliaryWrittenMetric,Tod4.actualS1_auxiliary_observer_metric_has_same_physical_pairings,
    horizon_auxiliary_observer_form_apply]
  rw [chartB_symm H.g H.lorentz p x u v]
  ring

theorem ClassificationInput.actualS1_auxiliary_written_metric_has_native_regular_connection
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x) (p : M) (O : Set M)
    (Oo : IsOpen O) (KT : ∀ x∈O,H.g x (V x) (V x)<0)
    (VS : ∀ j y,y∈(extChartAt STModel j).target→ContDiffAt ℝ ∞ (writtenTime V j) y) :
    let e := extChartAt STModel p
    let U := e.target∩e.symm ⁻¹' O
    let G := H.actualS1AuxiliaryWrittenMetric V p
    IsOpen U ∧ (∀ i j,ContDiffOn ℝ ∞ (fun x=>G x i j) U) ∧
    RegularWrittenMetric G U ∧ (∀ x∈U,∀ u≠(0:SpaceTimeModel),0<chartB G x u u) ∧
    ∀ x∈U,MetricConnectionAt G x := by
  intro e U G
  have Uo : IsOpen U := (continuousOn_extChartAt_symm p).isOpen_inter_preimage (isOpen_extChartAt_target p) Oo
  have UT : U⊆e.target := inter_subset_left
  have Vd : ContDiffOn ℝ ∞ (writtenTime V p) U := fun y Y=>(VS p y (UT Y)).contDiffWithinAt
  have native := actual_chart_cone_with_local_observer H.g H.g_smooth H.lorentz V p UT
    Vd.continuousOn (fun x X=>KT (e.symm x) X.2)
  obtain ⟨Gs,pos,det⟩ := Tod4.actualS1_temporal_observer_produces_original_auxiliary_metric native Uo
    ((actualChartB_smooth H.g H.g_smooth p).mono UT) Vd
  have sym (x : SpaceTimeModel) (i j : Ix4) : G x i j=G x j i := by
    rw [←chartB_axes G x i j,←chartB_axes G x j i]
    exact H.actualS1_auxiliary_written_metric_is_symmetric V p x (eAxis i) (eAxis j)
  refine ⟨Uo,Gs,fun x X=>⟨fun i j=>((Gs i j).contDiffAt (Uo.mem_nhds X)).differentiableAt (by simp),
    det x X,H.actualS1_auxiliary_written_metric_is_symmetric V p x⟩,pos,?_⟩
  exact actual_genericChartMetricConnectionAt G U Uo Gs sym det

set_option maxHeartbeats 1350000 in
/-- The original nonlinear chart transition respects the actual
positive auxiliary connection, not just the original Lorentz one.
This is the spray identity needed to glue the smoothing exponential. -/
theorem ClassificationInput.actualS1_same_positive_auxiliary_connection_under_true_rechart
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x) (O : Set M) (Oo : IsOpen O)
    (KT : ∀ x∈O,H.g x (V x) (V x)<0)
    (VS : ∀ j y,y∈(extChartAt STModel j).target→ContDiffAt ℝ ∞ (writtenTime V j) y)
    (p q y : M) (Y : y∈O) (P : y∈(extChartAt STModel p).source) (Q : y∈(extChartAt STModel q).source) :
    ConnectionMap (H.actualS1AuxiliaryWrittenMetric V p) (H.actualS1AuxiliaryWrittenMetric V q)
      (H.rechart p q) (extChartAt STModel p y) := by
  let e := extChartAt STModel p
  let f := extChartAt STModel q
  let G := H.actualS1AuxiliaryWrittenMetric V p
  let F := H.actualS1AuxiliaryWrittenMetric V q
  let φ := H.rechart p q
  let z := e y
  have zU : z∈e.target∩e.symm ⁻¹' O := ⟨e.map_source P,by change e.symm (e y)∈O; rwa [e.left_inv P]⟩
  have fq : φ z=f y := H.rechart_val P q
  have fU : φ z∈f.target∩f.symm ⁻¹' O := by rw [fq]; exact ⟨f.map_source Q,by change f.symm (f y)∈O; rwa [f.left_inv Q]⟩
  obtain ⟨_,_,Gm,_,Gc⟩ := H.actualS1_auxiliary_written_metric_has_native_regular_connection V p O Oo KT VS
  obtain ⟨_,_,Fm,Fpos,Fc⟩ := H.actualS1_auxiliary_written_metric_has_native_regular_connection V q O Oo KT VS
  have hSur : Surjective (fderiv ℝ φ z) := by
    intro w
    exact ⟨chartForward p y (chartBackward q y w),
      (H.rechart_deriv P Q (chartBackward q y w)).trans (chartForward_backward q y Q w)⟩
  have hND : ∀ a b : SpaceTimeModel,(∀ w,chartB F (φ z) w a=chartB F (φ z) w b)→a=b := by
    intro a b E
    by_contra A
    have D := Fpos (φ z) fU (a-b) (sub_ne_zero.mpr A)
    change 0<(chartB F (φ z) (a-b)) (a-b) at D
    rw [map_sub,E (a-b),sub_self] at D
    exact (lt_irrefl 0 D)
  exact writtenIsometry_connection_map (H.actualS1_auxiliary_observer_metric_has_true_written_overlap_isometry V p q y P Q)
    (Gc z zU) (Fc (φ z) fU) (Gm z zU).1 (Gm z zU).2.1 (Fm (φ z) fU).1 (Fm (φ z) fU).2.1
    (Fm (φ z) fU).2.2 hSur hND

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_auxiliary_written_metric_has_native_regular_connection
#print axioms EMClassification.ClassificationInput.actualS1_same_positive_auxiliary_connection_under_true_rechart
