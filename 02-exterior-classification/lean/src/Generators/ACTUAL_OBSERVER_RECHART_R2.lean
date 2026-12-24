import TOD6_HORIZON_GENERATOR_ACTUAL_LOCAL_OBSERVER_SUPPLY
import NULL_AREA_ACTUAL_COMPACT_PARTITION

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

include H in
theorem horizon_generator_constant_observer_rechart_smooth (p q : M)
    (w : SpaceTimeModel) {z : SpaceTimeModel}
    (hz : z ∈ (extChartAt STModel q).target)
    (hp : (extChartAt STModel q).symm z ∈ (extChartAt STModel p).source) :
    ContDiffAt ℝ ∞ (fun y => chartForward q ((extChartAt STModel q).symm y)
      (chartBackward p ((extChartAt STModel q).symm y) w)) z := by
  let ep := extChartAt STModel p
  let eq := extChartAt STModel q
  let v := fun y => (ep (eq.symm y),w)
  have hc := (continuousOn_extChartAt_symm q).continuousAt ((isOpen_extChartAt_target q).mem_nhds hz)
  have hP : ContDiffAt ℝ ∞ v z := by
    have h₁ : ContMDiffAt STModel STModel ∞ eq.symm z :=
      (contMDiffOn_extChartAt_symm q).contMDiffAt ((isOpen_extChartAt_target q).mem_nhds hz)
    have h₂ : ContMDiffAt STModel STModel ∞ ep (eq.symm z) :=
      contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hp)
    exact (h₂.comp z h₁).contDiffAt.prodMk contDiffAt_const
  have hRead (y : SpaceTimeModel) (hy : y ∈ eq.target) (hpy : eq.symm y ∈ ep.source) :
      phaseOut p (v y) = (eq.symm y,chartBackward p (eq.symm y) w) := by
    exact Prod.ext (ep.left_inv hpy) rfl
  have hQ : (phaseOut p (v z)).1 ∈ eq.source := by
    rw [hRead z hz hp]
    exact eq.map_target hz
  have hw := ((H.horizon_generator_rechart_contDiffAt_infty p q (ep.map_source hp) hQ).comp z hP).snd
  apply hw.congr_of_eventuallyEq
  filter_upwards [(isOpen_extChartAt_target q).mem_nhds hz,
    hc.eventually ((isOpen_extChartAt_source p).mem_nhds hp)] with y hy hpy
  have hq : (phaseOut p (v y)).1 ∈ eq.source := by
    rw [hRead y hy hpy]
    exact eq.map_target hy
  have h := congrArg Prod.snd (H.rechart_phase_val p q (ep.map_source hpy) hq)
  rw [hRead y hy hpy] at h
  exact h.symm

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.horizon_generator_constant_observer_rechart_smooth