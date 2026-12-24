import RAY_ACTUAL_REVERSE_TIME_FLIGHT

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput
noncomputable section
variable (H : ClassificationInput (M:=M) (S:=S))

theorem rechart_phase_contDiffAt (p q : M) {v : GeodesicState}
    (hp : v.1 ∈ (extChartAt STModel p).target)
    (hq : (phaseOut p v).1 ∈ (extChartAt STModel q).source) :
    ContDiffAt ℝ (1+1) (stateMap (H.rechart p q)) v := by
  let e := extChartAt STModel p
  have hh : H.flow.eval 0 (e.symm v.1) ∈ (extChartAt STModel q).source := by
    rw [H.flow.zero]
    exact hq
  have h1 : ContMDiffAt STModel STModel ∞ e.symm v.1 :=
    (contMDiffOn_extChartAt_symm p).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds hp)
  have h2 : ContMDiffAt STModel STModel ∞ (H.flow.eval 0 ∘ e.symm) v.1 :=
    (H.metric_stationary 0).1.contMDiffAt.comp _ h1
  have h3 : ContMDiffAt STModel STModel ∞ (extChartAt STModel q)
      (H.flow.eval 0 (e.symm v.1)) :=
    contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hh)
  have h : ContDiffAt ℝ ∞ (H.rechart p q) v.1 := (h3.comp v.1 h2).contDiffAt
  exact (h.of_le (by simp)).comp v contDiffAt_fst |>.prodMk
    (((h.fderiv_right (by simp)).comp v contDiffAt_fst).clm_apply contDiffAt_snd)

theorem rechart_phase_val (p q : M) {v : GeodesicState}
    (hp : v.1 ∈ (extChartAt STModel p).target)
    (hq : (phaseOut p v).1 ∈ (extChartAt STModel q).source) :
    stateMap (H.rechart p q) v = phaseIn q (phaseOut p v) := by
  have h := H.rechart_state (z:=phaseOut p v) ((extChartAt STModel p).map_target hp) hq
  rwa [phaseIn_out _ hp] at h

end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.rechart_phase_contDiffAt
#print axioms EMClassification.ClassificationInput.rechart_phase_val
