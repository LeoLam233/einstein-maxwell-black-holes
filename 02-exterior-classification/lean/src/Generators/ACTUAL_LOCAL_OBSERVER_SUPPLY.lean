import RAY_ACTUAL_PHASE_RECHART_SMOOTH
import NULL_AREA_CENTER_FUTURE_VERTICAL_R2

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

theorem horizon_generator_rechart_contDiffAt_infty (p q : M) {v : GeodesicState}
    (hp : v.1 ∈ (extChartAt STModel p).target)
    (hq : (phaseOut p v).1 ∈ (extChartAt STModel q).source) :
    ContDiffAt ℝ ∞ (stateMap (H.rechart p q)) v := by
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
  exact (h.comp v contDiffAt_fst).prodMk
    (((h.fderiv_right (by simp)).comp v contDiffAt_fst).clm_apply contDiffAt_snd)

theorem horizon_generator_local_observer_joint_supply (p : M) :
    ∃ w : SpaceTimeModel, ∃ O : Set M, IsOpen O ∧ p ∈ O ∧
      O ⊆ (extChartAt STModel p).source ∧
      ∀ x ∈ O, FutureTimelike H.g H.timeDirection x (chartBackward p x w) := by
  obtain ⟨P,O,hO,hp,hsub,hfuture⟩ := nullArea_center_future_vertical H.g H.g_smooth
    H.lorentz H.timeDirection H.direction_continuous H.timelike_direction p
  exact ⟨P (eAxis 0),O,hO,hp,hsub,hfuture⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.horizon_generator_rechart_contDiffAt_infty
#print axioms EMClassification.ClassificationInput.horizon_generator_local_observer_joint_supply