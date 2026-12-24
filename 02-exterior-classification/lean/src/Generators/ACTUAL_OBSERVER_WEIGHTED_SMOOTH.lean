import TOD6_HORIZON_GENERATOR_ACTUAL_OBSERVER_RECHART_R2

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
theorem horizon_generator_weighted_observer_written_smooth
    (p q : M) (w : SpaceTimeModel) (a : M → ℝ)
    (ha : ContMDiff STModel 𝓘(ℝ) ∞ a)
    (hs : tsupport a ⊆ (extChartAt STModel p).source)
    {z : SpaceTimeModel} (hz : z ∈ (extChartAt STModel q).target) :
    ContDiffAt ℝ ∞ (fun y => a ((extChartAt STModel q).symm y) •
      chartForward q ((extChartAt STModel q).symm y)
        (chartBackward p ((extChartAt STModel q).symm y) w)) z := by
  let e := extChartAt STModel q
  have h₀ := (isOpen_extChartAt_target q).mem_nhds hz
  by_cases h : e.symm z ∈ tsupport a
  · have hA : ContDiffAt ℝ ∞ (a ∘ e.symm) z :=
      (ha.contMDiffAt.comp z ((contMDiffOn_extChartAt_symm q).contMDiffAt h₀)).contDiffAt
    exact hA.smul (H.horizon_generator_constant_observer_rechart_smooth p q w hz (hs h))
  · have hc := (continuousOn_extChartAt_symm q).continuousAt h₀
    apply (contDiffAt_const (c := (0 : SpaceTimeModel))).congr_of_eventuallyEq
    filter_upwards [hc.eventually (notMem_tsupport_iff_eventuallyEq.mp h)] with y hy
    dsimp only [Function.comp_apply,Pi.zero_apply] at hy
    rw [hy,zero_smul]

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.horizon_generator_weighted_observer_written_smooth