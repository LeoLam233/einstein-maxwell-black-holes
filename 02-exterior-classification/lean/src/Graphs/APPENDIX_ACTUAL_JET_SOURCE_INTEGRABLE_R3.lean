import TOD4_GRAPH_APPENDIX_ACTUAL_CHORD_AVERAGE_R4

/-! Actual tested flux integrability on the original compact box
from the compact jet range. Its measurable extension is only a
proof device; the integrand is the original value on every point
of the box. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualGraph_original_jet_compose_integrableOn
    (u : SpaceModel→ℝ) (hu : Continuous u) (F : ActualGraphFullJet→ℝ)
    (K : Set ActualGraphFullJet) (hK : IsCompact K) (hF : ContinuousOn F K)
    (z : SpaceModel) (r : ℝ)
    (read : ∀ x∈closedBall z r,actualGraphFullJetDisplay u x∈K) :
    IntegrableOn (fun x=>F (actualGraphFullJetDisplay u x)) (closedBall z r) volume := by
  classical
  let Ω := closedBall z r
  let μ := (volume : Measure SpaceModel).restrict Ω
  let Q := K.piecewise F (fun _=>(0:ℝ))
  let J := actualGraphFullJetDisplay u
  let _ : IsFiniteMeasure μ := ⟨by
    change ((volume : Measure SpaceModel).restrict Ω) univ<⊤
    rw [Measure.restrict_apply_univ]
    exact (isCompact_closedBall z r).measure_lt_top⟩
  have hQ : Measurable Q := hF.measurable_piecewise continuous_const.continuousOn hK.measurableSet
  have hJ : Measurable J := actualGraph_original_jet_measurable u hu
  have E : Q ∘ J=ᵐ[μ] F ∘ J := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
    change K.piecewise F (fun _=>(0:ℝ)) (J x)=F (J x)
    exact piecewise_eq_of_mem K F (fun _=>(0:ℝ)) (read x hx)
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hF
  refine memLp_one_iff_integrable.mp (MemLp.of_bound
    ((hQ.comp hJ).aestronglyMeasurable.congr E) B ?_)
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
  exact hB _ (read x hx)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_original_jet_compose_integrableOn
