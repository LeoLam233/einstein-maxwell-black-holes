import TOD4_GRAPH_APPENDIX_ACTUAL_DILATION_SOURCE_R4

/-! Pull actual almost-everywhere bounds through the precise
dilation that enters the two quotient gaps. Null measurable
hulls exist without assuming that the original point predicate
is itself a measurable set. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators
noncomputable section

theorem actualGraph_dilation_ae (z : SpaceModel) {r : ℝ} (hr : 0<r)
    (P : SpaceModel→Prop) (hP : ∀ᵐ x ∂(volume : Measure SpaceModel),P x) :
    ∀ᵐ y ∂(volume : Measure SpaceModel),P (actualGraphDilate z r y) := by
  let μ := (volume : Measure SpaceModel)
  let E : Set SpaceModel := {x|¬P x}
  let S := toMeasurable μ E
  have hS : μ S=0 := (measure_toMeasurable E).trans (ae_iff.mp hP)
  let v := S.indicator (fun _ : SpaceModel=>(1:ℝ))
  have pos (x : SpaceModel) : 0≤v x := by
    by_cases h : x∈S <;> simp [v,h]
  have vZero : v=ᵐ[μ] 0 := by
    have away : ∀ᵐ x ∂μ,x∉S := by
      apply ae_iff.mpr
      simpa only [not_not,ofPred_mem_eq] using hS
    filter_upwards [away] with x hx
    exact indicator_of_notMem hx _
  have iz : Integrable (fun _ : SpaceModel=>(0:ℝ)) μ := integrable_zero _ _ _
  have Iv : Integrable v μ := iz.congr vZero.symm
  have I₁ : Integrable (fun y=>v (z+y)) μ :=
    ((measurePreserving_add_left μ z).integrable_comp_emb (Homeomorph.addLeft z).measurableEmbedding).mpr Iv
  have I₂ : Integrable (fun y=>v (actualGraphDilate z r y)) μ := I₁.comp_smul hr.ne'
  have I₀ : (∫ x,v x ∂μ)=0 := (integral_congr_ae vZero).trans (by simp)
  have zI : (∫ y,v (actualGraphDilate z r y) ∂μ)=0 := by
    rw [actualGraph_dilation_volume_exact z hr v,I₀,mul_zero]
  have Z := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all μ
    (fun y=>pos (actualGraphDilate z r y))) I₂).mp zI
  filter_upwards [Z] with y hy
  by_contra q
  have s : actualGraphDilate z r y∈S := subset_toMeasurable μ E q
  exact one_ne_zero ((indicator_of_mem s _).symm.trans hy)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_dilation_ae
