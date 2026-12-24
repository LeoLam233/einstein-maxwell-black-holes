import TOD6_ACTUAL_PARTITION_GRAPH_INTEGRAL_R2
import NULL_AREA_CHART_TEST_SUPPORT_R3

open Set Filter Function MeasureTheory
open scoped Topology ContDiff Manifold
namespace EMClassification
noncomputable section

theorem horizon_chartWave_zero_of_const_germ
    {G : Cov2} {f : SpaceTimeModel → ℝ} {x : SpaceTimeModel} {c : ℝ}
    (h : f =ᶠ[𝓝 x] fun _ => c) : nullAreaChartWave G f x = 0 := by
  have hg : chartGradient G f =ᶠ[𝓝 x] (0 : SpaceTimeModel → SpaceTimeModel) := by
    filter_upwards [h.eventuallyEq_nhds] with y hy
    have hF : fderiv ℝ f y = 0 :=
      ((hasFDerivAt_const (𝕜:=ℝ) c y).congr_of_eventuallyEq hy).fderiv
    unfold chartGradient
    simp only [chartPartial,hF,zero_apply]
    change WithLp.toLp 2 ((G y)⁻¹.mulVec (0 : Ix4 → ℝ)) = 0
    rw [Matrix.mulVec_zero]
    rfl
  exact nullArea_chartVectorDivergence_zero_of_field_nhds hg

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

theorem actualNullAreaWave_zero_of_const_germ
    {f : M → ℝ} {x : M} {c : ℝ} (h : f =ᶠ[𝓝 x] fun _ => c) :
    H.actualNullAreaWave f x = 0 := by
  let e := extChartAt STModel x
  have hs : x ∈ e.source := mem_extChartAt_source x
  have hc : ContinuousAt e.symm (e x) :=
    (continuousOn_extChartAt_symm x).continuousAt ((isOpen_extChartAt_target x).mem_nhds (e.map_source hs))
  have h' : f =ᶠ[𝓝 (e.symm (e x))] fun _ => c := by rwa [e.left_inv hs]
  exact horizon_chartWave_zero_of_const_germ (hc.eventually h')

/-- Multiplicative cutoff equals one near the exact test support;
its partition divergence is the original physical wave everywhere. -/
theorem actualNullAreaPartitionDivergence_eq_wave
    {w φ : M → ℝ} (hOne : ∀ x ∈ tsupport φ, w =ᶠ[𝓝 x] fun _ => (1:ℝ)) :
    H.actualNullAreaPartitionDivergence w φ = H.actualNullAreaWave φ := by
  have hP : (fun y => w y*φ y) = φ := by
    funext x
    by_cases hx : x ∈ tsupport φ
    · rw [show w x = 1 from (hOne x hx).self_of_nhds,one_mul]
    · have hφ : φ x = 0 := by
        by_contra h
        exact hx (subset_tsupport _ h)
      rw [hφ,mul_zero]
  funext x
  unfold actualNullAreaPartitionDivergence
  rw [hP]
  by_cases hx : x ∈ tsupport φ
  · rw [show w x = 1 from (hOne x hx).self_of_nhds,H.actualNullAreaWave_zero_of_const_germ (hOne x hx)]
    ring
  · have hφ : φ x = 0 := by
      by_contra h
      exact hx (subset_tsupport _ h)
    have hW : H.actualNullAreaWave φ x = 0 := by
      by_contra h
      exact hx (H.actualNullAreaWave_support h)
    rw [hφ,hW]
    ring

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.horizon_chartWave_zero_of_const_germ
#print axioms EMClassification.ClassificationInput.actualNullAreaWave_zero_of_const_germ
#print axioms EMClassification.ClassificationInput.actualNullAreaPartitionDivergence_eq_wave