import TOD6_OTHER_END_ACTUAL_ADMITTED_TWOVARIATE_BOREL
import RAY_ACTUAL_OPEN_ENDPOINT_BOREL
open Set Filter Function MeasureTheory
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
namespace ClassificationInput
variable {H : ClassificationInput (M:=M) (S:=S)} {x₀ : H.outside}
    {R : ℝ} {hR : H.R < R} {time : ℝ}

/-- Joint parameter admissibility and a Borel physical target define a
measurable set of actual hit labels; finite terminal labels are included. -/
theorem other_end_actual_hit_chart_restricts_to_measurable_admitted_labels
    {Y : Type*} [MeasurableSpace Y] (C : Set Y) (hC : MeasurableSet C)
    (j : Y → ℝ × ActualEndUnitSphere) (hj : Measurable j)
    (hs : H.GoodSphere R) (T : Set M) (hT : MeasurableSet T) :
    MeasurableSet {u ∈ C | H.admittedRay x₀ hR time (j u).2 (j u).1 ∧
      H.sphereRayEndpoint R time (j u) ∈ T} := by
  let A : Set (ℝ × ActualEndUnitSphere) := {b | H.admittedRay x₀ hR time b.2 b.1}
  have hA : MeasurableSet A := other_end_actual_admitted_ray_parameter_graph_measurable hs
  have hX : ContinuousOn (H.sphereRayEndpoint R time) A :=
    fun _ hb => (sphereRayEndpoint_continuousAt_admitted hs hb).continuousWithinAt
  let F : A → M := fun q => H.sphereRayEndpoint R time q.val
  have hF : Continuous F := continuousOn_iff_continuous_domRestrict.mp hX
  have hI := (MeasurableEmbedding.subtype_coe hA).measurableSet_image' (hF.measurable hT)
  have hEq : Subtype.val '' (F ⁻¹' T) = {b : ℝ × ActualEndUnitSphere | b ∈ A ∧
      H.sphereRayEndpoint R time b ∈ T} := by
    ext b
    exact ⟨fun ⟨q,hq,he⟩ => he ▸ ⟨q.2,hq⟩,fun h => ⟨⟨b,h.1⟩,h.2,rfl⟩⟩
  rw [hEq] at hI
  exact hC.inter (hj hI)

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_hit_chart_restricts_to_measurable_admitted_labels