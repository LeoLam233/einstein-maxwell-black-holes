import TOD6_OTHER_END_ACTUAL_BEAM_SAME_WRITTEN_GERM
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable {H : ClassificationInput (M:=M) (S:=S)}

theorem other_end_two_written_beams_are_related_by_the_original_chart_change
    (R time : ℝ) (a : ActualEndUnitSphere) (p q : M) (b : ℝ × LabelPlane)
    (P Q : ℝ × LabelPlane → SpaceTimeModel)
    (hP : ∀ᶠ y in 𝓝 b, P y ∈ (extChartAt STModel p).target ∧
      H.sphereRayEndpoint R time (y.1,(extChartAt LabelPlaneModel a).symm y.2) =
        (extChartAt STModel p).symm (P y))
    (hQ : ∀ᶠ y in 𝓝 b, Q y ∈ (extChartAt STModel q).target ∧
      H.sphereRayEndpoint R time (y.1,(extChartAt LabelPlaneModel a).symm y.2) =
        (extChartAt STModel q).symm (Q y)) :
    P =ᶠ[𝓝 b] ((extChartAt STModel p) ∘ (extChartAt STModel q).symm) ∘ Q := by
  filter_upwards [hP,hQ] with y hp hq
  have he := congrArg (extChartAt STModel p) (hp.2.symm.trans hq.2)
  rwa [(extChartAt STModel p).right_inv hp.1] at he

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_two_written_beams_are_related_by_the_original_chart_change

