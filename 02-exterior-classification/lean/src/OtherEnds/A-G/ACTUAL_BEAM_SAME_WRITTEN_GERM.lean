import NULL_AREA_ACTUAL_LABEL_BEAM_COLUMNS_R5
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

/-- Two local representations of the actual beam in the same chart are
not merely equal at the center: uniqueness of the actual endpoint proves
their germ equality, hence also equality of every first derivative. -/
theorem other_end_written_beams_same_germ_from_same_physical_endpoint
    (R time : ℝ) (a : ActualEndUnitSphere) (p : M) (b : ℝ × LabelPlane)
    (P Q : ℝ × LabelPlane → SpaceTimeModel)
    (hP : ∀ᶠ y in 𝓝 b, P y ∈ (extChartAt STModel p).target ∧
      H.sphereRayEndpoint R time (y.1,(extChartAt LabelPlaneModel a).symm y.2) =
        (extChartAt STModel p).symm (P y))
    (hQ : ∀ᶠ y in 𝓝 b, Q y ∈ (extChartAt STModel p).target ∧
      H.sphereRayEndpoint R time (y.1,(extChartAt LabelPlaneModel a).symm y.2) =
        (extChartAt STModel p).symm (Q y)) :
    P =ᶠ[𝓝 b] Q := by
  filter_upwards [hP,hQ] with y hp hq
  have he := congrArg (extChartAt STModel p) (hp.2.symm.trans hq.2)
  rwa [(extChartAt STModel p).right_inv hp.1,(extChartAt STModel p).right_inv hq.1] at he

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_written_beams_same_germ_from_same_physical_endpoint

