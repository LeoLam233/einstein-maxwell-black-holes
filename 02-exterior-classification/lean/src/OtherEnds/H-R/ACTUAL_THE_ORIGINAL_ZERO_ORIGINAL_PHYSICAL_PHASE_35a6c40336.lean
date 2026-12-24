import TOD6_HORIZON_GENERATOR_ACTUAL_CANONICAL_TRANSPORT_NEAR_REST_FLIGHT
open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The underlying geodesic and the transported vector of the chosen canonical
transport at zero displacement are the original three slots. No chart choice,
normalization or smoothness of a background vector field is necessary. -/
theorem ClassificationInput.other_end_actual_original_zero_displacement_radial_transport_fixes_the_entire_true_frame
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (k:TVec p) :
    H.generatorActualTransportEnd ((p,0),k)=((p,0),k) := by
  let e := extChartAt STModel p
  let a := ((p,(0:SpaceTimeModel)),k)
  let q := generatorTransportIn p a
  let f := fun _ : ℝ => q
  have hp : p∈e.source := mem_extChartAt_source p
  have he : generatorTransportOut p q=a := generator_transport_out_in p hp
  have hq : q=((e p,0),chartForward p p k) := by
    change ((e p,chartForward p p 0),chartForward p p k)=_
    rw [map_zero]
  have hT : H.GeneratorTransportFlight a a := by
    refine ⟨generatorTransportOut p ∘ f,he,he,?_⟩
    intro t _
    apply H.generator_transportAt_of_true_written p (e.map_source hp)
    have hv : generatorTransportVector (coordTensor H.g p) (f t)=0 := by
      change generatorTransportVector (coordTensor H.g p) q=0
      rw [hq]; exact generator_transport_vector_rest _ _ _
    rw [hv]
    exact hasDerivAt_const t q
  exact H.generatorActualTransportEnd_eq hT

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_original_zero_displacement_radial_transport_fixes_the_entire_true_frame
