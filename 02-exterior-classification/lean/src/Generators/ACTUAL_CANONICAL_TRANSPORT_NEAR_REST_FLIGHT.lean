import TOD6_HORIZON_GENERATOR_ACTUAL_TRANSPORT_CANONICAL_END_R3
import TOD6_HORIZON_GENERATOR_ACTUAL_EUCLIDEAN_SCREEN_TUBE_R3

open Set Function Filter
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Equal first physical points and third component initial transport
come from an actual witnessed flight, not the fallback of the
unconditional endpoints. -/
theorem ClassificationInput.generator_actual_transport_canonical_flight_near_rest
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) {z : SpaceTimeModel}
    (hz : z ∈ (extChartAt STModel p).target) (K : SpaceTimeModel) :
    ∀ᶠ q in 𝓝 (((z,0),K):GeneratorTransportState),
      H.GeneratorTransportFlight (generatorTransportOut p q)
        (H.generatorActualTransportEnd (generatorTransportOut p q)) ∧
      (H.generatorActualTransportEnd (generatorTransportOut p q)).1 =
        H.actualExpPhase (phaseOut p q.1) := by
  obtain ⟨U,hU,hzU,Ep,_,_,hSolve⟩ :=
    generator_augmented_actual_unit_endpoint_smooth H.g H.g_smooth H.lorentz p hz K
  filter_upwards [hU.mem_nhds hzU] with q hq
  obtain ⟨c,hc0,hc1,hc⟩ := hSolve q hq
  have hF : H.GeneratorTransportFlight (generatorTransportOut p q) (generatorTransportOut p (Ep q)) :=
    ⟨generatorTransportOut p ∘ c,congrArg _ hc0,congrArg _ hc1,fun t ht =>
      H.generator_transportAt_of_true_written p (hc t ht).1 (hc t ht).2⟩
  have hE := H.generatorActualTransportEnd_eq hF
  exact ⟨hE.symm ▸ hF,H.generatorActualTransportEnd_preserves_actual_geodesic_phase ⟨_,hF⟩⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.generator_actual_transport_canonical_flight_near_rest