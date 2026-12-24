import TOD6_OTHER_END_ACTUAL_THE_NATIVE_CLOSED_RADIAL_FLIGHT_READS_EVERY_SCALED_TRUE_EXPONENTIAL_POSITION_AND_TRANSPORTED_GENERATOR_IN_THE_IDENTICAL_ORIGINAL_AFFINE_BOX
open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

omit [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M] in
theorem other_end_actual_original_augmented_chart_out_commutes_with_native_velocity_scaling
    (p:M) (r:ℝ) (q:GeneratorTransportState) :
    generatorTransportOut p (generatorTransportScale r q)=
      (((generatorTransportOut p q).1.1,r • (generatorTransportOut p q).1.2),(generatorTransportOut p q).2) := by
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · exact (mfderiv STModel STModel (extChartAt STModel p).symm q.1.1).map_smul r q.1.2
  · rfl

/-- Read j and K from the same original pair (b,r v) and starting
generator k, not from chart functions selected after the flight. -/
theorem ClassificationInput.other_end_actual_native_physical_radial_disk_and_K_use_the_same_affine_flight_on_the_closed_segment
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (z:SpaceTimeModel) (L:SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (b:M) (v k:TVec b) (c:ℝ→GeodesicState) (V:ℝ→SpaceTimeModel) :
    let e:=extChartAt STModel p
    let G:=nullFluxBoxMetric (coordTensor H.g p) z L
    let O:=(fun w:SpaceTimeModel => z+L w) ⁻¹' e.target
    let j:=fun r:ℝ => H.actualExpBase (b,r • v)
    let K:=fun r:ℝ => (H.generatorActualTransportEnd ((b,r • v),k)).2
    let f:=fun r:ℝ => (horizonActualAffinePhase z L (c r),L (V r))
    TrueGeodesicArc G O c (Icc (0:ℝ) 1) → ParallelAlong G c V →
    generatorTransportOut p (f 0)=((b,v),k) →
    ∀ r∈Icc (0:ℝ) 1,(c r).1=L.symm (e (j r)-z) ∧ V r=L.symm (chartForward p (j r) (K r)) := by
  dsimp only
  intro hc hV h0 r hr
  let f:=fun t:ℝ => (horizonActualAffinePhase z L (c t),L (V t))
  have hh := H.other_end_actual_all_scaled_radial_positions_and_original_parallel_vectors_have_exact_affine_chart_readback
    p z L c V hc hV r hr
  have hId : generatorTransportOut p (generatorTransportScale r (f 0))=((b,r • v),k) := by
    have h:=other_end_actual_original_augmented_chart_out_commutes_with_native_velocity_scaling p r (f 0)
    change generatorTransportOut p (f 0)=((b,v),k) at h0
    rw [h0] at h
    exact h
  obtain ⟨_,_,_,hJ,hK⟩ := hh
  change L.symm ((extChartAt STModel p) (H.actualExpBase (generatorTransportOut p (generatorTransportScale r (f 0))).1)-z)=(c r).1 at hJ
  change L.symm (chartForward p (H.actualExpBase (generatorTransportOut p (generatorTransportScale r (f 0))).1)
    (H.generatorActualTransportEnd (generatorTransportOut p (generatorTransportScale r (f 0)))).2)=V r at hK
  rw [hId] at hJ hK
  exact ⟨hJ.symm,hK.symm⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_original_augmented_chart_out_commutes_with_native_velocity_scaling
#print axioms EMClassification.ClassificationInput.other_end_actual_native_physical_radial_disk_and_K_use_the_same_affine_flight_on_the_closed_segment
