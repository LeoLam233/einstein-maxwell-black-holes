import TOD6_OTHER_END_ACTUAL_REAL_PHYSICAL_SCALING_OF_THE_ORIGINAL_SCREEN_VELOCITY_COMMUTES_WITH_AFFINE_NORMALIZATION_AND_PRESERVES_THE_INITIAL_GENERATOR_R2
open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.other_end_actual_all_genuine_scaled_disk_endpoints_are_the_actual_inverse_chart_point_and_belong_to_the_same_physical_source
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (z:SpaceTimeModel) (L:SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (b:M) (v k:TVec b) (c:ℝ→GeodesicState) (V:ℝ→SpaceTimeModel) :
    let e:=extChartAt STModel p
    let G:=nullFluxBoxMetric (coordTensor H.g p) z L
    let O:=(fun w:SpaceTimeModel => z+L w) ⁻¹' e.target
    let j:=fun r:ℝ => H.actualExpBase (b,r • v)
      let f:=fun r:ℝ => (horizonActualAffinePhase z L (c r),L (V r))
    TrueGeodesicArc G O c (Icc (0:ℝ) 1) → ParallelAlong G c V →
    generatorTransportOut p (f 0)=((b,v),k) →
    ∀ r∈Icc (0:ℝ) 1,j r=e.symm (z+L (c r).1) ∧ j r∈e.source := by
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
  have hBase:=congrArg Prod.fst hh.2.1
  let e:=extChartAt STModel p
  change H.actualExpBase (generatorTransportOut p (generatorTransportScale r (f 0))).1=e.symm (z+L (c r).1) at hBase
  rw [hId] at hBase
  refine ⟨hBase,?_⟩
  exact (congrArg (fun q:M => q∈e.source) hBase).mpr (e.map_target ((hc r hr).1))

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_all_genuine_scaled_disk_endpoints_are_the_actual_inverse_chart_point_and_belong_to_the_same_physical_source
