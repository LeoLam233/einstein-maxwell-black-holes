import integration_tod3.SpinActualWrittenVolumeTransfer

/-! Pull and push a true native-chart a.e. statement through
the same physical chart using the two genuine inverse readouts.
No measurability of a dependent spin-fibre equality is required. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [Nonempty M]

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [Nonempty M] in
theorem actual_native_chartExtension_reads_target
    (e : OpenPartialHomeomorph M SpaceModel) (p : M) {y : SpaceModel} (hy : y∈e.target) :
    nullAreaChartExtension e p y=e.symm y := by
  classical
  change (if y∈e.target then e.symm y else p)=e.symm y
  rw [ite_eq_left hy]

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [Nonempty M] in
theorem actual_native_forwardChartExtension_reads_source
    (e : OpenPartialHomeomorph M SpaceModel) {x : M} (hx : x∈e.source) :
    nullAreaChartExtension e.symm (0:SpaceModel) x=e x := by
  classical
  change (if x∈e.source then e x else 0)=e x
  rw [ite_eq_left hx]

theorem ActualSpatialMetricAtlas.physicalWindow_forward_measurePreserving
    (A : ActualSpatialMetricAtlas M) (p : M) {U : Set SpaceModel}
    (m : MeasurableSet U) (sub : U⊆(A.chart p).target) :
    MeasurePreserving (nullAreaChartExtension (A.chart p).symm (0:SpaceModel))
      (A.volume.restrict (A.physicalImage p U)) ((A.writtenVolume p).restrict U) := by
  let e := A.chart p
  let f := nullAreaChartExtension e p
  let g := nullAreaChartExtension e.symm (0:SpaceModel)
  let W := (A.writtenVolume p).restrict U
  have F := A.writtenWindow_measurePreserving p m sub
  have gm : Measurable g := nullAreaChartExtension_measurable e.symm 0
  have gf : g ∘ f=ᵐ[W] id := by
    filter_upwards [ae_restrict_mem m] with y hy
    change nullAreaChartExtension e.symm (0:SpaceModel) (nullAreaChartExtension e p y)=y
    rw [actual_native_chartExtension_reads_target e p (sub hy),
      actual_native_forwardChartExtension_reads_source e (e.map_target (sub hy)),e.right_inv (sub hy)]
  refine ⟨gm,?_⟩
  change Measure.map g (A.volume.restrict (A.physicalImage p U))=W
  rw [←F.map_eq,Measure.map_map gm F.measurable]
  exact (Measure.map_congr gf).trans Measure.map_id

theorem ActualSpatialMetricAtlas.native_ae_statement_pushes_to_same_physical_window
    (A : ActualSpatialMetricAtlas M) (p : M) {U : Set SpaceModel}
    (m : MeasurableSet U) (sub : U⊆(A.chart p).target) (P : SpaceModel→Prop)
    (native : ∀ᵐ y ∂(MeasureTheory.volume : Measure SpaceModel).restrict U,P y) :
    ∀ᵐ x ∂A.volume.restrict (A.physicalImage p U),P (A.chart p x) := by
  let e := A.chart p
  let g := nullAreaChartExtension e.symm (0:SpaceModel)
  have B := A.physicalWindow_forward_measurePreserving p m sub
  have h : ∀ᵐ y ∂(A.writtenVolume p).restrict U,P y := by
    change {y | P y}∈ae ((A.writtenVolume p).restrict U)
    rwa [A.writtenVolume_window_ae_equivalence p m sub]
  have E := B.quasiMeasurePreserving.ae h
  have Dm := A.physicalImage_measurable p m sub
  filter_upwards [E,ae_restrict_mem Dm] with x hx hD
  change P (g x) at hx
  rwa [show g x=e x from actual_native_forwardChartExtension_reads_source e (A.physicalImage_subset_source p sub hD)] at hx

#print axioms ActualSpatialMetricAtlas.physicalWindow_forward_measurePreserving
#print axioms ActualSpatialMetricAtlas.native_ae_statement_pushes_to_same_physical_window
end
end EMClassification.Tod3.SpinClifford