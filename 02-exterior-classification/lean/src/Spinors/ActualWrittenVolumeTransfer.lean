import integration_tod3.SpinActualSpatialVolumeAtlas

/-! The original atlas volume and the native Euclidean volume
with its actual metric density are related by a real
measure-preserving chart inverse on each open evaluated box.
This works with the same physical vector L² representative. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4
open scoped Topology ContDiff BigOperators Matrix ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8700000

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [Nonempty M]

def ActualSpatialMetricAtlas.physicalImage (A : ActualSpatialMetricAtlas M) (p : M)
    (U : Set SpaceModel) : Set M := (A.chart p).symm '' U

def ActualSpatialMetricAtlas.writtenVolume (A : ActualSpatialMetricAtlas M) (p : M) :
    Measure SpaceModel :=
  (MeasureTheory.volume : Measure SpaceModel).withDensity (fun y=>ENNReal.ofReal (actualHorizontalChartDensity (A.metric p) y))

omit [SecondCountableTopology M] [Nonempty M] in
theorem ActualSpatialMetricAtlas.physicalImage_measurable
    (A : ActualSpatialMetricAtlas M) (p : M) {U : Set SpaceModel}
    (m : MeasurableSet U) (sub : U⊆(A.chart p).target) :
    MeasurableSet (A.physicalImage p U) :=
  nullArea_regular_image_borel (A.chart p).symm m sub

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [Nonempty M] in
theorem ActualSpatialMetricAtlas.physicalImage_subset_source
    (A : ActualSpatialMetricAtlas M) (p : M) {U : Set SpaceModel}
    (sub : U⊆(A.chart p).target) :
    A.physicalImage p U⊆(A.chart p).source := by
  rintro _ ⟨y,hy,rfl⟩
  exact (A.chart p).map_target (sub hy)

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [Nonempty M] in
theorem ActualSpatialMetricAtlas.physicalImage_open
    (A : ActualSpatialMetricAtlas M) (p : M) {U : Set SpaceModel}
    (op : IsOpen U) (sub : U⊆(A.chart p).target) :
    IsOpen (A.physicalImage p U) := by
  let e := A.chart p
  have H : e.symm '' U=e.source∩e ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨e.map_target (sub hy),by change e (e.symm y)∈U; rwa [e.right_inv (sub hy)]⟩
    · rintro ⟨hx,hy⟩
      exact ⟨e x,hy,e.left_inv hx⟩
  change IsOpen (e.symm '' U)
  rw [H]
  exact e.continuousOn.isOpen_inter_preimage e.open_source op

theorem ActualSpatialMetricAtlas.writtenWindow_measurePreserving
    (A : ActualSpatialMetricAtlas M) (p : M) {U : Set SpaceModel}
    (m : MeasurableSet U) (sub : U⊆(A.chart p).target) :
    MeasurePreserving (nullAreaChartExtension (A.chart p) p)
      ((A.writtenVolume p).restrict U) (A.volume.restrict (A.physicalImage p U)) := by
  let e := A.chart p
  let D := A.physicalImage p U
  let W := A.writtenVolume p
  let f := nullAreaChartExtension e p
  have fm : Measurable f := nullAreaChartExtension_measurable e p
  have Dm := A.physicalImage_measurable p m sub
  have Ds := A.physicalImage_subset_source p sub
  have R : A.volume.restrict D=(A.chartVolume p).restrict D := by
    have H := congrArg (fun μ : Measure M=>μ.restrict D) (A.volume_read p)
    rwa [Measure.restrict_restrict Dm,Measure.restrict_restrict Dm,inter_eq_self_of_subset_left Ds] at H
  refine ⟨fm,?_⟩
  change Measure.map f (W.restrict U)=A.volume.restrict D
  rw [R]
  change Measure.map f (W.restrict U)=(Measure.map f (W.restrict e.target)).restrict D
  rw [Measure.restrict_map fm Dm,Measure.restrict_restrict (Dm.preimage fm)]
  congr 2
  ext y
  constructor
  · intro hy
    have hT : y∈e.target := sub hy
    have eq : f y=e.symm y := by
      classical
      change (if y∈e.target then e.symm y else p)=e.symm y
      rw [ite_eq_left hT]
    exact ⟨by change f y∈D; rw [eq]; exact ⟨y,hy,rfl⟩,hT⟩
  · rintro ⟨hy,hT⟩
    have eq : f y=e.symm y := by classical simp [f,nullAreaChartExtension,hT]
    change f y∈e.symm '' U at hy
    rw [eq] at hy
    obtain ⟨z,hz,E⟩ := hy
    exact (e.symm.injOn (sub hz) hT E) ▸ hz

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [Nonempty M] in
theorem ActualSpatialMetricAtlas.writtenVolume_window_ae_equivalence
    (A : ActualSpatialMetricAtlas M) (p : M) {U : Set SpaceModel}
    (m : MeasurableSet U) (sub : U⊆(A.chart p).target) :
    ae ((A.writtenVolume p).restrict U)=ae ((MeasureTheory.volume : Measure SpaceModel).restrict U) := by
  let d := actualHorizontalChartDensity (A.metric p)
  let μ := (MeasureTheory.volume : Measure SpaceModel).restrict U
  have dm : AEMeasurable (fun y=>ENNReal.ofReal (d y)) μ :=
    ((A.chartDensity_continuousOn p).mono sub).aemeasurable m |>.ennreal_ofReal
  have pos : ∀ᵐ y ∂μ,ENNReal.ofReal (d y)≠0 := by
    filter_upwards [ae_restrict_mem m] with y hy
    exact (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr (A.metricPositive p y (sub hy)))).ne'
  change ae (((MeasureTheory.volume : Measure SpaceModel).withDensity (fun y=>ENNReal.ofReal (d y))).restrict U)=ae μ
  rw [restrict_withDensity m]
  exact le_antisymm (withDensity_absolutelyContinuous _ _).ae_le
    (withDensity_absolutelyContinuous' dm pos).ae_le

#print axioms ActualSpatialMetricAtlas.physicalImage_open
#print axioms ActualSpatialMetricAtlas.writtenWindow_measurePreserving
#print axioms ActualSpatialMetricAtlas.writtenVolume_window_ae_equivalence
end
end EMClassification.Tod3.SpinClifford