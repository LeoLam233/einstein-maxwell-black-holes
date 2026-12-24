import integration_tod3.RestActualMassPositiveAtlas
import Mathlib.MeasureTheory.Measure.Comap

/-! Actual open spatial chart observations are measurements of the
same spatial volume, not an independently selected Euclidean measure.
A vanishing nonnegative global transport budget restricts to every
true chart and every smaller open physical observation. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory RestHarmonic
open scoped Topology ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [Nonempty M] [SecondCountableTopology M]

namespace ActualSpatialMetricAtlas

def physicalTargetRead (A : ActualSpatialMetricAtlas M) (p : M) :
    (A.chart p).target→M := fun x=>(A.chart p).symm x

def physicalTargetMeasure (A : ActualSpatialMetricAtlas M) (p : M) :
    Measure (A.chart p).target := A.volume.comap (A.physicalTargetRead p)

omit [Nonempty M] [SecondCountableTopology M] in
theorem physicalTargetRead_measurableEmbedding (A : ActualSpatialMetricAtlas M) (p : M) :
    MeasurableEmbedding (A.physicalTargetRead p) :=
  (MeasurableEmbedding.subtype_coe (A.chart p).open_source.measurableSet).comp
    (A.chart p).toHomeomorphSourceTarget.symm.toMeasurableEquiv.measurableEmbedding

omit [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M] in
theorem physicalTargetRead_open_map (A : ActualSpatialMetricAtlas M) (p : M) :
    IsOpenMap (A.physicalTargetRead p) :=
  (A.chart p).open_source.isOpenMap_subtype_val.comp
    (A.chart p).toHomeomorphSourceTarget.symm.isOpenMap

omit [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M] in
theorem physicalTargetRead_range (A : ActualSpatialMetricAtlas M) (p : M) :
    range (A.physicalTargetRead p)=(A.chart p).source := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact (A.chart p).map_target y.property
  · intro h
    exact ⟨⟨A.chart p x,(A.chart p).map_source h⟩,(A.chart p).left_inv h⟩

theorem physicalTargetMeasure_open_positive (A : ActualSpatialMetricAtlas M) (p : M) :
    (A.physicalTargetMeasure p).IsOpenPosMeasure := by
  let _ : A.volume.IsOpenPosMeasure := rest_mass_actual_atlas_volume_open_positive A
  let q := A.physicalTargetRead p
  have h := A.physicalTargetRead_measurableEmbedding p
  constructor
  intro U hU ne
  have Q : IsOpen (q '' U) := A.physicalTargetRead_open_map p _ hU
  have X : (q '' U).Nonempty := ne.image q
  change A.volume.comap q U≠0
  rw [Measure.comap_apply q h.injective (fun _ hs=>(h.measurableSet_image).mpr hs)
    A.volume hU.measurableSet]
  exact (Q.measure_pos _ X).ne'

theorem physicalTargetMeasure_pushed_is_same_source_restriction
    (A : ActualSpatialMetricAtlas M) (p : M) :
    Measure.map (A.physicalTargetRead p) (A.physicalTargetMeasure p)=
      A.volume.restrict (A.chart p).source := by
  let q := A.physicalTargetRead p
  have h := A.physicalTargetRead_measurableEmbedding p
  ext S hs
  change Measure.map q (A.volume.comap q) S=(A.volume.restrict (A.chart p).source) S
  rw [Measure.map_apply h.measurable hs,
    Measure.comap_apply q h.injective (fun _ hs=>(h.measurableSet_image).mpr hs)
      A.volume (h.measurable hs),Measure.restrict_apply hs,image_preimage_eq_inter_range,
      A.physicalTargetRead_range p]

theorem actual_physical_chart_restrict_nonnegative_budget
    (A : ActualSpatialMetricAtlas M) (p : M) (r : ℕ→M→ℝ)
    (ri : ∀ n,Integrable (r n) A.volume) (rp : ∀ n x,0≤r n x)
    (rl : Tendsto (fun n=>∫ x,r n x ∂A.volume) atTop (𝓝 0)) :
    (∀ n,Integrable (r n ∘ A.physicalTargetRead p) (A.physicalTargetMeasure p)) ∧
    Tendsto (fun n=>∫ y,r n (A.physicalTargetRead p y) ∂(A.physicalTargetMeasure p)) atTop (𝓝 0) := by
  let q := A.physicalTargetRead p
  let ν := A.physicalTargetMeasure p
  have E := A.physicalTargetMeasure_pushed_is_same_source_restriction p
  have C (n : ℕ) : Integrable (r n) (Measure.map q ν) :=
    E.symm ▸ ((ri n).mono_measure Measure.restrict_le_self)
  have H := (A.physicalTargetRead_measurableEmbedding p).measurable.aemeasurable (μ:=ν)
  have M (n : ℕ) : Integrable (r n ∘ q) ν :=
    (integrable_map_measure (C n).aestronglyMeasurable H).mp (C n)
  refine ⟨M,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds rl
    (Eventually.of_forall fun n=>integral_nonneg (fun y=>rp n _)) ?_⟩
  apply Eventually.of_forall
  intro n
  change (∫ y,r n (q y) ∂ν)≤_
  rw [←integral_map H (C n).aestronglyMeasurable,E]
  exact integral_mono_measure Measure.restrict_le_self (Eventually.of_forall (rp n)) (ri n)

end ActualSpatialMetricAtlas

#print axioms ActualSpatialMetricAtlas.physicalTargetRead_measurableEmbedding
#print axioms ActualSpatialMetricAtlas.physicalTargetMeasure_open_positive
#print axioms ActualSpatialMetricAtlas.physicalTargetMeasure_pushed_is_same_source_restriction
#print axioms ActualSpatialMetricAtlas.actual_physical_chart_restrict_nonnegative_budget
end
end EMClassification.Tod3.SpinClifford