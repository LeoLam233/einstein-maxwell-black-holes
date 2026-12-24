import integration_tod3.SpinActualNativeChartVolumeRestriction

/-! The actual reflected double need not carry a smooth reflection
of the Maxwell coefficients. Observe a single open half using
the true restricted physical measure, with no derivative at a seam. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory RestHarmonic
open scoped Topology ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [Nonempty M] [SecondCountableTopology M]

namespace ActualSpatialMetricAtlas

def halfWrittenTarget (A : ActualSpatialMetricAtlas M) (U : Set M) (p : M) : Set SpaceModel :=
  (A.chart p).target∩(A.chart p).symm ⁻¹' U

omit [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M] in
theorem halfWrittenTarget_open (A : ActualSpatialMetricAtlas M) (U : Set M) (Uo : IsOpen U) (p : M) :
    IsOpen (A.halfWrittenTarget U p) :=
  (A.chart p).symm.continuousOn.isOpen_inter_preimage (A.chart p).open_target Uo

def halfPhysicalRead (A : ActualSpatialMetricAtlas M) (U : Set M) (p : M) :
    A.halfWrittenTarget U p→M := fun y=>(A.chart p).symm y

omit [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M] in
theorem halfPhysicalRead_range (A : ActualSpatialMetricAtlas M) (U : Set M) (p : M) :
    range (A.halfPhysicalRead U p)=(A.chart p).source∩U := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨(A.chart p).map_target y.property.1,y.property.2⟩
  · rintro ⟨hx,hu⟩
    let z := (A.chart p) x
    have ht : z∈A.halfWrittenTarget U p := by
      refine ⟨(A.chart p).map_source hx,?_⟩
      change (A.chart p).symm ((A.chart p) x)∈U
      rwa [(A.chart p).left_inv hx]
    exact ⟨⟨z,ht⟩,(A.chart p).left_inv hx⟩

omit [Nonempty M] [SecondCountableTopology M] in
theorem halfPhysicalRead_measurableAndOpen (A : ActualSpatialMetricAtlas M)
    (U : Set M) (Uo : IsOpen U) (p : M) :
    MeasurableEmbedding (A.halfPhysicalRead U p) ∧ IsOpenMap (A.halfPhysicalRead U p) := by
  let e := A.chart p
  let W := A.halfWrittenTarget U p
  let J : W→e.target := fun y=>⟨y.val,y.property.1⟩
  let V : Set e.target := {y| (y:SpaceModel)∈W}
  have Vo : IsOpen V := (A.halfWrittenTarget_open U Uo p).preimage continuous_subtype_val
  let i : W≃ₜ V :=
    { toEquiv := {toFun := fun y=>⟨J y,y.property⟩
                  invFun := fun y=>⟨y.val.val,y.property⟩
                  left_inv := fun _=>rfl
                  right_inv := fun _=>rfl}
      continuous_toFun := by
        apply Continuous.subtype_mk
        apply Continuous.subtype_mk
        exact continuous_subtype_val
      continuous_invFun := by
        apply Continuous.subtype_mk
        exact continuous_subtype_val.comp continuous_subtype_val }
  have H : A.halfPhysicalRead U p=A.physicalTargetRead p ∘ Subtype.val ∘ i := rfl
  rw [H]
  exact ⟨(A.physicalTargetRead_measurableEmbedding p).comp
    ((MeasurableEmbedding.subtype_coe Vo.measurableSet).comp i.toMeasurableEquiv.measurableEmbedding),
    (A.physicalTargetRead_open_map p).comp (Vo.isOpenMap_subtype_val.comp i.isOpenMap)⟩

def halfTargetMeasure (A : ActualSpatialMetricAtlas M) (U : Set M) (p : M) :
    Measure (A.halfWrittenTarget U p) := A.volume.comap (A.halfPhysicalRead U p)

theorem halfTargetMeasure_is_true_open_half_chart_measure (A : ActualSpatialMetricAtlas M)
    (U : Set M) (Uo : IsOpen U) (p : M) :
    (A.halfTargetMeasure U p).IsOpenPosMeasure ∧
    Measure.map (A.halfPhysicalRead U p) (A.halfTargetMeasure U p)=
      A.volume.restrict ((A.chart p).source∩U) := by
  let _ : A.volume.IsOpenPosMeasure := rest_mass_actual_atlas_volume_open_positive A
  let q := A.halfPhysicalRead U p
  obtain ⟨m,o⟩ := A.halfPhysicalRead_measurableAndOpen U Uo p
  refine ⟨⟨fun W Wo Wn=>?_⟩,?_⟩
  · change A.volume.comap q W≠0
    rw [Measure.comap_apply q m.injective (fun _ hs=>m.measurableSet_image.mpr hs)
      A.volume Wo.measurableSet]
    exact ((o W Wo).measure_pos _ (Wn.image q)).ne'
  · ext S hs
    change Measure.map q (A.volume.comap q) S=(A.volume.restrict ((A.chart p).source∩U)) S
    rw [Measure.map_apply m.measurable hs,Measure.comap_apply q m.injective
      (fun _ hs=>m.measurableSet_image.mpr hs) A.volume (m.measurable hs),
      Measure.restrict_apply hs,image_preimage_eq_inter_range,A.halfPhysicalRead_range U p]

theorem actual_physical_half_read_smaller_nonnegative_budget
    (A : ActualSpatialMetricAtlas M) (U : Set M) (Uo : IsOpen U)
    (p : M) (r : ℕ→M→ℝ) (ri : ∀ n,IntegrableOn (r n) U A.volume)
    (rp : ∀ n x,x∈U→0≤r n x)
    (rl : Tendsto (fun n=>∫ x in U,r n x ∂A.volume) atTop (𝓝 0)) :
    (∀ n,Integrable (r n ∘ A.halfPhysicalRead U p) (A.halfTargetMeasure U p)) ∧
    Tendsto (fun n=>∫ y,r n (A.halfPhysicalRead U p y) ∂(A.halfTargetMeasure U p)) atTop (𝓝 0) := by
  let q := A.halfPhysicalRead U p
  let ν := A.halfTargetMeasure U p
  have E := (A.halfTargetMeasure_is_true_open_half_chart_measure U Uo p).2
  have leq : A.volume.restrict ((A.chart p).source∩U)≤A.volume.restrict U :=
    Measure.restrict_mono inter_subset_right le_rfl
  have C (n : ℕ) : Integrable (r n) (Measure.map q ν) := E.symm ▸ (Integrable.mono_measure
    (show Integrable (r n) (A.volume.restrict U) from ri n) leq)
  have H := (A.halfPhysicalRead_measurableAndOpen U Uo p).1.measurable.aemeasurable (μ:=ν)
  have M (n : ℕ) : Integrable (r n ∘ q) ν :=
    (integrable_map_measure (C n).aestronglyMeasurable H).mp (C n)
  refine ⟨M,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds rl
    (Eventually.of_forall fun n=>integral_nonneg (fun y=>rp n _ y.property.2)) ?_⟩
  apply Eventually.of_forall
  intro n
  change (∫ y,r n (q y) ∂ν)≤_
  rw [←integral_map H (C n).aestronglyMeasurable,E]
  exact integral_mono_measure leq ((ae_restrict_mem Uo.measurableSet).mono (rp n)) (ri n)

end ActualSpatialMetricAtlas

#print axioms ActualSpatialMetricAtlas.halfPhysicalRead_measurableAndOpen
#print axioms ActualSpatialMetricAtlas.halfTargetMeasure_is_true_open_half_chart_measure
#print axioms ActualSpatialMetricAtlas.actual_physical_half_read_smaller_nonnegative_budget
end
end EMClassification.Tod3.SpinClifford