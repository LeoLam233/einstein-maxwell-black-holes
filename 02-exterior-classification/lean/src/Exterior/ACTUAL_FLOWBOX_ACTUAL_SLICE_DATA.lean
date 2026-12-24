import DOC_ACTUAL_FLOWBOX_SMOOTH_ZERO_SLICE_R2
import DOC_ACTUAL_FLOWBOX_ZERO_OPEN_IMAGE

open Set
open scoped Manifold ContDiff
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

structure ActualOrbitSliceData (H : ClassificationInput (M:=M) (S:=S))
    (x : H.outside) (i : Fin 4)
    (hi : actualFlowboxCoordinate i (H.actualFlowboxChartVelocity x) ≠ 0) where
  W : Set (ℝ × (actualFlowboxCoordinate i).ker)
  image_open : IsOpen ((H.actualFlowboxLocal x i hi) '' W)
  image_center : extChartAt STModel x.val x.val ∈ (H.actualFlowboxLocal x i hi) '' W
  image_target : (H.actualFlowboxLocal x i hi) '' W ⊆ (H.actualFlowboxLocal x i hi).target
  inverse_smooth : ContDiffOn ℝ ∞ (H.actualFlowboxLocal x i hi).symm
    ((H.actualFlowboxLocal x i hi) '' W)
  radius : ℝ
  radius_pos : 0 < radius
  patch : Set (actualFlowboxCoordinate i).ker
  patch_open : IsOpen patch
  patch_zero : 0 ∈ patch
  patch_ball : patch ⊆ Metric.ball 0 radius
  physicalBox : ∀ t ∈ Ioo (-radius) radius, ∀ v ∈ patch,
    (t,v) ∈ (H.actualFlowboxLocal x i hi).source ∧
    extChartAt STModel x.val x.val + (v : SpaceTimeModel) ∈ (extChartAt STModel x.val).target ∧
    (extChartAt STModel x.val).symm
      (extChartAt STModel x.val x.val + (v : SpaceTimeModel)) ∈ (extChartAt STModel x.val).source ∧
    (extChartAt STModel x.val).symm
      (extChartAt STModel x.val x.val + (v : SpaceTimeModel)) ∈ H.outside ∧
    H.flow.eval t ((extChartAt STModel x.val).symm
      (extChartAt STModel x.val x.val + (v : SpaceTimeModel))) ∈ (extChartAt STModel x.val).source ∧
    (t,v) ∈ W
  readback : ∀ v ∈ patch, (H.actualFlowboxZeroSlice x i v).val =
    (extChartAt STModel x.val).symm (extChartAt STModel x.val x.val + (v : SpaceTimeModel))
  orbit_injective : InjOn (fun v => Quotient.mk (orbitSetoid H.flow H.outside)
    (H.actualFlowboxZeroSlice x i v)) patch

theorem ClassificationInput.actualOrbitSliceData_nonempty
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.outside) (i : Fin 4)
    (hi : actualFlowboxCoordinate i (H.actualFlowboxChartVelocity x) ≠ 0) :
    Nonempty (ActualOrbitSliceData H x i hi) := by
  obtain ⟨W,hImg,hCtr,hT,hInv,δ,hδ,V,hV,h0,hball,hb,hr,hI⟩ :=
    H.actualFlowboxZeroSlice_smoothBox_injOn x i hi
  exact ⟨⟨W,hImg,hCtr,hT,hInv,δ,hδ,V,hV,h0,hball,hb,hr,hI⟩⟩

theorem ActualOrbitSliceData.openEmbedding
    {H : ClassificationInput (M:=M) (S:=S)} {x : H.outside} {i : Fin 4}
    {hi : actualFlowboxCoordinate i (H.actualFlowboxChartVelocity x) ≠ 0}
    (data : ActualOrbitSliceData H x i hi) :
    Topology.IsOpenEmbedding (fun v : data.patch => Quotient.mk (orbitSetoid H.flow H.outside)
      (H.actualFlowboxZeroSlice x i v.val)) := by
  let V := data.patch
  let δ := data.radius
  have hV : IsOpen V := data.patch_open
  have hδ : 0 < δ := data.radius_pos
  let e := extChartAt STModel x.val
  let A : (actualFlowboxCoordinate i).ker → SpaceTimeModel :=
    fun v => e x.val + (v : SpaceTimeModel)
  let Z : V → H.outside := fun v => H.actualFlowboxZeroSlice x i v.val
  let π := Quotient.mk (orbitSetoid H.flow H.outside)
  have ht0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ,hδ⟩
  have hA₀ : Continuous A := continuous_const.add continuous_subtype_val
  have hA : Continuous (fun v : V => A v.val) := hA₀.comp continuous_subtype_val
  have hC : Continuous (fun v : V => e.symm (A v.val)) :=
    continuousOn_univ.mp ((continuousOn_extChartAt_symm x.val).comp hA.continuousOn
      (fun v _ => (data.physicalBox 0 ht0 v.val v.property).2.1))
  have hZ : Continuous Z := by
    apply continuous_induced_rng.mpr
    have hread : (Subtype.val ∘ Z) = fun v : V => e.symm (A v.val) := by
      funext v
      exact data.readback v.val v.property
    exact hread.symm ▸ hC
  have hπ : Continuous π := H.actualOutsideOrbitOpenProjection.continuous
  have hInj : Function.Injective (π ∘ Z) := by
    intro v w hvw
    exact Subtype.ext (data.orbit_injective v.property w.property hvw)
  have hOpen : IsOpenMap (π ∘ Z) := by
    intro W hW
    let O : Set (actualFlowboxCoordinate i).ker := Subtype.val '' W
    have hO : IsOpen O := hV.isOpenEmbedding_subtypeVal.isOpenMap _ hW
    have hOV : O ⊆ V := by
      rintro _ ⟨v,_,rfl⟩
      exact v.property
    have hopen := H.actualFlowboxZeroSlice_isOpen_image x i hi hδ hO
      (fun t ht v hv => ⟨(data.physicalBox t ht v (hOV hv)).1,
        (data.physicalBox t ht v (hOV hv)).2.2.2.2.1⟩)
      (fun v hv => data.readback v (hOV hv))
    change IsOpen ((fun v : V => Quotient.mk (orbitSetoid H.flow H.outside)
      (H.actualFlowboxZeroSlice x i v.val)) '' W)
    simpa only [O, image_image] using hopen
  exact Topology.isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨hπ.comp hZ,hInj,hOpen⟩
end EMClassification

#print axioms EMClassification.ActualOrbitSliceData
#print axioms EMClassification.ClassificationInput.actualOrbitSliceData_nonempty
#print axioms EMClassification.ActualOrbitSliceData.openEmbedding
