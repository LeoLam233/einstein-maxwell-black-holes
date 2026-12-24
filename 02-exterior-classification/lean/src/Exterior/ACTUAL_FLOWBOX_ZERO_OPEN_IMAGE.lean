import DOC_ACTUAL_FLOWBOX_ZERO_SLICE_R3
import DOC_ACTUAL_ORIGINAL_ORBIT_TOPOLOGY_R2

open Set
open scoped Manifold
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.actualFlowboxZeroSlice_isOpen_image
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.outside) (i : Fin 4)
    (hi : actualFlowboxCoordinate i (H.actualFlowboxChartVelocity x) ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) {O : Set (actualFlowboxCoordinate i).ker}
    (hO : IsOpen O)
    (hb : ∀ t ∈ Ioo (-δ) δ, ∀ v ∈ O,
      (t,v) ∈ (H.actualFlowboxLocal x i hi).source ∧
      H.flow.eval t ((extChartAt STModel x.val).symm
        (extChartAt STModel x.val x.val + (v : SpaceTimeModel))) ∈
          (extChartAt STModel x.val).source)
    (hr : ∀ v ∈ O, (H.actualFlowboxZeroSlice x i v).val =
      (extChartAt STModel x.val).symm
        (extChartAt STModel x.val x.val + (v : SpaceTimeModel))) :
    IsOpen ((fun v => Quotient.mk (orbitSetoid H.flow H.outside)
      (H.actualFlowboxZeroSlice x i v)) '' O) := by
  let e := extChartAt STModel x.val
  let L := (actualFlowboxCoordinate i).ker
  let f := H.actualFlowboxLocal x i hi
  let B : Set (ℝ × L) := Ioo (-δ) δ ×ˢ O
  let D : Set SpaceTimeModel := f '' B
  let X : Set M := e.source ∩ e ⁻¹' D
  let π := Quotient.mk (orbitSetoid H.flow H.outside)
  let Z := H.actualFlowboxZeroSlice x i
  have hread (v : L) (hv : v ∈ O) : (Z v).val =
      e.symm (e x.val + (v : SpaceTimeModel)) := hr v hv
  have hB : IsOpen B := isOpen_Ioo.prod hO
  have hBs : B ⊆ f.source := fun a ha => (hb a.1 ha.1 a.2 ha.2).1
  have hD : IsOpen D := f.isOpen_image_of_subset_source hB hBs
  have he : ContinuousOn (fun y : M => e y) e.source := continuousOn_extChartAt x.val
  have hX : IsOpen X := he.isOpen_inter_preimage (isOpen_extChartAt_source x.val) hD
  have hXp : IsOpen (π '' (Subtype.val ⁻¹' X : Set H.outside)) :=
    H.actualOutsideOrbitOpenProjection.isOpenMap _ (hX.preimage continuous_subtype_val)
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ,hδ⟩
  have heq : π '' (Subtype.val ⁻¹' X : Set H.outside) = (π ∘ Z) '' O := by
    ext q
    constructor
    · rintro ⟨y,hy,rfl⟩
      change y.val ∈ e.source ∧ e y.val ∈ D at hy
      obtain ⟨⟨t,v⟩,ha,hay⟩ := hy.2
      have hs := (hb t ha.1 v ha.2).2
      have hm : e (H.flow.eval t (Z v).val) = e y.val := by
        rw [hread v ha.2]
        change H.actualFlowboxMap x i (t,v) = e y.val
        exact (H.actualFlowboxLocal_apply x i hi (t,v)).symm.trans hay
      have hzs : H.flow.eval t (Z v).val ∈ e.source := by
        rw [hread v ha.2]
        exact hs
      have hrel : H.flow.eval t (Z v).val = y.val := e.injOn hzs hy.1 hm
      exact ⟨v,ha.2,Quotient.sound ⟨t,hrel⟩⟩
    · rintro ⟨v,hv,rfl⟩
      refine ⟨Z v,?_,rfl⟩
      change (Z v).val ∈ e.source ∧ e (Z v).val ∈ D
      have hs := (hb 0 h0 v hv).2
      refine ⟨?_, ⟨(0,v),⟨h0,hv⟩,?_⟩⟩
      · rw [hread v hv]
        simpa only [H.flow.zero] using hs
      · change (H.actualFlowboxLocal x i hi) (0,v) = e (Z v).val
        rw [H.actualFlowboxLocal_apply, hread v hv]
        change e (H.flow.eval 0 (e.symm (e x.val + (v : SpaceTimeModel)))) = _
        rw [H.flow.zero]
  change IsOpen ((π ∘ Z) '' O)
  rw [← heq]
  exact hXp
end EMClassification

#print axioms EMClassification.ClassificationInput.actualFlowboxZeroSlice_isOpen_image
