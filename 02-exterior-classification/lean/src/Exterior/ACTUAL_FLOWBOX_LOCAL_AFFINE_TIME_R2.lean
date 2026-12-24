import DOC_ACTUAL_FLOWBOX_SATURATED_EMBEDDING_R2
import DOC_ACTUAL_FLOWBOX_TRANSLATED_INVERSE_R2

open Set
open scoped Manifold ContDiff Topology
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

noncomputable def ActualOrbitSliceData.localAffineTime
    {H : ClassificationInput (M:=M) (S:=S)} {x : H.outside} {i : Fin 4}
    {hi : actualFlowboxCoordinate i (H.actualFlowboxChartVelocity x) ≠ 0}
    (D : ActualOrbitSliceData H x i hi) (y : M) : ℝ := by
  classical
  exact if h : y ∈ range (fun a : ℝ × D.patch => (D.saturatedMap a).val) then
    (Classical.choose h).1 else 0

theorem ActualOrbitSliceData.localAffineTime_at
    {H : ClassificationInput (M:=M) (S:=S)} {x : H.outside} {i : Fin 4}
    {hi : actualFlowboxCoordinate i (H.actualFlowboxChartVelocity x) ≠ 0}
    (D : ActualOrbitSliceData H x i hi) (a : ℝ × D.patch) :
    D.localAffineTime (D.saturatedMap a).val = a.1 := by
  classical
  let h : (D.saturatedMap a).val ∈ range (fun b : ℝ × D.patch => (D.saturatedMap b).val) :=
    ⟨a,rfl⟩
  unfold localAffineTime
  rw [dite_eq_left h]
  exact congrArg Prod.fst (D.saturatedMap_injective (Subtype.ext (Classical.choose_spec h)))

theorem ActualOrbitSliceData.localAffineTime_shift
    {H : ClassificationInput (M:=M) (S:=S)} {x : H.outside} {i : Fin 4}
    {hi : actualFlowboxCoordinate i (H.actualFlowboxChartVelocity x) ≠ 0}
    (D : ActualOrbitSliceData H x i hi) (a : ℝ × D.patch) (τ : ℝ) :
    D.localAffineTime (H.flow.eval τ (D.saturatedMap a).val) =
      τ + D.localAffineTime (D.saturatedMap a).val := by
  have he : H.flow.eval τ (D.saturatedMap a).val = (D.saturatedMap (τ + a.1,a.2)).val := by
    change H.flow.eval τ (H.flow.eval a.1 (H.actualFlowboxZeroSlice x i a.2.val).val) =
      H.flow.eval (τ + a.1) (H.actualFlowboxZeroSlice x i a.2.val).val
    rw [H.flow.add]
  rw [he,D.localAffineTime_at,D.localAffineTime_at]

theorem ActualOrbitSliceData.localAffineTime_contMDiffOn
    {H : ClassificationInput (M:=M) (S:=S)} {x : H.outside} {i : Fin 4}
    {hi : actualFlowboxCoordinate i (H.actualFlowboxChartVelocity x) ≠ 0}
    (D : ActualOrbitSliceData H x i hi) :
    ContMDiffOn STModel RModel ∞ D.localAffineTime
      (range (fun a : ℝ × D.patch => (D.saturatedMap a).val)) := by
  intro y hy
  obtain ⟨a,ha⟩ := hy
  let E : ℝ × D.patch → M := fun b => (D.saturatedMap b).val
  let B : Set (ℝ × D.patch) := (fun b : ℝ × D.patch => b.1-a.1) ⁻¹' Ioo (-D.radius) D.radius
  have hB : IsOpen B := isOpen_Ioo.preimage (continuous_fst.sub continuous_const)
  have haB : a ∈ B := by
    change a.1-a.1 ∈ Ioo (-D.radius) D.radius
    rw [sub_self]
    exact ⟨neg_lt_zero.mpr D.radius_pos,D.radius_pos⟩
  have hE : IsOpenMap E :=
    H.actualOutside_isOpen.isOpenEmbedding_subtypeVal.isOpenMap.comp D.saturatedMap_isOpenMap
  obtain ⟨U,hU,u,hu,hread⟩ := D.translated_inverse_smooth a.1
  let V := E '' B
  have hyV : y ∈ V := ⟨a,haB,ha⟩
  have hV : IsOpen V := hE _ hB
  have hsub : V ⊆ U := by
    rintro _ ⟨b,hb,rfl⟩
    exact (hread b hb).1
  have hd : ContMDiffAt STModel 𝓘(ℝ,ℝ × (actualFlowboxCoordinate i).ker) ∞ u y :=
    hu.contMDiffAt (hU.mem_nhds (hsub hyV))
  have ht : ContMDiffAt STModel RModel ∞ (fun z => a.1 + (u z).1) y := by
    have hf : ContMDiff 𝓘(ℝ,ℝ × (actualFlowboxCoordinate i).ker) RModel ∞
        (Prod.fst : ℝ × (actualFlowboxCoordinate i).ker → ℝ) :=
      contMDiff_iff_contDiff.mpr contDiff_fst
    exact contMDiffAt_const.add (hf.contMDiffAt.comp y hd)
  have he : D.localAffineTime =ᶠ[𝓝 y] fun z => a.1 + (u z).1 := by
    filter_upwards [hV.mem_nhds hyV] with z hz
    obtain ⟨b,hb,rfl⟩ := hz
    change D.localAffineTime (D.saturatedMap b).val = a.1 + (u (D.saturatedMap b).val).1
    rw [D.localAffineTime_at,(hread b hb).2]
    dsimp only
    ring
  exact (ht.congr_of_eventuallyEq he).contMDiffWithinAt

end EMClassification

#print axioms EMClassification.ActualOrbitSliceData.localAffineTime_at
#print axioms EMClassification.ActualOrbitSliceData.localAffineTime_shift
#print axioms EMClassification.ActualOrbitSliceData.localAffineTime_contMDiffOn
