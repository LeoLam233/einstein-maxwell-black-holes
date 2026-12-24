import DOC_ACTUAL_FLOWBOX_SATURATED_MAP_R2
import DOC_ACTUAL_FLOWBOX_CENTRAL_IMAGE

open Set
open scoped Manifold
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

noncomputable def ClassificationInput.actualStationaryHomeomorph
    (H : ClassificationInput (M:=M) (S:=S)) (t : ℝ) : M ≃ₜ M where
  toFun := H.flow.eval t
  invFun := H.flow.eval (-t)
  left_inv x := by
    rw [← H.flow.add,neg_add_cancel,H.flow.zero]
  right_inv x := by
    rw [← H.flow.add,add_neg_cancel,H.flow.zero]
  continuous_toFun := (H.metric_stationary t).1.continuous
  continuous_invFun := (H.metric_stationary (-t)).1.continuous

theorem ActualOrbitSliceData.saturatedMap_continuous
    {H : ClassificationInput (M:=M) (S:=S)} {x : H.outside} {i : Fin 4}
    {hi : actualFlowboxCoordinate i (H.actualFlowboxChartVelocity x) ≠ 0}
    (D : ActualOrbitSliceData H x i hi) : Continuous D.saturatedMap := by
  let e := extChartAt STModel x.val
  let A : D.patch → SpaceTimeModel := fun v => e x.val + (v.val : SpaceTimeModel)
  let Z : D.patch → M := fun v => (H.actualFlowboxZeroSlice x i v.val).val
  have hA : Continuous A :=
    (continuous_const.add continuous_subtype_val).comp continuous_subtype_val
  have ht : (0 : ℝ) ∈ Ioo (-D.radius) D.radius := ⟨neg_lt_zero.mpr D.radius_pos,D.radius_pos⟩
  have hC : Continuous (fun v : D.patch => e.symm (A v)) :=
    continuousOn_univ.mp ((continuousOn_extChartAt_symm x.val).comp hA.continuousOn
      (fun v _ => (D.physicalBox 0 ht v.val v.property).2.1))
  have hZ₀ : Z = fun v : D.patch => e.symm (A v) :=
    funext (fun v => D.readback v.val v.property)
  have hZ : Continuous Z := hZ₀.symm ▸ hC
  apply continuous_induced_rng.mpr
  exact H.flow_smooth.continuous.comp (continuous_fst.prodMk (hZ.comp continuous_snd))

theorem ActualOrbitSliceData.saturatedMap_isOpenMap
    {H : ClassificationInput (M:=M) (S:=S)} {x : H.outside} {i : Fin 4}
    {hi : actualFlowboxCoordinate i (H.actualFlowboxChartVelocity x) ≠ 0}
    (D : ActualOrbitSliceData H x i hi) : IsOpenMap D.saturatedMap := by
  intro U hU
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨a,ha,rfl⟩
  let L := (actualFlowboxCoordinate i).ker
  let e := extChartAt STModel x.val
  let E : ℝ × D.patch → ℝ × L := Prod.map id Subtype.val
  let shift : ℝ × D.patch → ℝ × D.patch := fun u => (a.1 + u.1,u.2)
  let V : Set (ℝ × D.patch) := (Ioo (-D.radius) D.radius ×ˢ univ) ∩ shift ⁻¹' U
  let B : Set (ℝ × L) := E '' V
  let Φ : ℝ × L → M := fun u => H.flow.eval u.1 (e.symm (e x.val + (u.2 : SpaceTimeModel)))
  let g := H.actualStationaryHomeomorph a.1
  let P : Set H.outside := Subtype.val ⁻¹' (g '' (Φ '' B))
  have hshift : Continuous shift := (continuous_const.add continuous_fst).prodMk continuous_snd
  have hV : IsOpen V := (isOpen_Ioo.prod isOpen_univ).inter (hU.preimage hshift)
  have hopenId : IsOpenMap (id : ℝ → ℝ) := fun s hs => by simpa only [Set.image_id] using hs
  have hE : IsOpenMap E := hopenId.prodMap D.patch_open.isOpenEmbedding_subtypeVal.isOpenMap
  have hB : IsOpen B := hE _ hV
  have hplane : B ⊆ Ioo (-D.radius) D.radius ×ˢ D.patch := by
    rintro _ ⟨b,hb,rfl⟩
    exact ⟨hb.1.1,b.2.property⟩
  have hIm : IsOpen (Φ '' B) := D.central_image_open hB hplane
  have hP : IsOpen P := (g.isOpenMap _ hIm).preimage continuous_subtype_val
  have ht : (0 : ℝ) ∈ Ioo (-D.radius) D.radius := ⟨neg_lt_zero.mpr D.radius_pos,D.radius_pos⟩
  let b₀ : ℝ × D.patch := (0,a.2)
  have hb₀ : shift b₀ = a := Prod.ext (add_zero _) rfl
  have hV₀ : b₀ ∈ V := by
    refine ⟨⟨ht,mem_univ _⟩,?_⟩
    change shift b₀ ∈ U
    rw [hb₀]
    exact ha
  have read (b : ℝ × D.patch) : g (Φ (E b)) = (D.saturatedMap (shift b)).val := by
    change H.flow.eval a.1 (H.flow.eval b.1 (e.symm (e x.val + (b.2.val : SpaceTimeModel)))) =
      H.flow.eval (a.1 + b.1) (H.actualFlowboxZeroSlice x i b.2.val).val
    rw [D.readback b.2.val b.2.property, H.flow.add]
  have hcenter : D.saturatedMap a ∈ P := by
    refine ⟨Φ (E b₀),⟨E b₀,⟨b₀,hV₀,rfl⟩,rfl⟩,?_⟩
    simpa only [hb₀] using read b₀
  have hSub : P ⊆ D.saturatedMap '' U := by
    rintro q ⟨z,⟨w,⟨b,hb,rfl⟩,rfl⟩,hq⟩
    exact ⟨shift b,hb.2,Subtype.ext ((read b).symm.trans hq)⟩
  exact Filter.mem_of_superset (hP.mem_nhds hcenter) hSub

theorem ActualOrbitSliceData.saturatedMap_openEmbedding
    {H : ClassificationInput (M:=M) (S:=S)} {x : H.outside} {i : Fin 4}
    {hi : actualFlowboxCoordinate i (H.actualFlowboxChartVelocity x) ≠ 0}
    (D : ActualOrbitSliceData H x i hi) : Topology.IsOpenEmbedding D.saturatedMap :=
  Topology.isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨D.saturatedMap_continuous,D.saturatedMap_injective,D.saturatedMap_isOpenMap⟩

end EMClassification

#print axioms EMClassification.ClassificationInput.actualStationaryHomeomorph
#print axioms EMClassification.ActualOrbitSliceData.saturatedMap_continuous
#print axioms EMClassification.ActualOrbitSliceData.saturatedMap_isOpenMap
#print axioms EMClassification.ActualOrbitSliceData.saturatedMap_openEmbedding
