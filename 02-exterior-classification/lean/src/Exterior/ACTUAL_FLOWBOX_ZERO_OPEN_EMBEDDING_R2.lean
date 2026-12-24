import DOC_ACTUAL_FLOWBOX_ZERO_OPEN_IMAGE

open Set
open scoped Manifold
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.actualFlowboxZeroSlice_openEmbedding
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.outside) (i : Fin 4)
    (hi : actualFlowboxCoordinate i (H.actualFlowboxChartVelocity x) ≠ 0) :
    ∃ V : Set (actualFlowboxCoordinate i).ker, IsOpen V ∧ 0 ∈ V ∧
      Topology.IsOpenEmbedding (fun v : V => Quotient.mk (orbitSetoid H.flow H.outside)
        (H.actualFlowboxZeroSlice x i v.val)) := by
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (H := SpaceTimeModel) (M := M)
  let _ : LocallyCompactSpace H.outside := H.actualOutside_isOpen.locallyCompactSpace
  obtain ⟨K,hK,hKnhds⟩ := exists_compact_mem_nhds x
  obtain ⟨δ,hδ,V,hV,h0,_,hb,hr,hinj⟩ := H.actualFlowboxZeroSlice_injOn x i hi hK
    (mem_interior_iff_mem_nhds.mpr hKnhds)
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
      (fun v _ => (hb 0 ht0 v.val v.property).2.1))
  have hZ : Continuous Z := by
    apply continuous_induced_rng.mpr
    have hread : (Subtype.val ∘ Z) = fun v : V => e.symm (A v.val) := by
      funext v
      exact hr v.val v.property
    exact hread.symm ▸ hC
  have hπ : Continuous π := H.actualOutsideOrbitOpenProjection.continuous
  have hInj : Function.Injective (π ∘ Z) := by
    intro v w hvw
    exact Subtype.ext (hinj v.property w.property hvw)
  have hOpen : IsOpenMap (π ∘ Z) := by
    intro W hW
    let O : Set (actualFlowboxCoordinate i).ker := Subtype.val '' W
    have hO : IsOpen O := hV.isOpenEmbedding_subtypeVal.isOpenMap _ hW
    have hOV : O ⊆ V := by
      rintro _ ⟨v,_,rfl⟩
      exact v.property
    have hopen := H.actualFlowboxZeroSlice_isOpen_image x i hi hδ hO
      (fun t ht v hv => ⟨(hb t ht v (hOV hv)).1,(hb t ht v (hOV hv)).2.2.2.2⟩)
      (fun v hv => hr v (hOV hv))
    change IsOpen ((fun v : V => Quotient.mk (orbitSetoid H.flow H.outside)
      (H.actualFlowboxZeroSlice x i v.val)) '' W)
    simpa only [O, image_image] using hopen
  exact ⟨V,hV,h0,Topology.isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨hπ.comp hZ,hInj,hOpen⟩⟩
end EMClassification

#print axioms EMClassification.ClassificationInput.actualFlowboxZeroSlice_openEmbedding
