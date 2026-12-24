import DOC_ACTUAL_FLOWBOX_ACTUAL_SLICE_DATA
import DOC_ACTUAL_FLOWBOX_TRANSVERSE_DIMENSION_R2
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Composition

open Set
open scoped Manifold
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

structure ActualOrbitChartData {H : ClassificationInput (M:=M) (S:=S)}
    {x : H.outside} {i : Fin 4}
    {hi : actualFlowboxCoordinate i (H.actualFlowboxChartVelocity x) ≠ 0}
    (D : ActualOrbitSliceData H x i hi) where
  chart : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel
  source_exact : chart.source = range (fun v : D.patch => Quotient.mk
    (orbitSetoid H.flow H.outside) (H.actualFlowboxZeroSlice x i v.val))
  coord_exact : ∀ v : D.patch, chart (Quotient.mk (orbitSetoid H.flow H.outside)
    (H.actualFlowboxZeroSlice x i v.val)) = H.actualFlowboxTransverseEquiv x i hi v.val

noncomputable def ActualOrbitSliceData.toChartData
    {H : ClassificationInput (M:=M) (S:=S)} {x : H.outside} {i : Fin 4}
    {hi : actualFlowboxCoordinate i (H.actualFlowboxChartVelocity x) ≠ 0}
    (D : ActualOrbitSliceData H x i hi) : ActualOrbitChartData D := by
  let V := D.patch
  let v₀ : V := ⟨0,D.patch_zero⟩
  let _ : Nonempty V := ⟨v₀⟩
  let f : V → OrbitSpace H.flow H.outside := fun v => Quotient.mk
    (orbitSetoid H.flow H.outside) (H.actualFlowboxZeroSlice x i v.val)
  let P := D.openEmbedding.toOpenPartialHomeomorph f
  let Q := D.patch_open.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    (Subtype.val : V → (actualFlowboxCoordinate i).ker)
  let E := (H.actualFlowboxTransverseEquiv x i hi).toHomeomorph.toOpenPartialHomeomorph
  let χ := P.symm.trans (Q.trans E)
  have hP (v : V) : P v = f v := congr_fun (D.openEmbedding.toOpenPartialHomeomorph_apply f) v
  have hsP (v : V) : v ∈ P.source := Set.mem_univ _
  have hS (v : V) : f v ∈ χ.source := by
    have hv : P v ∈ P.target := P.map_source (hsP v)
    have hleft : P.symm (P v) = v := P.left_inv (hsP v)
    change f v ∈ (P.symm.trans (Q.trans E)).source
    rw [← hP v, OpenPartialHomeomorph.trans_source]
    refine ⟨hv,?_⟩
    change P.symm (P v) ∈ (Q.trans E).source
    rw [hleft, OpenPartialHomeomorph.trans_source]
    exact ⟨Set.mem_univ _,Set.mem_univ _⟩
  have hs : χ.source = range f := by
    ext q
    constructor
    · intro hq
      change q ∈ (P.symm.trans (Q.trans E)).source at hq
      rw [OpenPartialHomeomorph.trans_source] at hq
      exact ⟨P.symm q,(hP (P.symm q)).symm.trans (P.right_inv hq.1)⟩
    · rintro ⟨v,rfl⟩
      exact hS v
  refine ⟨χ,hs,?_⟩
  intro v
  have hleft : P.symm (P v) = v := P.left_inv (hsP v)
  change χ (f v) = H.actualFlowboxTransverseEquiv x i hi v.val
  rw [← hP v]
  change (H.actualFlowboxTransverseEquiv x i hi) (P.symm (P v)).val = _
  rw [hleft]

theorem ActualOrbitChartData.center_mem
    {H : ClassificationInput (M:=M) (S:=S)} {x : H.outside} {i : Fin 4}
    {hi : actualFlowboxCoordinate i (H.actualFlowboxChartVelocity x) ≠ 0}
    {D : ActualOrbitSliceData H x i hi} (C : ActualOrbitChartData D) :
    Quotient.mk (orbitSetoid H.flow H.outside) x ∈ C.chart.source := by
  rw [C.source_exact]
  refine ⟨⟨0,D.patch_zero⟩,?_⟩
  dsimp only
  rw [H.actualFlowboxZeroSlice_zero]

theorem ActualOrbitChartData.inverse_read
    {H : ClassificationInput (M:=M) (S:=S)} {x : H.outside} {i : Fin 4}
    {hi : actualFlowboxCoordinate i (H.actualFlowboxChartVelocity x) ≠ 0}
    {D : ActualOrbitSliceData H x i hi} (C : ActualOrbitChartData D) (v : D.patch) :
    C.chart.symm (H.actualFlowboxTransverseEquiv x i hi v.val) =
      Quotient.mk (orbitSetoid H.flow H.outside) (H.actualFlowboxZeroSlice x i v.val) := by
  rw [← C.coord_exact v]
  apply C.chart.left_inv
  rw [C.source_exact]
  exact ⟨v,rfl⟩

end EMClassification

#print axioms EMClassification.ActualOrbitSliceData.toChartData
#print axioms EMClassification.ActualOrbitChartData.center_mem
#print axioms EMClassification.ActualOrbitChartData.inverse_read
