import DOC_ACTUAL_FLOWBOX_FIXED_SLICE_CHART
import DOC_ACTUAL_ORIGINAL_ORBIT_TOPOLOGY_R2

open Set
open scoped Manifold
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

noncomputable def ActualOrbitSliceData.saturatedMap
    {H : ClassificationInput (M:=M) (S:=S)} {x : H.outside} {i : Fin 4}
    {hi : actualFlowboxCoordinate i (H.actualFlowboxChartVelocity x) ≠ 0}
    (D : ActualOrbitSliceData H x i hi) (a : ℝ × D.patch) : H.outside :=
  restrictedOrbitFlow H.flow H.outside (fun t _ hy => H.outside_stationary t hy) a.1
    (H.actualFlowboxZeroSlice x i a.2.val)

theorem ActualOrbitSliceData.saturatedMap_projection
    {H : ClassificationInput (M:=M) (S:=S)} {x : H.outside} {i : Fin 4}
    {hi : actualFlowboxCoordinate i (H.actualFlowboxChartVelocity x) ≠ 0}
    (D : ActualOrbitSliceData H x i hi) (a : ℝ × D.patch) :
    Quotient.mk (orbitSetoid H.flow H.outside) (H.actualFlowboxZeroSlice x i a.2.val) =
    Quotient.mk (orbitSetoid H.flow H.outside) (D.saturatedMap a) :=
  Quotient.sound ⟨a.1,rfl⟩

theorem ActualOrbitSliceData.saturatedMap_injective
    {H : ClassificationInput (M:=M) (S:=S)} {x : H.outside} {i : Fin 4}
    {hi : actualFlowboxCoordinate i (H.actualFlowboxChartVelocity x) ≠ 0}
    (D : ActualOrbitSliceData H x i hi) :
    Function.Injective D.saturatedMap := by
  rintro ⟨t,v⟩ ⟨s,w⟩ h
  have hp : Quotient.mk (orbitSetoid H.flow H.outside) (H.actualFlowboxZeroSlice x i v.val) =
      Quotient.mk (orbitSetoid H.flow H.outside) (H.actualFlowboxZeroSlice x i w.val) :=
    (D.saturatedMap_projection (t,v)).trans
      ((congrArg (Quotient.mk (orbitSetoid H.flow H.outside)) h).trans
        (D.saturatedMap_projection (s,w)).symm)
  have eq : v = w := Subtype.ext (D.orbit_injective v.property w.property hp)
  subst w
  have hflow : H.flow.eval t (H.actualFlowboxZeroSlice x i v.val).val =
      H.flow.eval s (H.actualFlowboxZeroSlice x i v.val).val :=
    congrArg Subtype.val h
  have returnTime : H.flow.eval (t-s) (H.actualFlowboxZeroSlice x i v.val).val =
      (H.actualFlowboxZeroSlice x i v.val).val := by
    rw [sub_eq_add_neg, add_comm t, H.flow.add, hflow, ← H.flow.add, neg_add_cancel, H.flow.zero]
  have ts : t = s := sub_eq_zero.mp
    (H.actualStationaryAction_free (H.actualFlowboxZeroSlice x i v.val) (t-s) returnTime)
  exact Prod.ext ts rfl

theorem ActualOrbitChartData.saturatedMap_range
    {H : ClassificationInput (M:=M) (S:=S)} {x : H.outside} {i : Fin 4}
    {hi : actualFlowboxCoordinate i (H.actualFlowboxChartVelocity x) ≠ 0}
    {D : ActualOrbitSliceData H x i hi} (C : ActualOrbitChartData D) :
    range D.saturatedMap = (Quotient.mk (orbitSetoid H.flow H.outside)) ⁻¹' C.chart.source := by
  ext y
  rw [mem_preimage,C.source_exact]
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨a.2,D.saturatedMap_projection a⟩
  · rintro ⟨v,hv⟩
    obtain ⟨t,ht⟩ := Quotient.exact hv
    exact ⟨(t,v),Subtype.ext ht⟩

end EMClassification

#print axioms EMClassification.ActualOrbitSliceData.saturatedMap
#print axioms EMClassification.ActualOrbitSliceData.saturatedMap_injective
#print axioms EMClassification.ActualOrbitChartData.saturatedMap_range
