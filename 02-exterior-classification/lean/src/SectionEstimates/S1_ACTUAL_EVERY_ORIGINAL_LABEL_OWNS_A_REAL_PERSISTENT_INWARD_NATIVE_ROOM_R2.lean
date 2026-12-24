import TOD4_TOD5_S1_ACTUAL_EVERY_ORIGINAL_CLOSED_LABEL_HAS_ITS_OWN_SMOOTH_INWARD_NATIVE_CONSTRAINTS_R2
import TOD4_TOD5_S1_ACTUAL_ONE_TRUE_INWARD_CONSTRAINT_ROOM_PERSISTS_AT_NEARBY_ORIGINAL_LABELS_R2

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- At every label in its open branch window, this actual fixed
native vector points strictly inward at every active original
face read by the same incident constraints. -/
structure ActualS1OriginalInwardLabelRoom
    (H : ClassificationInput (M:=M) (S:=S))
    (l : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)) where
  U : Set (OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))
  Uo : IsOpen U
  center : l∈U
  d : Bool→SpaceTimeModel→ℝ
  u : SpaceTimeModel
  η : ℝ
  η0 : 0<η
  reads : ∀ k∈U,
    let e := extChartAt STModel l.point
    k.point∈e.source ∧ k.germ=𝓝[{y | ∀ i,0<d i (e y)}] k.point ∧
      ∀ i,ContDiffAt ℝ 1 (d i) (e k.point) ∧ 0≤d i (e k.point) ∧
        (d i (e k.point)=0→η≤fderiv ℝ (d i) (e k.point) u)

variable [MeasurableSpace M] [BorelSpace M]

/-- The uniform label room comes from the true H input, including
both possible labelled corner faces, not from additional charts. -/
theorem ClassificationInput.actualS1_every_label_has_its_own_actual_persistent_inward_native_room
    (H : ClassificationInput (M:=M) (S:=S))
    (l : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)) :
    Nonempty (ActualS1OriginalInwardLabelRoom H l) := by
  let e := extChartAt STModel l.point
  let z := e l.point
  obtain ⟨f,g,u,L,fS,gS,f0,g0,df,dg⟩ :=
    H.actualS1_every_original_label_admits_smooth_native_inward_constraints_on_the_same_branch l
  let d := fun b : Bool=>if b then f else g
  have fD : ContDiffAt ℝ 1 f z := fS.of_le (by simp)
  have gD : ContDiffAt ℝ 1 g z := gS.of_le (by simp)
  have G : l.germ=𝓝[{y : M | ∀ i,0<d i (e y)}] l.point := by
    have E : {y : M | ∀ i,0<d i (e y)}={y : M | 0<f (e y)∧0<g (e y)} := by
      ext y
      refine ⟨fun Y=>?_,fun Y i=>?_⟩
      · exact ⟨Y true,Y false⟩
      · cases i
        · exact Y.2
        · exact Y.1
    rwa [E]
  have DS (i : Bool) : ContDiffAt ℝ 1 (d i) z := by
    cases i
    · exact gD
    · exact fD
  have D0 (i : Bool) : 0≤d i z := by
    cases i
    · exact g0
    · exact f0
  have R (i : Bool) : d i z=0→0<fderiv ℝ (d i) z u := by
    cases i
    · exact dg
    · exact df
  obtain ⟨O,η,Oo,Ol,η0,read⟩ := H.actualS1_original_native_inward_room_and_constraints_persist_at_all_nearby_same_side_labels
    l d u G DS D0 R
  exact ⟨⟨O,Oo,Ol,d,u,η,η0,read⟩⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_every_label_has_its_own_actual_persistent_inward_native_room
