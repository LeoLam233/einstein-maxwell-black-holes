import TOD4_TOD5_S1_ACTUAL_LABELLED_CLOSURE_RECOVERS_FREQUENT_SAME_ORIGINAL_GERM_CONTACT_R2
import TOD4_TOD5_S1_ACTUAL_ORIGINAL_CHRONOLOGY_STRATA_AND_SELECTED_EPIGRAPH

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- The old side occupies the true retained exterior germ, and
the chosen label is outside the separated old cut closure.
This open band may include a genuine collapsed corner label. -/
def actualS1OriginalLabelledOldSideBand (H : ClassificationInput (M:=M) (S:=S))
    (a : H.outside) (P : Set H.outside) : Set (ActualS1OriginalLabel H) :=
  OriginalExteriorSideGerm.germOpen ((Subtype.val : H.outside→M) '' P) ∩
    (closure (actualS1OriginalInteriorLabels H (H.cutComponent a)))ᶜ

theorem ClassificationInput.actualS1_actual_labelled_old_side_band_is_open
    (H : ClassificationInput (M:=M) (S:=S)) (a : H.outside) (P : Set H.outside) (Po : IsOpen P) :
    IsOpen (actualS1OriginalLabelledOldSideBand H a P) :=
  (OriginalExteriorSideGerm.isOpen_germ _ (H.actualOutside_isOpen.isOpenMap_subtype_val _ Po)).inter
    isClosed_closure.isOpen_compl

/-- On the weak support, a true old-future band permits only
the past face or the collapsed corner; dually for the old
past band. A collapsed endpoint therefore cannot touch the
wrong ordinary face by changing label. -/
theorem ClassificationInput.actualS1_old_side_bands_exclude_the_opposite_true_ordinary_chronology
    (H : ClassificationInput (M:=M) (S:=S)) (a : H.outside) (S0 : ActualS1RetainedOriginalSides H a)
    (l : ActualS1OriginalLabel H) (G : l∈actualS1OriginalLabelledWeakSupport H a S0) :
    (l∈actualS1OriginalLabelledOldSideBand H a S0.future→
      l.point∉chronoFuture H.g H.timeDirection H.saturatedEnd) ∧
    (l∈actualS1OriginalLabelledOldSideBand H a S0.past→
      l.point∉chronoPast H.g H.timeDirection H.saturatedEnd) := by
  let P := chronoPast H.g H.timeDirection H.saturatedEnd
  let F := chronoFuture H.g H.timeDirection H.saturatedEnd
  have po : IsOpen P := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨z,Z,X⟩
    have U := chronologyActualPoint_pastOpen H.g H.g_smooth H.lorentz H.timeDirection
      H.direction_continuous H.timelike_direction z
    exact Filter.mem_of_superset (U.mem_nhds X) (fun q Q=>⟨z,Z,Q⟩)
  have fo : IsOpen F := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨z,Z,X⟩
    have U := chronologyActualPoint_futureOpen H.g H.g_smooth H.lorentz H.timeDirection
      H.direction_continuous H.timelike_direction z
    exact Filter.mem_of_superset (U.mem_nhds X) (fun q Q=>⟨z,Z,Q⟩)
  have nP (A : l.point∈H.HplusClosed) (B : l.point∈P) : False :=
    (show l.point∈closure P\interior P from A).2 (po.interior_eq.symm ▸ B)
  have nF (A : l.point∈H.HminusClosed) (B : l.point∈F) : False :=
    (show l.point∈closure F\interior F from A).2 (fo.interior_eq.symm ▸ B)
  have D : Disjoint ((Subtype.val : H.outside→M) '' S0.past)
      ((Subtype.val : H.outside→M) '' S0.future) := by
    apply Set.disjoint_left.mpr
    rintro q ⟨x,X,rfl⟩ ⟨y,Y,E⟩
    exact Set.disjoint_left.mp S0.disjoint X (Subtype.ext E ▸ Y)
  constructor
  · intro N X
    rcases G with ((cut|plus)|minus)|both
    · exact N.2 cut
    · have E := H.actualS1_labelled_closure_forces_frequent_same_original_germ_contact S0.past l plus.2
      obtain ⟨q,P,F⟩ := (E.and_eventually N.1).exists
      exact Set.disjoint_left.mp D P F
    · exact nF minus.1 X
    · exact nF both.2 X
  · intro N X
    rcases G with ((cut|plus)|minus)|both
    · exact N.2 cut
    · exact nP plus.1 X
    · have E := H.actualS1_labelled_closure_forces_frequent_same_original_germ_contact S0.future l minus.2
      obtain ⟨q,F,P⟩ := (E.and_eventually N.1).exists
      exact Set.disjoint_left.mp D P F
    · exact nP both.1 X

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_actual_labelled_old_side_band_is_open
#print axioms EMClassification.ClassificationInput.actualS1_old_side_bands_exclude_the_opposite_true_ordinary_chronology
