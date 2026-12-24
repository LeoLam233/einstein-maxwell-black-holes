import TOD4_TOD5_S1_ACTUAL_ORIGINAL_CUT_GIVES_STRICT_CONORMAL_GERM_OF_ITS_PHYSICAL_SUBSETS_R2
import TOD4_TOD5_S1_ACTUAL_SELECTED_NORMALIZED_ORIGINAL_CORNER_KEEPS_THE_GLOBAL_OLD_SIDES_R2
import TOD6_HORIZON_ACTUAL_SEPARATED_ACTUAL_PROJECTION_COMPACT_PREIMAGE_R5

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

abbrev ActualS1OriginalLabel (H : ClassificationInput (M:=M) (S:=S)) :=
  OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)

def actualS1OriginalInteriorLabels (H : ClassificationInput (M:=M) (S:=S))
    (C : Set H.outside) : Set (ActualS1OriginalLabel H) :=
  OriginalExteriorSideGerm.point ⁻¹' ((Subtype.val : H.outside→M) '' C)

/-- The canonical support of the old weak graph in the original
separated closure. On the upper open face it can meet only the
old cut or the old past side; on the lower face, the old cut or
the old future side. The two true collapsed labels are kept
separate even when their ambient projections coincide. -/
def actualS1OriginalLabelledWeakSupport (H : ClassificationInput (M:=M) (S:=S))
    (a : H.outside) (S0 : ActualS1RetainedOriginalSides H a) : Set (ActualS1OriginalLabel H) :=
  closure (actualS1OriginalInteriorLabels H (H.cutComponent a)) ∪
  (OriginalExteriorSideGerm.point ⁻¹' H.HplusClosed ∩
    closure (actualS1OriginalInteriorLabels H S0.past)) ∪
  (OriginalExteriorSideGerm.point ⁻¹' H.HminusClosed ∩
    closure (actualS1OriginalInteriorLabels H S0.future)) ∪
  OriginalExteriorSideGerm.point ⁻¹' (H.HplusClosed ∩ H.HminusClosed)

theorem actualS1_original_labelled_weak_support_is_closed
    (H : ClassificationInput (M:=M) (S:=S)) (a : H.outside)
    (S0 : ActualS1RetainedOriginalSides H a) :
    IsClosed (actualS1OriginalLabelledWeakSupport H a S0) := by
  have P : IsClosed H.HplusClosed := isClosed_frontier
  have F : IsClosed H.HminusClosed := isClosed_frontier
  let P0 := P.preimage (OriginalExteriorSideGerm.point_continuous
    (sheets:=originalExteriorSideLabels H.outside))
  let F0 := F.preimage (OriginalExteriorSideGerm.point_continuous
    (sheets:=originalExteriorSideLabels H.outside))
  exact (((isClosed_closure.union (P0.inter isClosed_closure)).union
    (F0.inter isClosed_closure)).union
    ((P.inter F).preimage OriginalExteriorSideGerm.point_continuous))

theorem ClassificationInput.actualS1_ambient_projection_of_actual_labelled_closure_reads_same_original_ambient_closure
    (H : ClassificationInput (M:=M) (S:=S)) (C : Set H.outside) (l : ActualS1OriginalLabel H)
    (L : l∈closure (actualS1OriginalInteriorLabels H C)) :
    l.point∈closure ((Subtype.val : H.outside→M) '' C) := by
  apply mem_closure_iff_nhds.mpr
  intro V VN
  obtain ⟨q,Q,Cq⟩ := mem_closure_iff_nhds.mp L
    (OriginalExteriorSideGerm.point ⁻¹' V) (OriginalExteriorSideGerm.point_continuous.continuousAt.tendsto VN)
  exact ⟨q.point,Q,Cq⟩

/-- The new support does not thicken the old cut inside the
DOC: membership there implies membership in the original cut
component. This supplies a true strictly spacelike conormal. -/
theorem ClassificationInput.actualS1_labelled_weak_support_reads_the_old_cut_in_the_actual_exterior
    (H : ClassificationInput (M:=M) (S:=S)) (a : H.outside) (A : a∈H.cutInExterior)
    (S0 : ActualS1RetainedOriginalSides H a) (l : ActualS1OriginalLabel H)
    (L : l∈actualS1OriginalLabelledWeakSupport H a S0) (D : l.point∈H.outside) :
    (⟨l.point,D⟩ : H.outside)∈H.cutComponent a := by
  let P := chronoPast H.g H.timeDirection H.saturatedEnd
  let F := chronoFuture H.g H.timeDirection H.saturatedEnd
  have po : IsOpen P := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨z,Z,X⟩
    have O := chronologyActualPoint_pastOpen H.g H.g_smooth H.lorentz H.timeDirection
      H.direction_continuous H.timelike_direction z
    exact Filter.mem_of_superset (O.mem_nhds X) (fun q Q=>⟨z,Z,Q⟩)
  have fo : IsOpen F := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨z,Z,X⟩
    have O := chronologyActualPoint_futureOpen H.g H.g_smooth H.lorentz H.timeDirection
      H.direction_continuous H.timelike_direction z
    exact Filter.mem_of_superset (O.mem_nhds X) (fun q Q=>⟨z,Z,Q⟩)
  have dp : l.point∈P := D.1
  have df : l.point∈F := D.2
  have np : l.point∉H.HplusClosed := fun K=>((show l.point∈closure P\interior P from K).2)
    (po.interior_eq.symm ▸ dp)
  have nf : l.point∉H.HminusClosed := fun K=>((show l.point∈closure F\interior F from K).2)
    (fo.interior_eq.symm ▸ df)
  have lc : l∈closure (actualS1OriginalInteriorLabels H (H.cutComponent a)) := by
    rcases L with ((K|K)|K)|K
    · exact K
    · exact (np K.1).elim
    · exact (nf K.1).elim
    · exact (np K.1).elim
  have C := H.actualS1_ambient_projection_of_actual_labelled_closure_reads_same_original_ambient_closure _ l lc
  let x : H.outside := ⟨l.point,D⟩
  have Z : x∈closure (H.cutComponent a) := by
    apply mem_closure_iff_nhds.mpr
    intro U UN
    rw [nhds_subtype_eq_comap] at UN
    obtain ⟨W,WN,WS⟩ := mem_comap.mp UN
    obtain ⟨p,P,⟨y,Y,eq⟩⟩ := mem_closure_iff_nhds.mp C W WN
    refine ⟨y,WS ?_,Y⟩
    change y.val∈W
    rwa [eq]
  rwa [(H.cutComponent_closed a A).closure_eq] at Z

variable [T2Space M] [MeasurableSpace M] [BorelSpace M]

theorem ClassificationInput.actualS1_same_original_weak_support_is_compact_on_each_actual_closed_truncation
    (H : ClassificationInput (M:=M) (S:=S)) (a : H.outside)
    (S0 : ActualS1RetainedOriginalSides H a) (K : Set ↥(closure H.outside)) (Kc : IsCompact K) :
    IsCompact (originalActualExteriorSeparatedProjection H.outside ⁻¹' K ∩
      actualS1OriginalLabelledWeakSupport H a S0) :=
  (H.original_exterior_actual_separated_projection_compact_preimage K Kc).inter_right
    (actualS1_original_labelled_weak_support_is_closed H a S0)

end
end EMClassification
#print axioms EMClassification.actualS1_original_labelled_weak_support_is_closed
#print axioms EMClassification.ClassificationInput.actualS1_ambient_projection_of_actual_labelled_closure_reads_same_original_ambient_closure
#print axioms EMClassification.ClassificationInput.actualS1_labelled_weak_support_reads_the_old_cut_in_the_actual_exterior
#print axioms EMClassification.ClassificationInput.actualS1_same_original_weak_support_is_compact_on_each_actual_closed_truncation
