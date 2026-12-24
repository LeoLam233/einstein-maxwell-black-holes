import C30RSeatSpin.OriginalPhysicalTheActualCircleArcMarkingExtendsItsIntervalIdentificationThroughItsOwnMissingPointR2

/-! An actual compact nondegenerate arc cannot fill its round rim.
Deleting the image of its actual midpoint would otherwise split the
genuine punctured real-line model into two pieces. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Filter Metric Topology OnePoint
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem every_actual_continuous_injective_nondegenerate_closed_interval_in_the_round_rim_has_a_missing_physical_point
    {a b : ℝ} (ab : a<b) (u : Icc a b→ActualAngularDiskRim)
    (uc : Continuous u) (ui : Injective u) :
    ∃ z : ActualAngularDiskRim,z∉range u := by
  classical
  by_contra! all
  letI : CompactSpace ↥(Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  let E := (show Continuous (Equiv.ofBijective u ⟨ui,fun z=>all z⟩) from uc).homeoOfEquivCompactToT2
  let m := (a+b)/2
  have am : a<m := by dsimp [m]; linarith only [ab]
  have mb : m<b := by dsimp [m]; linarith only [ab]
  let c : Icc a b := ⟨m,am.le,mb.le⟩
  let lo : Icc a b := ⟨a,le_rfl,ab.le⟩
  let hi : Icc a b := ⟨b,ab.le,le_rfl⟩
  obtain ⟨H,inf⟩ := the_actual_round_rim_is_the_one_point_compactification_of_its_real_line_with_the_given_physical_point_at_infinity (E c)
  let f (t : ℝ) := (E.symm (H (t:OnePoint ℝ))).val
  have fc : Continuous f := continuous_subtype_val.comp (E.symm.continuous.comp
    (H.continuous.comp OnePoint.isOpenEmbedding_coe.continuous))
  have cut : ∀t,f t≠m := by
    intro t hit
    have same : E.symm (H (t:OnePoint ℝ))=c := Subtype.ext hit
    have eq := congrArg E same
    rw [E.apply_symm_apply,←inf] at eq
    have h := H.injective eq
    have neq : (t:OnePoint ℝ)≠∞ := by simp
    exact neq h
  have takes (j : Icc a b) (ne : j≠c) : j.val∈range f := by
    obtain ⟨s,eq⟩ := H.surjective (E j)
    have sf : s≠∞ := by
      intro h
      rw [h,inf] at eq
      exact ne (E.injective eq.symm)
    have inside : s∈({∞}:Set (OnePoint ℝ))ᶜ := sf
    rw [OnePoint.compl_infty] at inside
    obtain ⟨r,rread⟩ := inside
    refine ⟨r,?_⟩
    change (E.symm (H (r:OnePoint ℝ))).val=j.val
    rw [rread,eq,E.symm_apply_apply]
  have below : a∈range f := takes lo (fun eq=>am.ne (congrArg Subtype.val eq))
  have above : b∈range f := takes hi (fun eq=>mb.ne (congrArg Subtype.val eq).symm)
  have cover : range f⊆Iio m∪Ioi m := by
    rintro _ ⟨x,rfl⟩
    exact (lt_or_gt_of_ne (cut x)).elim Or.inl Or.inr
  have dis : Disjoint (Iio m) (Ioi m) := Set.disjoint_left.mpr (by
    intro x h k
    have a : x<m := h
    have b : m<x := k
    exact not_lt_of_ge b.le a)
  have onlyLeft := (isPreconnected_range fc).subset_left_of_subset_union
    isOpen_Iio isOpen_Ioi dis cover ⟨a,below,am⟩
  exact (not_lt_of_ge mb.le) (onlyLeft above)

#print axioms every_actual_continuous_injective_nondegenerate_closed_interval_in_the_round_rim_has_a_missing_physical_point
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
