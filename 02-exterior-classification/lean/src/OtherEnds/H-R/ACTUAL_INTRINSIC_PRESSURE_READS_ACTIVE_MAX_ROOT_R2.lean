import TOD6_OTHER_END_ACTUAL_INTRINSIC_PRESSURE_PAYS_TIE_ROOM_VALUES_R2
import TOD6_OTHER_END_ACTUAL_MAX_ROOT_EXACT_ACTIVE_CONSTRAINTS
open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

/-- The original pressure at one actual root is the value of the
later sheet, or the common value at a true tie. The inactive signed
constraint stays strictly positive and is discarded only in that germ. -/
theorem other_end_actual_intrinsic_pressure_reads_active_max_root
    {M : Type*} [TopologicalSpace M] (j : SpaceModel → M)
    (x e d : SpaceModel) (L : Filter M)
    (I : SpaceModel → Matrix Ix3 Ix3 ℝ) (U : SpaceModel → SpaceModel)
    (hj : ContinuousAt j x) (P : ℝ) (hP : OtherEndWrittenInwardPressureAt j x e L I U P)
    (A : Set M) (f g : SpaceModel → ℝ) (hL : 𝓝[A] (j x) = L)
    (hSign : ∀ᶠ y in 𝓝 x, j y ∈ A ↔ (0 < f y ∧ 0 < g y))
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hI₁ : 0 < fderiv ℝ f x d) (hI₂ : 0 < fderiv ℝ g x d) (s t : ℝ)
    (hLt : t < s → f x = 0 ∧ 0 < g x)
    (hGt : s < t → 0 < f x ∧ g x = 0)
    (hEq : s = t → f x = 0 ∧ g x = 0) :
    P = if 0 ≤ s-t then otherEndWrittenInwardPairing I f U x
      else otherEndWrittenInwardPairing I g U x := by
  rcases lt_trichotomy s t with h|h|h
  · rw [ite_eq_right (not_le.mpr (sub_neg.mpr h))]
    have hfG := other_end_actual_active_constraint_germ_drops_strictly_inactive x
      (j ⁻¹' A) g f (hSign.mono fun _ h => h.trans and_comm)
      hf.continuousAt (hGt h).1
    have hW := other_end_actual_ordinary_one_written_pressure_is_valid_in_cap j x d I U
      A g (hGt h).2 hg hI₂ hfG
    rw [hL] at hW
    exact other_end_actual_written_inward_pressure_independent_of_local_direction
      j x e d L I U hj P _ hP hW
  · rw [ite_eq_left (sub_nonneg.mpr h.ge)]
    exact (other_end_actual_intrinsic_pressure_pays_two_room_values_at_tie
      j x e d L I U hj P hP A f g hL hSign (hEq h).1 (hEq h).2 hf hg hI₁ hI₂).1.symm
  · rw [ite_eq_left (sub_nonneg.mpr h.le)]
    have hgF := other_end_actual_active_constraint_germ_drops_strictly_inactive x
      (j ⁻¹' A) f g hSign hg.continuousAt (hLt h).2
    have hW := other_end_actual_ordinary_one_written_pressure_is_valid_in_cap j x d I U
      A f (hLt h).1 hf hI₁ hgF
    rw [hL] at hW
    exact other_end_actual_written_inward_pressure_independent_of_local_direction
      j x e d L I U hj P _ hP hW

end
end EMClassification
#print axioms EMClassification.other_end_actual_intrinsic_pressure_reads_active_max_root
