import integration_tod3.SpinActualFillingTheActualDisjointEndCollarsAddsOnlyTheirOwnMarkedCentersAndLeavesTheOriginalOrbitOpen
import integration_tod3.RecoveryActualOuterChordEstimate

/-! Every true filled topological room contains original points.
Only its one genuine spherical center is new; even arbitrarily close
to it the old points are the points in the physical punctured polar
chart, not a different copy of the end. -/
namespace EMClassification.Tod3.SpinObstruction.ActualSpinOriginalEndFilling
open Set Function Filter Topology Tod4
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {X I : Type*} [TopologicalSpace X]
  (D : ActualSpinOriginalEndFilling X I SpaceModel)

theorem actual_original_image_missing_is_exactly_the_original_new_marked_centers :
    (range D.old)ᶜ = range D.added := by
  ext z
  cases z with
  | inl x =>
    change D.old x ∉ range D.old ↔ D.old x ∈ range D.added
    constructor
    · exact fun h => (h (mem_range_self x)).elim
    · rintro ⟨i,hi⟩
      exact (D.old_ne_added x i hi.symm).elim
  | inr i =>
    change D.added i ∉ range D.old ↔ D.added i ∈ range D.added
    refine ⟨fun _ => mem_range_self i,?_⟩
    rintro _ ⟨x,h⟩
    exact D.old_ne_added x i h

theorem actual_old_points_approach_every_new_end_center_through_the_very_same_true_polar_chart :
    DenseRange D.old := by
  have keep : D.point ∈ closure ({D.point}ᶜ : Set SpaceModel) := by
    apply Metric.mem_closure_iff.mpr
    intro ε ep
    let v : SpaceModel := endUnitAxis 0
    have one : ‖v‖ = 1 := EMClassification.Tod3.Recovery.actual_recovery_end_axis_norm 0
    have nv : v ≠ 0 := norm_pos_iff.mp (one.symm ▸ zero_lt_one)
    let b := D.point + (ε/2) • v
    refine ⟨b,?_ ,?_⟩
    · intro eq
      change b = D.point at eq
      have eq₀ := congrArg (fun q : SpaceModel => q - D.point) eq
      have zero : (ε/2) • v = 0 := by
        simpa only [b,add_sub_cancel_left,sub_self] using eq₀
      exact (smul_ne_zero (ne_of_gt (half_pos ep)) nv) zero
    · rw [dist_comm,dist_eq_norm]
      change ‖D.point + (ε/2) • v - D.point‖ < ε
      rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (half_pos ep),one,mul_one]
      exact half_lt_self ep
  intro x
  cases x with
  | inl x => exact subset_closure (mem_range_self x)
  | inr i =>
    change D.added i ∈ closure (range D.old)
    rw [← D.cap_center i]
    apply mem_closure_iff.mpr
    intro U Uo hit
    obtain ⟨z,zU,nz⟩ := mem_closure_iff.mp keep ((D.cap i) ⁻¹' U)
      (Uo.preimage (D.cap_continuous i)) hit
    let z₁ : ({D.point}ᶜ : Set SpaceModel) := ⟨z,nz⟩
    exact ⟨D.cap i z,zU,⟨((D.polar i).symm z₁).val,(D.cap_off_center i z₁).symm⟩⟩

#print axioms actual_original_image_missing_is_exactly_the_original_new_marked_centers
#print axioms actual_old_points_approach_every_new_end_center_through_the_very_same_true_polar_chart
end
end EMClassification.Tod3.SpinObstruction.ActualSpinOriginalEndFilling
