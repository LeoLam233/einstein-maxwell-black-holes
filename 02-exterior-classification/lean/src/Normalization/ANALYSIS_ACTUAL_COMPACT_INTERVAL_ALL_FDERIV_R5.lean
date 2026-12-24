import TOD2_NORM_ANALYSIS_ACTUAL_COMPACT_INTERVAL_FIRST_FDERIV_R4

/-! Iterating the same dominated parameter derivative proves full
smoothness for an actual compact radial segment, without a common
artificial global extension of its written field. -/
namespace EMClassification
open Set Filter MeasureTheory Metric
open scoped ContDiff Topology Interval
noncomputable section
set_option autoImplicit false

theorem gnc_actual_smooth_parameter_integral_finite_orders
    (n:ℕ) :
    ∀ (F:Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (K:SpaceTimeModel×ℝ→F) (U:Set SpaceTimeModel) (_o:IsOpen U),
      (∀y∈U,∀t∈Icc (0:ℝ) 1,ContDiffAt ℝ ∞ K (y,t)) →
      ContDiffOn ℝ (n:WithTop ℕ∞) (fun y=>∫ t in (0:ℝ)..1,K (y,t)) U := by
  induction n with
  | zero =>
    intro F _ _ _ K U o H
    simpa only [Nat.cast_zero,contDiffOn_zero] using
      (show ContinuousOn (fun y=>∫ t in (0:ℝ)..1,K (y,t)) U from
        fun x X=>(gnc_actual_smooth_parameter_integral_first_fderiv K U o H x X).continuousAt.continuousWithinAt)
  | succ n step =>
    intro F _ _ _ K U o H
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen o]
    refine ⟨fun x X=>(gnc_actual_smooth_parameter_integral_first_fderiv K U o H x X).differentiableAt.differentiableWithinAt,
      by simp,?_⟩
    let K₁:=gncActualParametricLeftFDeriv K
    have S : ∀ y∈U,∀t∈Icc (0:ℝ) 1,ContDiffAt ℝ ∞ K₁ (y,t) := fun y Y t T=>
      gnc_actual_joint_smooth_left_FDeriv K (y,t) (H y Y t T)
    have Q := step (SpaceTimeModel→L[ℝ]F) K₁ U o S
    apply Q.congr
    intro x X
    exact (gnc_actual_smooth_parameter_integral_first_fderiv K U o H x X).fderiv

theorem gnc_actual_smooth_parameter_integral_on_open
    {F:Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (K:SpaceTimeModel×ℝ→F) (U:Set SpaceTimeModel) (o:IsOpen U)
    (H:∀y∈U,∀t∈Icc (0:ℝ) 1,ContDiffAt ℝ ∞ K (y,t)) :
    ContDiffOn ℝ ∞ (fun y=>∫ t in (0:ℝ)..1,K (y,t)) U := by
  rw [contDiffOn_infty]
  intro n
  exact gnc_actual_smooth_parameter_integral_finite_orders n F K U o H

end
end EMClassification
#print axioms EMClassification.gnc_actual_smooth_parameter_integral_finite_orders
#print axioms EMClassification.gnc_actual_smooth_parameter_integral_on_open
