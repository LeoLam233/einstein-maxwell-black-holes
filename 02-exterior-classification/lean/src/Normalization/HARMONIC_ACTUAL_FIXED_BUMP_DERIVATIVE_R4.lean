import TOD2_NORM_HARMONIC_ACTUAL_FIXED_NEWTON_CUTOFF_R2

/-! The fixed actual bump used for all end equations has one
global first-derivative bound, proved from its actual compact
band and exact zero off it. -/
namespace EMClassification
open Set Filter Metric
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false

theorem norm_actual_harmonic_fixed_bump_derivative_uniform :
    ∃ B≥0,∀ x:SpaceModel,‖fderiv ℝ (normActualHarmonicFixedBump:SpaceModel→ℝ) x‖≤B := by
  let χ := (normActualHarmonicFixedBump : SpaceModel→ℝ)
  have χC : ContDiff ℝ ∞ χ := normActualHarmonicFixedBump.contDiff
  have DC : Continuous (fun x=>fderiv ℝ χ x) :=
    (χC.fderiv_right (m:=0) (by simp)).continuous
  obtain ⟨B,H⟩ := (isCompact_closedBall (0:SpaceModel) 2).exists_bound_of_continuousOn DC.continuousOn
  have B0 : 0≤B := (norm_nonneg _).trans (H 0 (by simp))
  refine ⟨B,B0,fun x=>?_⟩
  by_cases X : ‖x‖≤2
  · exact H x (by simpa only [mem_closedBall,dist_zero_right] using X)
  · have O : IsOpen {x:SpaceModel|2<‖x‖} := isOpen_lt continuous_const continuous_norm
    have E : χ =ᶠ[𝓝 x] (fun _:SpaceModel=>0) :=
      (show ∀ᶠ y in 𝓝 x,2<‖y‖ from O.mem_nhds (lt_of_not_ge X)).mono (fun y Y=>by
        by_contra! N
        have G : y∈Function.support χ := N
        have K : Function.support χ=ball (0:SpaceModel) 2 := normActualHarmonicFixedBump.support_eq
        rw [K,mem_ball,dist_zero_right] at G
        exact (not_lt_of_ge Y.le) G)
    change ‖fderiv ℝ χ x‖≤B
    rw [E.fderiv_eq]
    simpa using B0

end
end EMClassification
#print axioms EMClassification.norm_actual_harmonic_fixed_bump_derivative_uniform
