import TOD2_MP_TRUE_CAUSAL_COMPACT_SPEED_R5

/-! Integrate the true optical speed with the original physical
clock, without assuming its inverse is differentiable on the arc
or replacing the causal arc by an independently parametrized one. -/
namespace EMClassification
open Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem norm_MP_actual_scalar_clock_derivative_budget
    (f T d t:ℝ→ℝ) (a b C:ℝ)
    (F:ContinuousOn f (Icc a b)) (S:ContinuousOn T (Icc a b))
    (FD:∀x∈Ioo a b,HasDerivAt f (d x) x)
    (TD:∀x∈Ioo a b,HasDerivAt T (t x) x)
    (H:∀x∈Ioo a b,|d x|≤C*t x)
    (aB:a≤b) :
    |f b-f a|≤C*(T b-T a) := by
  have L : MonotoneOn (fun x=>C*T x-f x) (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b) ((continuousOn_const.mul S).sub F)
    · rw [interior_Icc]
      intro x X
      exact (((TD x X).const_mul C).sub (FD x X)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x X
      change 0≤deriv ((fun y=>C*T y)-f) x
      rw [(((TD x X).const_mul C).sub (FD x X)).deriv]
      linarith only [(abs_le.mp (H x X)).2]
  have R : MonotoneOn (fun x=>C*T x+f x) (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b) ((continuousOn_const.mul S).add F)
    · rw [interior_Icc]
      intro x X
      exact (((TD x X).const_mul C).add (FD x X)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x X
      change 0≤deriv ((fun y=>C*T y)+f) x
      rw [(((TD x X).const_mul C).add (FD x X)).deriv]
      linarith only [(abs_le.mp (H x X)).1]
  have La := L ⟨le_rfl,aB⟩ ⟨aB,le_rfl⟩ aB
  have Ra := R ⟨le_rfl,aB⟩ ⟨aB,le_rfl⟩ aB
  exact abs_le.mpr ⟨by linarith only [Ra],by linarith only [La]⟩

theorem norm_MP_actual_spatial_clock_derivative_budget
    (γ:ℝ→Spatial) (v:ℝ→Spatial) (T t:ℝ→ℝ) (a b:ℝ)
    (G:ContinuousOn γ (Icc a b)) (S:ContinuousOn T (Icc a b))
    (GD:∀x∈Ioo a b,HasDerivAt γ (v x) x)
    (TD:∀x∈Ioo a b,HasDerivAt T (t x) x)
    (H:∀x∈Ioo a b,‖v x‖≤t x)
    (aB:a≤b) :
    ‖γ b-γ a‖≤T b-T a := by
  have B (i:Fin 3) : |γ b i-γ a i|≤T b-T a := by
    have Xi : ContinuousOn (fun s=>γ s i) (Icc a b) := (continuous_apply i).comp_continuousOn G
    have Xd (x:ℝ) (X:x∈Ioo a b) : HasDerivAt (fun s=>γ s i) (v x i) x :=
      (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 3=>ℝ) i).hasFDerivAt.comp_hasDerivAt x (GD x X)
    have Xv (x:ℝ) (X:x∈Ioo a b) : |v x i|≤1*t x := by
      rw [one_mul]
      have A : |v x i|≤‖v x‖ := by
        simpa only [Real.norm_eq_abs] using (pi_norm_le_iff_of_nonneg (norm_nonneg (v x))).1
          (show ‖v x‖≤‖v x‖ from le_rfl) i
      exact A.trans (H x X)
    simpa only [one_mul] using norm_MP_actual_scalar_clock_derivative_budget
      (fun s=>γ s i) T (fun x=>v x i) t a b 1 Xi S Xd TD Xv aB
  have E : 0≤T b-T a := (abs_nonneg _).trans (B 0)
  apply (pi_norm_le_iff_of_nonneg E).2
  intro i
  exact B i

end
end EMClassification
#print axioms EMClassification.norm_MP_actual_scalar_clock_derivative_budget
#print axioms EMClassification.norm_MP_actual_spatial_clock_derivative_budget

