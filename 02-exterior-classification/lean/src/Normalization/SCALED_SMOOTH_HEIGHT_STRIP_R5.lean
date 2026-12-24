import TOD2_NORM_SMOOTH_HEIGHT_SATURATION_R7
import TOD2_NORM_ORIGINAL_TRUE_TRANSVERSE_RADIUS_R2

/-! Smooth saturation at the true radius R_s, not at a fixed
height. It is exactly the original ODE in the strict smaller strip. -/
namespace EMClassification.RadialLiftIVP
open Set Filter Function MeasureTheory
open scoped ContDiff Topology
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 3700

def normSmoothScaledHeight (R y : ℝ) : ℝ :=
  R*smoothHeightSat (y/R)

theorem norm_smooth_scaledHeight_outer_radius (R y : ℝ) (R0 : 0<R) :
    |normSmoothScaledHeight R y|≤R/2 := by
  unfold normSmoothScaledHeight
  rw [abs_mul,abs_of_pos R0]
  exact (mul_le_mul_of_nonneg_left (smoothHeightSat_cutoff_bound _) R0.le).trans_eq (by ring)

theorem norm_smooth_scaledHeight_unchanged_when_physical (R y : ℝ) (R0 : 0<R)
    (h : |y|≤R/4) : normSmoothScaledHeight R y=y := by
  unfold normSmoothScaledHeight
  have p : |y/R|≤1/4 := by
    rw [abs_div,abs_of_pos R0]
    apply (div_le_iff₀ R0).mpr
    exact h.trans_eq (by ring)
  rw [smoothHeightSat_eq_on_small_strip _ p]
  field_simp [R0.ne']

theorem norm_smooth_scaledHeight_nonexpansive (R y z : ℝ) (R0 : 0<R) :
    |normSmoothScaledHeight R y-normSmoothScaledHeight R z|≤|y-z| := by
  unfold normSmoothScaledHeight
  rw [←mul_sub,abs_mul,abs_of_pos R0]
  refine (mul_le_mul_of_nonneg_left (smoothHeightSat_nonexpansive (y/R) (z/R)) R0.le).trans_eq ?_
  rw [←sub_div,abs_div,abs_of_pos R0]
  field_simp [R0.ne']

theorem norm_smooth_scaledHeight_contDiffAt_two (R y : ℝ) (R0 : 0<R) :
    ContDiffAt ℝ (1+1) (fun p:ℝ×ℝ=>normSmoothScaledHeight p.1 p.2) (R,y) := by
  have q : ContDiffAt ℝ (1+1) (fun p:ℝ×ℝ=>p.2/p.1) (R,y) :=
    contDiffAt_snd.div contDiffAt_fst R0.ne'
  exact contDiffAt_fst.mul (smoothHeightSat_contDiff_two.contDiffAt.comp (R,y) q)

end
end EMClassification.RadialLiftIVP
#print axioms EMClassification.RadialLiftIVP.norm_smooth_scaledHeight_outer_radius
#print axioms EMClassification.RadialLiftIVP.norm_smooth_scaledHeight_unchanged_when_physical
#print axioms EMClassification.RadialLiftIVP.norm_smooth_scaledHeight_nonexpansive
#print axioms EMClassification.RadialLiftIVP.norm_smooth_scaledHeight_contDiffAt_two
