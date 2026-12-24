import TOD4_GRAPH_ACTUAL_OUTER_BALL_RAY_AVERAGING_HAAR_R3

/-! After the true affine Haar change at each t, a receiving
point can contribute only for t ≥ distance / diameter.
Integrating precisely that time wedge gives the r⁻² kernel. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff BigOperators
noncomputable section

def actualOuterHeightRayTimeWedge (L d t : ℝ) : ℝ :=
  ({t : ℝ | d≤L*t}).indicator (fun t=>d/(t^4)) t

theorem actualOuterHeight_original_time_wedge_kernel_zero_at_zero (L : ℝ) :
    (∫ t in Ioc (0:ℝ) 1, actualOuterHeightRayTimeWedge L 0 t)=0 := by
  simp [actualOuterHeightRayTimeWedge]

theorem actualOuterHeight_original_time_wedge_inverse_square
    (L d : ℝ) (L₀ : 0<L) (d₀ : 0<d) (dL : d≤L) :
    (∫ t in Ioc (0:ℝ) 1,actualOuterHeightRayTimeWedge L d t)=
      L^3/(3*d^2)-d/3 := by
  have M : MeasurableSet {t : ℝ | d≤L*t} :=
    measurableSet_le measurable_const (measurable_const.mul measurable_id)
  have E : (Ioc (0:ℝ) 1)∩{t : ℝ | d≤L*t}=Icc (d/L) 1 := by
    ext t
    constructor
    · rintro ⟨T,S⟩
      change d≤L*t at S
      exact ⟨(div_le_iff₀ L₀).2 (by simpa only [mul_comm] using S),T.2⟩
    · intro T
      exact ⟨⟨(div_pos d₀ L₀).trans_le T.1,T.2⟩,
        by change d≤L*t; simpa only [mul_comm] using (div_le_iff₀ L₀).1 T.1⟩
  unfold actualOuterHeightRayTimeWedge
  rw [setIntegral_indicator M,E,actualOuterHeight_ray_time_kernel_exact d L d₀ L₀ dL]

theorem actualOuterHeight_original_time_wedge_kernel_bound
    (L d : ℝ) (L₀ : 0<L) (d₀ : 0≤d) (dL : d≤L) (w : ℝ) (W : 0≤w) :
    (∫ t in Ioc (0:ℝ) 1,actualOuterHeightRayTimeWedge L d t*w)≤
      L^3/3*((d^2)⁻¹*w) := by
  rw [integral_mul_const]
  rcases eq_or_lt_of_le d₀ with h|h
  · rw [←h,actualOuterHeight_original_time_wedge_kernel_zero_at_zero]
    simp
  · rw [actualOuterHeight_original_time_wedge_inverse_square L d L₀ h dL]
    have E : L^3/3*((d^2)⁻¹*w)=(L^3/(3*d^2))*w := by
      field_simp [h.ne']
    rw [E]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ (div_nonneg d₀ (by norm_num))) W

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualOuterHeight_original_time_wedge_kernel_zero_at_zero
#print axioms EMClassification.Tod4.actualOuterHeight_original_time_wedge_inverse_square
#print axioms EMClassification.Tod4.actualOuterHeight_original_time_wedge_kernel_bound
