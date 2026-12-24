import TOD4_SCHAUDER_NEWTON_ACTUAL_CONVOLUTION_TAIL_R3

/-! At a fixed actual receiving point, uniform source approximation
on a common compact support converges through any locally integrable
kernel. This is used for the genuine Newton potential and first jets. -/
namespace EMClassification
open Set Filter MeasureTheory Metric Tod4
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem norm_actual_same_compact_kernel_point_limit
    (K:SpaceModel→ℝ) (KL:LocallyIntegrable K volume)
    (f:ℕ→SpaceModel→ℝ) (u:SpaceModel→ℝ) (S A:ℝ)
    (_A0:0≤A) (FM:∀n,Measurable (f n)) (UM:Measurable u)
    (FU:∀n x,|f n x|≤A) (UU:∀x,|u x|≤A)
    (FZ:∀n x,S<‖x‖→f n x=0) (UZ:∀x,S<‖x‖→u x=0)
    (d:ℕ→ℝ) (_d0:∀n,0≤d n) (D:Tendsto d atTop (𝓝 0))
    (L:∀n x,|f n x-u x|≤d n) (x:SpaceModel) :
    Tendsto (fun n=>∫ y,K y*f n (x-y)) atTop (𝓝 (∫ y,K y*u (x-y))) := by
  let M := closedBall (0:SpaceModel) (‖x‖+S)
  let μ := (volume:Measure SpaceModel).restrict M
  have KI : Integrable K μ := locallyIntegrable_iff.mp KL M (isCompact_closedBall _ _)
  have J (y:SpaceModel) (Y:y∉M) : S<‖x-y‖ := by
    have B : ‖x‖+S<‖y‖ := by
      simpa only [M,mem_closedBall,dist_zero_right,not_le] using Y
    have E : ‖y‖≤‖x‖+‖x-y‖ := by
      have T := norm_sub_le x (x-y)
      rwa [show x-(x-y)=y by abel] at T
    linarith only [B,E]
  let Fn := fun n y=>K y*f n (x-y)
  let U := fun y=>K y*u (x-y)
  have fi (n:ℕ) : Integrable (Fn n) μ := by
    apply (KI.abs.const_mul A).mono'
    · exact KI.aestronglyMeasurable.mul (((FM n).comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
    · apply Eventually.of_forall
      intro y
      simp only [Fn,Real.norm_eq_abs,abs_mul]
      exact (mul_le_mul_of_nonneg_left (FU n (x-y)) (abs_nonneg _)).trans_eq (mul_comm _ _)
  have ui : Integrable U μ := by
    apply (KI.abs.const_mul A).mono'
    · exact KI.aestronglyMeasurable.mul ((UM.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
    · apply Eventually.of_forall
      intro y
      simp only [U,Real.norm_eq_abs,abs_mul]
      exact (mul_le_mul_of_nonneg_left (UU (x-y)) (abs_nonneg _)).trans_eq (mul_comm _ _)
  have Z (n:ℕ) : (∫ y,Fn n y ∂μ)=∫ y,Fn n y :=
    setIntegral_eq_integral_of_ae_compl_eq_zero (ae_of_all _ (fun y hy=>by
      simp only [Fn,FZ n _ (J y hy),mul_zero]))
  have Zu : (∫ y,U y ∂μ)=∫ y,U y :=
    setIntegral_eq_integral_of_ae_compl_eq_zero (ae_of_all _ (fun y hy=>by
      simp only [U,UZ _ (J y hy),mul_zero]))
  change Tendsto (fun n=>∫ y,Fn n y) atTop (𝓝 (∫ y,U y))
  simp_rw [←Z,←Zu]
  apply Metric.tendsto_nhds.mpr
  intro ε E
  let C := ∫ y,|K y| ∂μ
  have T : Tendsto (fun n=>d n*C) atTop (𝓝 0) := by
    simpa only [zero_mul] using D.mul_const C
  filter_upwards [T (Iio_mem_nhds E)] with n h
  rw [Real.dist_eq,←integral_sub (fi n) ui]
  have W := norm_integral_le_integral_norm (μ:=μ) (Fn n-U)
  rw [Real.norm_eq_abs] at W
  refine W.trans_lt ?_
  have B := integral_mono ((fi n).sub ui).norm (KI.abs.const_mul (d n)) (fun y=>by
    rw [Real.norm_eq_abs]
    change |K y*f n (x-y)-K y*u (x-y)|≤d n*|K y|
    rw [←mul_sub,abs_mul,mul_comm (d n)]
    exact mul_le_mul_of_nonneg_left (L n (x-y)) (abs_nonneg _))
  rw [integral_const_mul] at B
  exact B.trans_lt h

end
end EMClassification
#print axioms EMClassification.norm_actual_same_compact_kernel_point_limit
