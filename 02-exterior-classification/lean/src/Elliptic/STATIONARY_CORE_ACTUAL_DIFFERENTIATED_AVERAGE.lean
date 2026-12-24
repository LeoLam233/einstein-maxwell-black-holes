import TOD4_STATIONARY_CORE_AVERAGE_STRICT_TEMPORAL_R3
import TOD2_NORM_ANALYSIS_ACTUAL_COMPACT_INTERVAL_FIRST_FDERIV_R4

/-! Differentiate the *same* smooth compact-tube time average in
a fixed original spacetime chart. Its differential is the physical
Bochner sum of the original temporal covectors, with no new clock. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory ContinuousLinearMap
open scoped Topology ContDiff Interval
noncomputable section

abbrev ActualTimeChartCovector := SpaceTimeModel→L[ℝ]ℝ

theorem actualStationary_compact_tube_original_average_uses_same_temporal_cone
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (K : SpaceTimeModel×ℝ→ℝ) (U : Set SpaceTimeModel) (O : IsOpen U)
    (smooth : ∀ y∈U,∀ t∈Icc (0:ℝ) 1,ContDiffAt ℝ ∞ K (y,t))
    (x : SpaceTimeModel) (X : x∈U)
    (A : ActualTimeChartCovector→L[ℝ]ℝ) (V : ActualTimeChartCovector→L[ℝ]E)
    (μ : Measure ℝ) (μR : μ=volume.restrict (Ioc (0:ℝ) 1))
    (w a : ℝ→ℝ) (v : ℝ→E) (δ : ℝ) (D : 0<δ)
    (W : Integrable w μ)
    (R : ∀ᵐ t ∂μ, A (gncActualParametricLeftFDeriv K (x,t))=w t*a t ∧
      V (gncActualParametricLeftFDeriv K (x,t))=w t • v t)
    (P : ∀ᵐ t ∂μ,0≤w t ∧ ‖v t‖+δ≤a t)
    (pos : 0<(∫ t,w t ∂μ)) :
    let u := fun y : SpaceTimeModel => ∫ t in (0:ℝ)..1,K (y,t)
    let D₀ := fderiv ℝ u x
    ‖V D₀‖<A D₀ := by
  intro u D₀
  let f := fun t : ℝ=>gncActualParametricLeftFDeriv K (x,t)
  have sm (t : ℝ) (T : t∈Icc (0:ℝ) 1) :
      ContDiffAt ℝ ∞ (gncActualParametricLeftFDeriv K) (x,t) :=
    gnc_actual_joint_smooth_left_FDeriv K _ (smooth x X t T)
  have C := gnc_actual_joint_smooth_parameter_slice_continuousOn
    (gncActualParametricLeftFDeriv K) x sm
  have I : IntervalIntegrable f volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact C
  have If : Integrable f μ := μR.symm ▸ I.1
  have h : HasFDerivAt u (∫ t,f t ∂μ) x := by
    have H := gnc_actual_smooth_parameter_integral_first_fderiv K U O smooth x X
    rw [intervalIntegral.integral_of_le zero_le_one,←μR] at H
    exact H
  have Ia : Integrable (fun t=>w t*a t) μ :=
    (A.integrable_comp If).congr (R.mono fun _ E=>E.1)
  have Iv : Integrable (fun t=>w t • v t) μ :=
    (V.integrable_comp If).congr (R.mono fun _ E=>E.2)
  have gA : A D₀=∫ t,w t*a t ∂μ := by
    change A (fderiv ℝ u x)=_
    rw [h.fderiv]
    exact (A.integral_comp_comm If).symm.trans (integral_congr_ae (R.mono fun _ E=>E.1))
  have gV : V D₀=∫ t,w t • v t ∂μ := by
    change V (fderiv ℝ u x)=_
    rw [h.fderiv]
    exact (V.integral_comp_comm If).symm.trans (integral_congr_ae (R.mono fun _ E=>E.2))
  rw [gA,gV]
  exact actualStationary_average_strict_physical_temporal_cone μ w a v δ D W Ia Iv P pos

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualStationary_compact_tube_original_average_uses_same_temporal_cone
