import TOD4_STATIONARY_CORE_ACTUAL_AVERAGE_UNIT_GENERATOR

open Set Filter Function MeasureTheory
open scoped Topology ContDiff Interval
namespace EMClassification.Tod4
noncomputable section

/-- The very same native compact-tube average that has generator
slot one is temporal if its transported covectors test the actual
future directions positively. Positivity is integrated on the
original compact parameter interval, without choosing a new
Lorentz frame or imposing a uniform unit cone as a separate axiom. -/
theorem actualStationary_same_compact_true_average_positive_on_every_tested_vector
    (K : SpaceTimeModel×ℝ→ℝ) (U : Set SpaceTimeModel) (O : IsOpen U)
    (x T : SpaceTimeModel) (X : x∈U)
    (smooth : ∀ y∈U,∀ t∈Icc (0:ℝ) 1,ContDiffAt ℝ ∞ K (y,t))
    (w : ℝ→ℝ) (L : ℝ→SpaceTimeModel→L[ℝ]ℝ)
    (wC : ContinuousOn w (Icc (0:ℝ) 1)) (LC : ContinuousOn L (Icc (0:ℝ) 1))
    (w0 : ∀ t∈Icc (0:ℝ) 1,0≤w t)
    (same : ∀ t∈Icc (0:ℝ) 1,gncActualParametricLeftFDeriv K (x,t)=w t • L t) :
    let f := fun y : SpaceTimeModel=>∫ t in (0:ℝ)..1,K (y,t)
    (fderiv ℝ f x) T=1→
    ∀ v : SpaceTimeModel,(∀ t∈Icc (0:ℝ) 1,0<L t v)→0<(fderiv ℝ f x) v := by
  intro f unit v vp
  let I := Icc (0:ℝ) 1
  let μ : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)
  let J := fun t=>gncActualParametricLeftFDeriv K (x,t)
  have JC : ContinuousOn J I := gnc_actual_joint_smooth_parameter_slice_continuousOn
    (gncActualParametricLeftFDeriv K) x
    (fun t Y=>gnc_actual_joint_smooth_left_FDeriv K _ (smooth x X t Y))
  have JI : Integrable J μ := (JC.intervalIntegrable_of_Icc zero_le_one).1
  have wI : Integrable w μ := (wC.intervalIntegrable_of_Icc zero_le_one).1
  have DX : fderiv ℝ f x=∫ t,J t ∂μ := by
    exact (gnc_actual_smooth_parameter_integral_first_fderiv K U O smooth x X).fderiv.trans
      (intervalIntegral.integral_of_le zero_le_one)
  have per (u : SpaceTimeModel) :
      (fderiv ℝ f x) u=∫ t,w t*L t u ∂μ := by
    let A := ContinuousLinearMap.apply ℝ ℝ u
    have r := (A.integral_comp_comm JI).symm
    change (∫ t,J t ∂μ) u=(∫ t,J t u ∂μ) at r
    rw [DX,r]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t T'
    change gncActualParametricLeftFDeriv K (x,t) u=w t*L t u
    rw [same t (Ioc_subset_Icc_self T'),_root_.smul_apply,smul_eq_mul]
  have wi (u : SpaceTimeModel) : Integrable (fun t=>w t*L t u) μ :=
    ((wC.mul (LC.clm_apply continuousOn_const)).intervalIntegrable_of_Icc zero_le_one).1
  obtain ⟨B,Bd⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (show ContinuousOn (fun t=>L t T) I from LC.clm_apply continuousOn_const)
  have atI : ∀ᵐ t ∂μ,t∈I := (ae_restrict_mem measurableSet_Ioc).mono (fun _ T'=>Ioc_subset_Icc_self T')
  have wi0 : 0<∫ t,w t ∂μ := by
    apply actualStationary_unit_generator_forces_positive_total_cone_weight μ w (fun t=>L t T)
      (max B 0) wI (wi T) (le_max_right _ _)
    · exact atI.mono w0
    · exact atI.mono (fun t H=>(le_abs_self _).trans
        (((by simpa only [Real.norm_eq_abs] using Bd t H) : |L t T|≤B).trans (le_max_left _ _)))
    · rw [←per T]; exact unit
  obtain ⟨t,tI,N⟩ := isCompact_Icc.exists_isMinOn
    (show I.Nonempty from ⟨0,le_rfl,zero_le_one⟩) (LC.clm_apply continuousOn_const)
  let δ := L t v
  have δ0 : 0<δ := vp t tI
  have Min : ∀ᵐ s ∂μ,δ*w s≤w s*L s v := atI.mono (fun s S=>by
    rw [mul_comm δ]
    exact mul_le_mul_of_nonneg_left (N S) (w0 s S))
  have B := integral_mono_ae (wI.const_mul δ) (wi v) Min
  rw [integral_const_mul,←per v] at B
  exact (mul_pos δ0 wi0).trans_le B

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualStationary_same_compact_true_average_positive_on_every_tested_vector