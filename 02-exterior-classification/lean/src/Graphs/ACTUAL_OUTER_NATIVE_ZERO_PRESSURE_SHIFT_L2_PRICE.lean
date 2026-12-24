import TOD4_GRAPH_ACTUAL_OUTER_TRUE_ADMISSIBLE_SLOPE_BOUND_AND_PRICE_R5
import TOD4_GRAPH_ACTUAL_OUTER_LOG_SHIFT_L2_SAME_CARTESIAN_R2

open Set Filter Function Matrix
open scoped BigOperators
namespace EMClassification.Tod4
noncomputable section

/-- The original flux paired with the real weak differential
on the selected cut. Both p and d are honest native CLMs, not
a vector redefined away from the graph. -/
def actualOuterNativeGraphFluxPair (G : Cov2) (x : SpaceTimeModel)
    (p d : SpaceModel→L[ℝ]ℝ) : ℝ :=
  actualOuterPhysicalFluxPair G x (horizonWrittenDualVector p) (horizonWrittenDualVector d) 1

theorem actualOuter_native_graph_flux_pair_zero_reads_true_mixed_inverse
    (G : Cov2) (x : SpaceTimeModel) (d : SpaceModel→L[ℝ]ℝ)
    (neg : (G x).det<0) :
    actualOuterNativeGraphFluxPair G x 0 d =
      -(Real.sqrt (-(G x).det)/(Real.sqrt (-((G x)⁻¹ 0 0))))*
        ∑ i : Ix3,(G x)⁻¹ i.succ 0*(horizonWrittenDualVector d) i := by
  unfold actualOuterNativeGraphFluxPair actualOuterPhysicalFluxPair
  simp_rw [stationaryGraphFlux_original_formula G _ x _ neg]
  have V : horizonWrittenDualVector (0:SpaceModel→L[ℝ]ℝ)=0 := horizon_written_dual_vector_zero
  rw [V]
  have e : stationaryGraphPressure G (actualOuterSlopeChord 0 1) x= -((G x)⁻¹ 0 0) := by
    simp [stationaryGraphPressure,actualOuterSlopeChord]
  rw [e,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _=>?_ )
  simp only [actualOuterSlopeChord,PiLp.zero_apply,mul_zero,Finset.sum_const_zero,zero_sub]
  ring

theorem actualOuter_native_graph_flux_pair_at_zero_pays_same_physical_shift
    (G : Cov2) (x : SpaceTimeModel) (d : SpaceModel→L[ℝ]ℝ)
    (neg : (G x).det<0) (M m a k : ℝ)
    (M0 : 0≤M) (m0 : 0<m) (k0 : 0≤k) (a0 : 0≤a)
    (top : Real.sqrt (-(G x).det)≤M) (bot : m≤Real.sqrt (-((G x)⁻¹ 0 0)))
    (mixed : ∀ i : Ix3,|(G x)⁻¹ i.succ 0|≤k*a) :
    -actualOuterNativeGraphFluxPair G x 0 d≤(3*M/m*k)*a*‖d‖ := by
  rw [actualOuter_native_graph_flux_pair_zero_reads_true_mixed_inverse G x d neg,neg_mul,neg_neg]
  let p := horizonWrittenDualVector d
  let Q := (G x)⁻¹
  have nP : ‖p‖=‖d‖ := horizon_written_dual_vector_norm d
  have P (i : Ix3) : |p i|≤‖d‖ := by
    rw [←nP,←Real.norm_eq_abs]
    exact PiLp.norm_apply_le _ _
  have S : |∑ i : Ix3,Q i.succ 0*p i|≤3*(k*a*‖d‖) := by
    calc
      _≤∑ i : Ix3,|Q i.succ 0*p i| := Finset.abs_sum_le_sum_abs _ _
      _≤∑ _ : Ix3,k*a*‖d‖ := Finset.sum_le_sum (fun i _=>by
        rw [abs_mul]
        exact mul_le_mul (mixed i) (P i) (abs_nonneg _) (mul_nonneg k0 a0))
      _=3*(k*a*‖d‖) := by simp
  have B0 := m0.trans_le bot
  have Df : Real.sqrt (-(G x).det)/Real.sqrt (-Q 0 0)≤M/m :=
    (div_le_div_of_nonneg_right top B0.le).trans (div_le_div_of_nonneg_left M0 m0 bot)
  calc
    _≤(Real.sqrt (-(G x).det)/Real.sqrt (-Q 0 0))*|∑ i : Ix3,Q i.succ 0*p i| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (div_nonneg (Real.sqrt_nonneg _) B0.le)
    _≤(M/m)*(3*(k*a*‖d‖)) :=
      mul_le_mul Df S (abs_nonneg _) (div_nonneg M0 m0.le)
    _=_ := by ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_native_graph_flux_pair_zero_reads_true_mixed_inverse
#print axioms EMClassification.Tod4.actualOuter_native_graph_flux_pair_at_zero_pays_same_physical_shift