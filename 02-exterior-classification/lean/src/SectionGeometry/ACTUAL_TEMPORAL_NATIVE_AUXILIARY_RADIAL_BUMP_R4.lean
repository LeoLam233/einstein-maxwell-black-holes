import TOD4_S1_ACTUAL_TEMPORAL_NATIVE_RADIAL_BUMP_MASS_R3
import TOD4_S1_ACTUAL_TEMPORAL_NATIVE_RADIAL_DENSITY_SMOOTH

open Set Filter Function Metric MeasureTheory
open scoped Topology ContDiff ENNReal
namespace EMClassification.Tod4
noncomputable section

/-- One smooth radial profile is chosen for the whole true native
compact set. Its support lies in the same small coordinate ball
of each tangent space, while its value at the native zero vector
is positive, hence its actual Haar mass is positive. -/
theorem actualS1_native_auxiliary_metric_produces_common_nonnegative_radial_bump
    (G : Cov2) (O K : Set SpaceTimeModel) (Oo : IsOpen O)
    (Kc : IsCompact K) (KO : K⊆O)
    (gs : ∀ i j,ContDiffOn ℝ ∞ (fun x=>G x i j) O)
    (gd : ∀ x∈O,(G x).det≠0)
    (Bc : ContinuousOn (chartB G) O)
    (pos : ∀ x∈O,∀ u≠(0:SpaceTimeModel),0<chartB G x u u)
    (ε : ℝ) (ε0 : 0<ε) :
    ∃ ψ : ℝ→ℝ,ContDiff ℝ ∞ ψ ∧ (∀ t,0≤ψ t) ∧
      ContDiffOn ℝ ∞ (actualS1MetricRadialDensity G ψ) (O×ˢuniv) ∧
      ∀ x∈K,
        (∀ v : SpaceTimeModel,ε<‖v‖→actualS1MetricRadialDensity G ψ (x,v)=0) ∧
        Integrable (fun v=>actualS1MetricRadialDensity G ψ (x,v)) volume ∧
        0<∫ v,actualS1MetricRadialDensity G ψ (x,v) := by
  obtain ⟨κ,k0,hk⟩ := actualS1_auxiliary_physical_metric_compact_uniform_coercive G O K Kc KO Bc pos
  let a := κ*ε^2
  have a0 : 0<a := mul_pos k0 (sq_pos_of_pos ε0)
  let ψ : ContDiffBump (0:ℝ) := ⟨a/4,a/2,by linarith only [a0],by linarith only [a0]⟩
  have ψ0 : ∀ t : ℝ,0≤ψ t := fun _=>ψ.nonneg
  have R := actualS1_original_metric_radial_density_smooth_in_same_chart G O Oo gs gd ψ ψ.contDiff
  refine ⟨ψ,ψ.contDiff,ψ0,R,?_⟩
  intro x X
  let f := fun v=>actualS1MetricRadialDensity G ψ (x,v)
  have H (v : SpaceTimeModel) (V : ε<‖v‖) : f v=0 := by
    have b : a≤chartB G x v v := (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ε0.le V.le 2) k0.le).trans (hk x X v)
    have B : ψ.rOut≤dist (chartB G x v v) 0 := by
      rw [Real.dist_eq,sub_zero,abs_of_nonneg (a0.le.trans b)]
      exact (half_lt_self a0).le.trans b
    change Real.sqrt |(G x).det| * ψ (chartB G x v v)=0
    rw [ψ.zero_of_le_dist B,mul_zero]
  have fc : Continuous f := continuousOn_univ.mp (R.continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun v _=>⟨KO X,mem_univ v⟩))
  have Kf : HasCompactSupport f := isCompact_closedBall 0 ε |>.of_isClosed_subset (isClosed_tsupport f)
    (closure_minimal (fun v V=>by
      by_contra P
      have T : ε<‖v‖ := lt_of_not_ge (fun Y=>P (by simpa only [mem_closedBall,dist_zero_right] using Y))
      exact V (H v T)) isClosed_closedBall)
  have F0 : ∀ v,0≤f v := fun _=>mul_nonneg (Real.sqrt_nonneg _) ψ.nonneg
  have z : 0<f 0 := by
    change 0<Real.sqrt |(G x).det| * ψ (chartB G x 0 0)
    have A0 : chartB G x 0 0=(0:ℝ) := by simp
    have B0 : ψ 0=1 := ψ.one_of_mem_closedBall (mem_closedBall_self ψ.rIn_pos.le)
    rw [A0,B0,mul_one]
    exact Real.sqrt_pos.mpr (abs_pos.mpr (gd x (KO X)))
  exact ⟨H,actualS1_native_density_positive_mass_from_same_nonnegative_compact_bump f fc Kf F0 0 z⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_native_auxiliary_metric_produces_common_nonnegative_radial_bump