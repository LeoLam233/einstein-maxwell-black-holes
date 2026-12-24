import integration_tod3.SpinActualFourierGalerkinSolve
import integration_tod3.SpinActualGalerkinH2Estimate
import integration_tod3.SpinActualGalerkinResidualRows
import integration_tod3.SpinActualPeriodicHMinusOneRead

/-! The actual smooth Galerkin residuals are uniformly bounded in
L² on the fixed cell. The constant depends only on the actual A,
its three first-derivative matrix bounds, lower ellipticity, and
the L² source norm, never on the finite frequency set. -/
namespace EMClassification.Tod3.SpinWeak
open Set Filter Function MeasureTheory SpinCompactness Tod4
open scoped ContDiff ENNReal BigOperators
noncomputable section

set_option maxHeartbeats 1500000 in
theorem actual_uniform_Fourier_Galerkin_residuals
    (A : Fin 3→Fin 3→CubePoint→ℝ) (hA : ∀ i j,ContDiff ℝ ∞ (A i j))
    (pA : ∀ i j k x,A i j (x+(1:ℝ)•cubeCoordinate k)=A i j x)
    (κ : ℝ) (κ₀ : 0<κ)
    (ell : ∀ x v,κ*writtenEllipticNorm v≤writtenEllipticEnergy (fun i j=>A i j x) v)
    (f : PeriodCellScalar 1) :
    ∃ M≥0,∀ S : Finset PeriodFrequency, (∀ n∈S,n≠0)→
      ∃ u∈actualFourierTrial S,∃ R : PeriodCellScalar 1,
        (R =ᵐ[actualCubePeriodMeasure 1] chartDivergenceScalar A u) ∧
        ‖R‖≤M ∧ (∫ x,R x ∂actualCubePeriodMeasure 1)=0 ∧
        ∀ v∈actualFourierTrial S,
          (∫ x,R x*v x ∂actualCubePeriodMeasure 1)=(∫ x,f x*v x ∂actualCubePeriodMeasure 1) := by
  let μ := actualCubePeriodMeasure 1
  obtain ⟨C,C₀,hC⟩ := periodGradMatrix_bound 1 A (fun i j=>(hA i j).continuous)
  have bz (i : Fin 3) := periodGradMatrix_bound 1 (fun k j=>realAxisD i (A k j))
    (fun k j=>(smooth_chartDirectional (hA k j) _).continuous)
  choose C' C'₀ hC' using bz
  let G := ‖f‖*Real.sqrt (3/2)/κ
  have G₀ : 0≤G := div_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) κ₀.le
  let H := fun i=> (‖f‖+C' i*G)/κ
  have H₀ (i : Fin 3) : 0≤H i := div_nonneg
    (add_nonneg (norm_nonneg _) (mul_nonneg (C'₀ i) G₀)) κ₀.le
  let M := ∑ i,(C' i*G+C*H i)
  have M₀ : 0≤M := Finset.sum_nonneg (fun i _=>add_nonneg (mul_nonneg (C'₀ i) G₀) (mul_nonneg C₀ (H₀ i)))
  refine ⟨M,M₀,fun S S₀=>?_⟩
  obtain ⟨u,hu,eq⟩ := actual_periodic_Fourier_Galerkin S S₀ A hA κ κ₀ ell f
  let uC := (actualFourierTrial_smooth_periodic hu).1
  let uP := (actualFourierTrial_smooth_periodic hu).2
  have uG : ‖actualPeriodGradient 1 u uC‖≤G :=
    actual_Galerkin_first_gradient_bound S S₀ A (fun i j=>(hA i j).continuous) κ κ₀ ell f u hu eq
  have uH (i : Fin 3) : ‖actualPeriodGradient 1 (realAxisD i u) (smooth_chartDirectional uC _)‖≤H i :=
    (actual_Galerkin_second_gradient_bound S A hA pA κ κ₀ ell f u hu eq i (C' i) (C'₀ i) (hC' i)).trans
      ((div_le_div_iff_of_pos_right κ₀).mpr (add_le_add le_rfl (mul_le_mul_of_nonneg_left uG (C'₀ i))))
  obtain ⟨R,rR,nR⟩ := actual_Galerkin_residual_L2 1 A hA C C₀ hC C' C'₀ hC' u uC
  have bR : ‖R‖≤M := nR.trans (Finset.sum_le_sum (fun i _=>
    add_le_add (mul_le_mul_of_nonneg_left uG (C'₀ i)) (mul_le_mul_of_nonneg_left (uH i) C₀)))
  have Rread (v : CubePoint→ℝ) :
      (∫ x,R x*v x ∂μ)=(∫ x,chartDivergenceScalar A u x*v x ∂μ) :=
    integral_congr_ae (rR.mono (fun x e=>congrArg (·*v x) e))
  have cR : (∫ x,R x ∂μ)=0 := by
    have E := actual_periodic_divergence_pairing 1 one_pos A hA pA u (fun _=>1) uC contDiff_const uP
      (fun _ _=>rfl)
    simp only [mul_one,chart_directional_constant_real,mul_zero,Finset.sum_const_zero,integral_zero,neg_zero] at E
    exact (integral_congr_ae rR).trans E
  refine ⟨u,hu,R,rR,bR,cR,fun v hv=>?_⟩
  have D := actual_periodic_divergence_pairing 1 one_pos A hA pA u v uC
    (actualFourierTrial_smooth_periodic hv).1 uP (actualFourierTrial_smooth_periodic hv).2
  rw [Rread v,D,←actualPeriodBilinear_read 1 A u v,eq v hv,neg_neg]

#print axioms actual_uniform_Fourier_Galerkin_residuals
end
end EMClassification.Tod3.SpinWeak
