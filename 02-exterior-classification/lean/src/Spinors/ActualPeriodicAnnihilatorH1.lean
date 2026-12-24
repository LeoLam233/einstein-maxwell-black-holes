import integration_tod3.SpinActualFixedUniformGalerkinResidual
import integration_tod3.SpinActualDenseFiniteResidual
import integration_tod3.SpinActualFourierConstants
import integration_tod3.SpinActualPeriodicH1Adjoint

/-! C30R §8 scalar periodic regularization: an original L² distribution
with the true localized H⁻¹ load is the same almost everywhere as
the actual completed periodic H¹ solution, plus a constant. The
homogeneous comparison is by finite smooth Galerkin residuals and
the verified physical Fourier density, not by testing the original
L² unknown with its derivative. -/
namespace EMClassification.Tod3.SpinWeak
open Set Filter Function MeasureTheory SpinCompactness Tod4
open scoped ContDiff ENNReal BigOperators Topology
noncomputable section

set_option maxHeartbeats 1500000 in
theorem actual_periodic_homogeneous_annihilator_constant
    (A : Fin 3→Fin 3→CubePoint→ℝ) (hA : ∀ i j,ContDiff ℝ ∞ (A i j))
    (pA : ∀ i j k x,A i j (x+(1:ℝ)•cubeCoordinate k)=A i j x)
    (κ : ℝ) (κ₀ : 0<κ)
    (ell : ∀ x v,κ*writtenEllipticNorm v≤writtenEllipticEnergy (fun i j=>A i j x) v)
    (z : PeriodCellScalar 1)
    (test : ∀ p : CubePoint→ℝ,ContDiff ℝ ∞ p→IsCubePeriodic 1 p→
      (∫ x,p x ∂actualCubePeriodMeasure 1)=0→
      (∫ x,chartDivergenceScalar A p x*z x ∂actualCubePeriodMeasure 1)=0) :
    z=(∫ x,z x ∂actualCubePeriodMeasure 1)•unitPeriodCellOne := by
  let μ := actualCubePeriodMeasure 1
  apply actual_real_Fourier_const_of_nonzero_tests z
  intro n hn b
  let f := actualRealFourierLp n b
  have f₀ : (∫ x,f x ∂μ)=0 :=
    (integral_congr_ae (actualRealFourierLp_ae n b)).trans (actualRealCubeMode_meanZero n hn b)
  obtain ⟨M,M₀,U⟩ := actual_uniform_Fourier_Galerkin_residuals A hA pA κ κ₀ ell f
  let a := fun p : PeriodFrequency×Bool=>actualRealFourierLp p.1 p.2
  change inner ℝ z f=0
  apply dense_finite_residual_pairing a actualRealFourierSpan_dense z f M M₀
  classical
  intro J
  let S := (J.image Prod.fst).filter (·≠0)
  have S₀ (m : PeriodFrequency) (hm : m∈S) : m≠0 := (Finset.mem_filter.mp hm).2
  obtain ⟨u,hu,R,rR,nR,R₀,eR⟩ := U S S₀
  have P := actualFourierTrial_smooth_periodic hu
  have Z := actualFourierTrial_meanZero S₀ hu
  have hZ : inner ℝ z R=0 := by
    rw [MeasureTheory.L2.inner_def]
    exact (integral_congr_ae (rR.mono (fun x e=>by rw [Real.inner_apply,e,mul_comm]))).trans
      (test u P.1 P.2 Z)
  refine ⟨R,nR,hZ,?_⟩
  rintro ⟨m,j⟩ hj
  change inner ℝ (actualRealFourierLp m j) R=inner ℝ (actualRealFourierLp m j) f
  rw [real_inner_comm R (actualRealFourierLp m j),real_inner_comm f (actualRealFourierLp m j)]
  by_cases mz : m=0
  · subst m
    cases j
    · rw [zeroActualRealFourierLp_false]; unfold unitPeriodCellOne; rw [←actual_periodScalar_pair 1 R (fun _=>1) contDiff_const,
        ←actual_periodScalar_pair 1 f (fun _=>1) contDiff_const]
      simpa only [mul_one] using R₀.trans f₀.symm
    · rw [zeroActualRealFourierLp_true,inner_zero_right,inner_zero_right]
  · have mk : m∈S := Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(m,j),hj,rfl⟩,mz⟩
    exact ((actual_periodScalar_pair 1 R _ (actualRealCubeMode_smooth m j)).symm.trans
      (eR _ (actualFourierTrial_mem_mode mk j))).trans
      (actual_periodScalar_pair 1 f _ (actualRealCubeMode_smooth m j))

theorem physical_inner_periodic_load (T : ℝ) (p : CubePoint→ℝ)
    (hp : MemLp p 2 (actualCubePeriodMeasure T)) (v : PeriodCellScalar T) :
    inner ℝ (hp.toLp p) v=∫ x,p x*v x ∂actualCubePeriodMeasure T := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp hp] with x hx
  rw [hx,Real.inner_apply,mul_comm]

set_option maxHeartbeats 1500000 in
theorem actual_periodic_scalar_original_H1
    (A : Fin 3→Fin 3→CubePoint→ℝ) (hA : ∀ i j,ContDiff ℝ ∞ (A i j))
    (pA : ∀ i j k x,A i j (x+(1:ℝ)•cubeCoordinate k)=A i j x)
    (sA : ∀ x i j,A i j x=A j i x)
    (κ : ℝ) (κ₀ : 0<κ)
    (ell : ∀ x v,κ*writtenEllipticNorm v≤writtenEllipticEnergy (fun i j=>A i j x) v)
    (z f : CubePoint→ℝ) (F : Fin 3→CubePoint→ℝ)
    (hz : MemLp z 2 (actualCubePeriodMeasure 1)) (hf : MemLp f 2 (actualCubePeriodMeasure 1))
    (hF : ∀ i,MemLp (F i) 2 (actualCubePeriodMeasure 1))
    (h : ∀ p : CubePoint→ℝ,ContDiff ℝ ∞ p→
      (∫ x,chartDivergenceScalar A p x*z x ∂actualCubePeriodMeasure 1)=
        (∫ x,firstOrderTestLoad f F p x ∂actualCubePeriodMeasure 1)) :
    ∃ (y : ActualPeriodicH1 1) (c : ℝ),
      z =ᵐ[actualCubePeriodMeasure 1] fun x=>stationaryGraphCompleteScalar (actualPeriodicSmoothCore 1) y x+c := by
  let μ := actualCubePeriodMeasure 1
  let D := actualPeriodicSmoothCore 1
  obtain ⟨y,Y⟩ :=
    actual_periodic_annihilator_minus_solution 1 one_pos A hA pA sA κ κ₀ ell z f F hf hF h
  let v := stationaryGraphCompleteScalar D y
  let w : PeriodCellScalar 1 := hz.toLp z-v
  have hy : ∀ p : CubePoint→ℝ,ContDiff ℝ ∞ p→IsCubePeriodic 1 p→(∫ x,p x ∂μ)=0→
      (∫ x,chartDivergenceScalar A p x*w x ∂μ)=0 := by
    intro p hp pp zp
    let a := chartDivergenceScalar A p
    have ca : Continuous a := by
      change Continuous (fun x=>∑ i,∑ j,chartDirectional (cubeCoordinate i)
        (fun y=>A i j y*chartDirectional (cubeCoordinate j) p y) x)
      exact continuous_finsetSum _ (fun i _=>continuous_finsetSum _ (fun j _=>
        (smooth_chartDirectional ((hA i j).mul (smooth_chartDirectional hp _)) _).continuous))
    have ma := actualCell_continuous_memLp 1 a ca
    have E : (∫ x,a x*(hz.toLp z x) ∂μ)=(∫ x,a x*z x ∂μ) :=
      integral_congr_ae ((MemLp.coeFn_toLp hz).mono (fun x hx=>congrArg (a x*·) hx))
    change (∫ x,a x*w x ∂μ)=0
    rw [←physical_inner_periodic_load 1 a ma w]
    change inner ℝ (ma.toLp a) ((hz.toLp z)-v)=0
    rw [inner_sub_right,physical_inner_periodic_load 1 a ma,physical_inner_periodic_load 1 a ma,E,
      Y p hp pp zp,sub_self]
  have Q := actual_periodic_homogeneous_annihilator_constant A hA pA κ κ₀ ell w hy
  let c := ∫ x,w x ∂μ
  have E : (hz.toLp z)=v+c•unitPeriodCellOne := by
    change hz.toLp z-v=c•unitPeriodCellOne at Q
    exact (sub_eq_iff_eq_add.mp Q).trans (add_comm _ _)
  refine ⟨y,c,?_⟩
  have zR := MemLp.coeFn_toLp hz
  filter_upwards [zR,Lp.coeFn_add v (c•unitPeriodCellOne),
    Lp.coeFn_smul c unitPeriodCellOne,unitPeriodCellOne_ae] with x hz₀ xA xC x1
  rw [←hz₀,E]
  change (v+c•unitPeriodCellOne) x=v x+c
  rw [xA]
  change v x+(c•unitPeriodCellOne) x=v x+c
  rw [xC]
  change v x+c*unitPeriodCellOne x=v x+c
  rw [x1,mul_one]

#print axioms actual_periodic_homogeneous_annihilator_constant
#print axioms actual_periodic_scalar_original_H1
end
end EMClassification.Tod3.SpinWeak
