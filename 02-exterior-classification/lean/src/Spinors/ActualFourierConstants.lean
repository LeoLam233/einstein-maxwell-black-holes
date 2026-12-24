import integration_tod3.SpinActualFourierDensity
import integration_tod3.SpinActualFourierTrialSpace
import integration_tod3.SpinActualPeriodicHilbertEstimates

/-! A real L² function orthogonal to every nonzero-frequency test
on the actual cube is precisely its mean, with the literal volume
of the fixed physical period cell equal to one. -/
namespace EMClassification.Tod3.SpinWeak
open Set Filter Function MeasureTheory SpinCompactness
open scoped ContDiff ENNReal BigOperators Topology
noncomputable section

def unitPeriodCellOne : PeriodCellScalar 1 := actualPeriodScalar 1 (fun _=>1) contDiff_const

theorem unitPeriodCellOne_ae : unitPeriodCellOne =ᵐ[actualCubePeriodMeasure 1] fun _=>1 :=
  MemLp.coeFn_toLp (actualCell_continuous_memLp 1 (fun _=>1) continuous_const)

theorem unitPeriodCell_measure_univ : actualCubePeriodMeasure 1 univ=1 := by
  unfold actualCubePeriodMeasure
  rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,actual_cubeCell_volume,ENNReal.ofReal_one,one_pow]

theorem zeroActualRealCubeMode_false (x : CubePoint) : actualRealCubeMode 0 false x=1 := by
  simp [actualRealCubeMode,physicalCubeFourierPhase]

theorem zeroActualRealCubeMode_true (x : CubePoint) : actualRealCubeMode 0 true x=0 := by
  simp [actualRealCubeMode,physicalCubeFourierPhase]

theorem zeroActualRealFourierLp_false : actualRealFourierLp 0 false=unitPeriodCellOne := by
  apply Lp.ext
  filter_upwards [actualRealFourierLp_ae 0 false,unitPeriodCellOne_ae] with x hx h₁
  exact hx.trans ((zeroActualRealCubeMode_false x).trans h₁.symm)

theorem zeroActualRealFourierLp_true : actualRealFourierLp 0 true=0 := by
  apply Lp.ext
  filter_upwards [actualRealFourierLp_ae 0 true,Lp.coeFn_zero ℝ 2 (actualCubePeriodMeasure 1)] with x hx h₁
  exact hx.trans ((zeroActualRealCubeMode_true x).trans h₁.symm)

theorem actual_real_Fourier_const_of_nonzero_tests (z : PeriodCellScalar 1)
    (h : ∀ n : PeriodFrequency,n≠0→∀ b : Bool,inner ℝ z (actualRealFourierLp n b)=0) :
    z=(∫ x,z x ∂actualCubePeriodMeasure 1)•unitPeriodCellOne := by
  let μ := actualCubePeriodMeasure 1
  let c := ∫ x,z x ∂μ
  let w := z-c•unitPeriodCellOne
  have z₀ : inner ℝ z unitPeriodCellOne=c := by
    have E := (actual_periodScalar_pair 1 z (fun _=>1) contDiff_const).symm
    simpa only [unitPeriodCellOne,mul_one] using E
  have o₀ : inner ℝ unitPeriodCellOne unitPeriodCellOne=1 := by
    change inner ℝ unitPeriodCellOne (actualPeriodScalar 1 (fun _=>1) contDiff_const)=1
    rw [←actual_periodScalar_pair 1 unitPeriodCellOne (fun _=>1) contDiff_const]
    have E : (∫ x,unitPeriodCellOne x*(1:ℝ) ∂μ)=(∫ _ : CubePoint,(1:ℝ) ∂μ) :=
      integral_congr_ae (unitPeriodCellOne_ae.mono (fun x hx=>by change unitPeriodCellOne x*_=_; rw [hx,one_mul]))
    rw [E,integral_const]
    simp [Measure.real,μ,unitPeriodCell_measure_univ]
  have V (n : PeriodFrequency) (b : Bool) : inner ℝ w (actualRealFourierLp n b)=0 := by
    by_cases nz : n=0
    · subst n
      cases b
      · rw [zeroActualRealFourierLp_false]
        change inner ℝ (z-c•unitPeriodCellOne) unitPeriodCellOne=0
        rw [inner_sub_left,real_inner_smul_left,z₀,o₀,mul_one,sub_self]
      · rw [zeroActualRealFourierLp_true,inner_zero_right]
    · change inner ℝ (z-c•unitPeriodCellOne) (actualRealFourierLp n b)=0
      rw [inner_sub_left,real_inner_smul_left,h n nz b]
      have Q := (actual_periodScalar_pair 1 unitPeriodCellOne (actualRealCubeMode n b)
        (actualRealCubeMode_smooth n b)).symm
      have E : (∫ x,unitPeriodCellOne x*actualRealCubeMode n b x ∂μ)=
          (∫ x,actualRealCubeMode n b x ∂μ) :=
        integral_congr_ae (unitPeriodCellOne_ae.mono (fun x hx=>by change unitPeriodCellOne x*_=_; rw [hx,one_mul]))
      change inner ℝ unitPeriodCellOne (actualRealFourierLp n b)=_ at Q
      rw [Q,E,actualRealCubeMode_meanZero n nz b,mul_zero,sub_zero]
  have test : (actualRealFourierSpan : Set (PeriodCellScalar 1))⊆{v | inner ℝ w v=0} := by
    intro v hv
    change inner ℝ w v=0
    induction hv using Submodule.span_induction with
    | mem x hx => obtain ⟨⟨n,b⟩,rfl⟩ := hx; exact V n b
    | zero => exact inner_zero_right _
    | add x y _ _ X Y => rw [inner_add_right,X,Y,add_zero]
    | smul a x _ X => rw [real_inner_smul_right,X,mul_zero]
  have C : IsClosed {v : PeriodCellScalar 1 | inner ℝ w v=0} :=
    isClosed_eq (innerSL ℝ w).continuous continuous_const
  have W : w∈closure (actualRealFourierSpan : Set (PeriodCellScalar 1)) := by
    change w∈actualRealFourierSpan.topologicalClosure
    rw [actualRealFourierSpan_dense]
    trivial
  have e : inner ℝ w w=0 := closure_minimal test C W
  have e₀ : w=0 := inner_self_eq_zero.mp e
  exact sub_eq_zero.mp e₀

#print axioms unitPeriodCell_measure_univ
#print axioms actual_real_Fourier_const_of_nonzero_tests
end
end EMClassification.Tod3.SpinWeak
