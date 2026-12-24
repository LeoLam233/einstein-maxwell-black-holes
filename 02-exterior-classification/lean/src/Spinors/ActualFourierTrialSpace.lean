import integration_tod3.SpinActualTorusFourierModes
import integration_tod3.SpinActualPeriodicSmoothOperators
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Actual Galerkin test spaces: finitely many real sine/cosine
frequency pairs, with the true mean automatically zero at every
nonzero frequency. Both coordinate derivatives stay in the finite
space, so genuine second-coordinate tests are legal. -/
namespace EMClassification.Tod3.SpinWeak
open Set Filter Function MeasureTheory SpinCompactness Tod4
open scoped ContDiff ENNReal BigOperators
noncomputable section

theorem actualRealCubeMode_meanZero (n : PeriodFrequency) (hn : n≠0) (b : Bool) :
    (∫ x,actualRealCubeMode n b x ∂actualCubePeriodMeasure 1)=0 := by
  obtain ⟨i,hi⟩ : ∃ i : Fin 3,n i≠0 := by
    by_contra H
    push Not at H
    exact hn (funext H)
  have I := actual_periodic_axis_derivative_integral 1 one_pos (actualRealCubeMode n (!b))
    (actualRealCubeMode_smooth n (!b)) (actualRealCubeMode_periodic n (!b)) i
  rw [actualRealCubeMode_directional] at I
  have nn : (n i:ℝ)≠0 := by exact_mod_cast hi
  have w : 2*Real.pi*(n i:ℝ)≠0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) nn
  cases b
  · change (∫ x,(2*Real.pi*(n i:ℝ))*actualRealCubeMode n false x ∂actualCubePeriodMeasure 1)=0 at I
    exact (mul_eq_zero.mp ((integral_const_mul _ _).symm.trans I)).resolve_left w
  · change (∫ x,-(2*Real.pi*(n i:ℝ))*actualRealCubeMode n true x ∂actualCubePeriodMeasure 1)=0 at I
    exact (mul_eq_zero.mp ((integral_const_mul _ _).symm.trans I)).resolve_left (neg_ne_zero.mpr w)

def actualFourierTrialAtoms (S : Finset PeriodFrequency) : Set (CubePoint→ℝ) :=
  {p | ∃ n∈S,∃ b : Bool,p=actualRealCubeMode n b}

def actualFourierTrial (S : Finset PeriodFrequency) : Submodule ℝ (CubePoint→ℝ) :=
  Submodule.span ℝ (actualFourierTrialAtoms S)

theorem actualFourierTrialAtoms_finite (S : Finset PeriodFrequency) :
    (actualFourierTrialAtoms S).Finite := by
  classical
  let L := (S.product (Finset.univ : Finset Bool)).image (fun p=>actualRealCubeMode p.1 p.2)
  have E : actualFourierTrialAtoms S=(L : Set (CubePoint→ℝ)) := by
    ext p
    change (∃ n∈S,∃ b,p=actualRealCubeMode n b) ↔ p∈L
    rw [Finset.mem_image]
    constructor
    · rintro ⟨n,hn,b,rfl⟩
      exact ⟨(n,b),Finset.mem_product.mpr ⟨hn,Finset.mem_univ b⟩,rfl⟩
    · rintro ⟨⟨n,b⟩,h,rfl⟩
      exact ⟨n,(Finset.mem_product.mp h).1,b,rfl⟩
  rw [E]
  exact L.finite_toSet

instance actualFourierTrial_finiteDim (S : Finset PeriodFrequency) :
    FiniteDimensional ℝ (actualFourierTrial S) :=
  FiniteDimensional.span_of_finite ℝ (actualFourierTrialAtoms_finite S)

theorem actualFourierTrial_mem_mode {S : Finset PeriodFrequency} {n : PeriodFrequency}
    (hn : n∈S) (b : Bool) :
    actualRealCubeMode n b∈actualFourierTrial S :=
  Submodule.subset_span ⟨n,hn,b,rfl⟩

theorem actualFourierTrial_smooth_periodic
    {S : Finset PeriodFrequency} {p : CubePoint→ℝ} (hp : p∈actualFourierTrial S) :
    ContDiff ℝ ∞ p ∧ IsCubePeriodic 1 p := by
  induction hp using Submodule.span_induction with
  | mem p P =>
    obtain ⟨n,_hn,b,rfl⟩ := P
    exact ⟨actualRealCubeMode_smooth n b,actualRealCubeMode_periodic n b⟩
  | zero => exact ⟨contDiff_const,fun _ _=>rfl⟩
  | add p q _ _ hp hq =>
    exact ⟨hp.1.add hq.1,fun i x=>congrArg₂ (·+·) (hp.2 i x) (hq.2 i x)⟩
  | smul c p _ hp =>
    refine ⟨contDiff_const.smul hp.1,?_⟩
    exact fun i x=>congrArg (c•·) (hp.2 i x)

theorem actualFourierTrial_meanZero {S : Finset PeriodFrequency}
    (S₀ : ∀ n∈S,n≠0) {p : CubePoint→ℝ} (hp : p∈actualFourierTrial S) :
    (∫ x,p x ∂actualCubePeriodMeasure 1)=0 := by
  induction hp using Submodule.span_induction with
  | mem p P =>
    obtain ⟨n,hn,b,rfl⟩ := P
    exact actualRealCubeMode_meanZero n (S₀ n hn) b
  | zero => simp
  | add p q hp hq Ip Iq =>
    have pi := continuous_actual_periodCell_integrable 1 p (actualFourierTrial_smooth_periodic hp).1.continuous
    have qi := continuous_actual_periodCell_integrable 1 q (actualFourierTrial_smooth_periodic hq).1.continuous
    exact (integral_add pi qi).trans (by rw [Ip,Iq,add_zero])
  | smul c p _ Ip =>
    exact (integral_smul c p).trans (by rw [Ip,smul_zero])

theorem actualFourierTrial_directional {S : Finset PeriodFrequency}
    {p : CubePoint→ℝ} (hp : p∈actualFourierTrial S) (i : Fin 3) :
    chartDirectional (cubeCoordinate i) p∈actualFourierTrial S := by
  induction hp using Submodule.span_induction with
  | mem p P =>
    obtain ⟨n,hn,b,rfl⟩ := P
    rw [actualRealCubeMode_directional]
    exact Submodule.smul_mem _ _ (actualFourierTrial_mem_mode hn (!b))
  | zero =>
    have E : chartDirectional (cubeCoordinate i) (0 : CubePoint→ℝ)=0 :=
      funext (fun x=>congrArg (fun v : CubeGrad=>v i) (congrFun writtenCubeGradient_zero x))
    rw [E]
    exact Submodule.zero_mem _
  | add p q hp hq Ip Iq =>
    have E : chartDirectional (cubeCoordinate i) (p+q)=
        chartDirectional (cubeCoordinate i) p+chartDirectional (cubeCoordinate i) q := by
      funext x
      exact congrArg (fun v : CubeGrad=>v i) (congrFun
        (writtenCubeGradient_add p q (actualFourierTrial_smooth_periodic hp).1
          (actualFourierTrial_smooth_periodic hq).1) x)
    rw [E]
    exact Submodule.add_mem _ Ip Iq
  | smul c p hp Ip =>
    have E : chartDirectional (cubeCoordinate i) (c•p)=c•chartDirectional (cubeCoordinate i) p := by
      funext x
      exact congrArg (fun v : CubeGrad=>v i) (congrFun
        (writtenCubeGradient_smul p (actualFourierTrial_smooth_periodic hp).1 c) x)
    rw [E]
    exact Submodule.smul_mem _ _ Ip

#print axioms actualRealCubeMode_meanZero
#print axioms actualFourierTrial_finiteDim
#print axioms actualFourierTrial_meanZero
#print axioms actualFourierTrial_directional
end
end EMClassification.Tod3.SpinWeak
