import integration_tod3.SpinActualWeakContinuous
import integration_tod3.SpinActualUniformGradient
import Mathlib.Analysis.SpecificLimits.Basic

/-! The complete actual smoothness step for the weak coordinate
equations in C30R L5004–5006. All true weak coordinate words describe
the same localized coefficient, and all the smooth representatives
are limits of one fixed normalized convolution sequence. -/
namespace EMClassification.Tod3.SpinWeak
open Set Filter MeasureTheory SpinCompactness
open scoped Topology ContDiff
noncomputable section

def cubeCoordinate (i : Fin 3) : CubePoint :=
  if i=0 then cubeDirectionX else if i=1 then cubeDirectionY else cubeDirectionZ

theorem cubeCoordinate_zero : cubeCoordinate 0=cubeDirectionX := rfl
theorem cubeCoordinate_one : cubeCoordinate 1=cubeDirectionY := rfl
theorem cubeCoordinate_two : cubeCoordinate 2=cubeDirectionZ := rfl

def cubeShrinkingBump (n : ℕ) : ContDiffBump (0 : CubePoint) where
  rIn := (1/((n:ℝ)+1))/2
  rOut := 1/((n:ℝ)+1)
  rIn_pos := by positivity
  rIn_lt_rOut := half_lt_self (by positivity)

theorem cubeShrinkingBump_radius_limit :
    Tendsto (fun n=>(cubeShrinkingBump n).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem cubeShrinkingBump_ratio (n : ℕ) :
    (cubeShrinkingBump n).rOut≤2*(cubeShrinkingBump n).rIn := by
  change (1/((n:ℝ)+1))≤2*((1/((n:ℝ)+1))/2)
  ring_nf
  exact le_rfl

set_option maxHeartbeats 1400000 in
theorem actual_weak_chart_smooth_representatives
    (U : List (Fin 3)→CubePoint→ℝ)
    (I : ∀ w,Integrable (U w) cubeLebesgue ∧ HasCompactSupport (U w))
    (D : ∀ k w,TestedWeakDerivative cubeLebesgue ⊤ (cubeCoordinate k) (U w) (U (k::w))) :
    ∃ q : List (Fin 3)→CubePoint→ℝ, (∀ w,ContDiff ℝ ∞ (q w)) ∧
      (∀ w,q w=ᵐ[cubeLebesgue] U w) ∧
      (∀ k w,chartDirectional (cubeCoordinate k) (q w)=q (k::w)) := by
  let φ := cubeShrinkingBump
  let F := fun w n=>realMollification cubeLebesgue ((φ n).normed cubeLebesgue) (U w)
  have proof (w : List (Fin 3)) :
      ∃ q : CubePoint→ℝ,Continuous q ∧ q=ᵐ[cubeLebesgue] U w ∧ TendstoUniformly (F w) q atTop :=
    actual_weak_chart_continuous_representative cubeShrinkingBump_radius_limit cubeShrinkingBump_ratio
      (U w) (U (0::w)) (U (1::0::w)) (U (2::1::0::w))
      (I w).1 (I (0::w)).1 (I (1::0::w)).1 (I (2::1::0::w)).1 (I w).2
      (by simpa only [cubeCoordinate_zero] using D 0 w)
      (by simpa only [cubeCoordinate_one] using D 1 (0::w))
      (by simpa only [cubeCoordinate_two] using D 2 (1::0::w))
  choose q C Eq L using proof
  have sd (w : List (Fin 3)) (n : ℕ) : Differentiable ℝ (F w n) :=
    (smooth_cube_mollification (φ n) (U w) (I w).1).differentiable (by simp)
  have mc (k : Fin 3) (w : List (Fin 3)) (n : ℕ) :
      chartDirectional (cubeCoordinate k) (F w n)=F (k::w) n :=
    funext (tested_derivative_mollifies _ (I w).1 cube_bump_smooth cube_bump_compact (D k w))
  have dg (w : List (Fin 3)) (x : CubePoint) :
      HasFDerivAt (q w) (cubeCovector (q (0::w) x) (q (1::w) x) (q (2::w) x)) x :=
    cube_uniform_value_and_derivatives (L w) (L (0::w)) (L (1::w)) (L (2::w)) (sd w)
      (fun n=>by simpa only [cubeCoordinate_zero] using mc 0 w n)
      (fun n=>by simpa only [cubeCoordinate_one] using mc 1 w n)
      (fun n=>by simpa only [cubeCoordinate_two] using mc 2 w n) x
  have N (n : ℕ) : ∀ w,ContDiff ℝ n (q w) := by
    induction n with
    | zero => exact fun w=>contDiff_zero.mpr (C w)
    | succ n IH =>
      intro w
      rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
      refine ⟨fun x=>(dg w x).differentiableAt,by simp,?_⟩
      rw [funext (fun x=>(dg w x).fderiv)]
      exact cubeCovector_smooth (IH (0::w)) (IH (1::w)) (IH (2::w))
  refine ⟨q,fun w=>contDiff_infty.mpr (fun n=>N n w),Eq,?_⟩
  intro k w
  funext x
  unfold chartDirectional
  rw [(dg w x).fderiv,cubeCovector_apply]
  fin_cases k <;> simp [cubeCoordinate,cubeDirectionX,cubeDirectionY,cubeDirectionZ]

#print axioms cubeShrinkingBump_radius_limit
#print axioms actual_weak_chart_smooth_representatives
end
end EMClassification.Tod3.SpinWeak

