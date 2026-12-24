import TOD4_GRAPH_APPENDIX_ACTUAL_ALL_ORDER_TRUE_JET
import TOD4_GRAPH_APPENDIX_ACTUAL_QUASILINEAR_HOLDER_SOURCE_R2

namespace EMClassification.Tod4
open Set Filter Function Metric Matrix TopologicalSpace ContinuousLinearMap
open Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel

/-- The original three Cartesian Hessian rows bound the derivative of the
literal spatial differential as a continuous bilinear operator. -/
theorem c30rTod5_the_same_cartesian_hessian_slots_bound_the_actual_frechet_second_operator
    (u:V→ℝ)(x:V)(C:ℝ)(C0:0≤C)(hu:ContDiffAt ℝ 2 u x)
    (hh:∀i j:Ix3,|graphCoreHessian u x i j|≤C):
    ‖fderiv ℝ (fderiv ℝ u) x‖≤9*C:=by
  let B:=fderiv ℝ (fderiv ℝ u) x
  have hB:HasFDerivAt (fderiv ℝ u) B x:=
    ((hu.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have ev(i j:Ix3):|B (endUnitAxis i) (endUnitAxis j)|≤C:=by
    have eJ:HasFDerivAt (fun y:V=>fderiv ℝ u y (endUnitAxis j))
        ((ContinuousLinearMap.apply ℝ ℝ (endUnitAxis j)).comp B) x:=
      (ContinuousLinearMap.apply ℝ ℝ (endUnitAxis j)).hasFDerivAt.comp x hB
    have eq:fderiv ℝ (fun y:V=>fderiv ℝ u y (endUnitAxis j)) x (endUnitAxis i)=
        B (endUnitAxis i) (endUnitAxis j):=
      congrArg (fun D₀:V→L[ℝ]ℝ=>D₀ (endUnitAxis i)) eJ.fderiv
    rw [←eq]
    first | exact hh i j | exact hh j i
  have expand(v w:V):B v w=∑i:Ix3,v i*(∑j:Ix3,w j*B (endUnitAxis i) (endUnitAxis j)):=by
    calc
      B v w = B (∑i:Ix3,v i • endUnitAxis i) w:=
        congrArg (fun q:V=>B q w) (sum_smul_endUnitAxis v).symm
      _ = ∑i:Ix3,v i*B (endUnitAxis i) w:=by
        simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul]
      _ = _ := by
        refine Finset.sum_congr rfl (fun i _=>congrArg (fun t:ℝ=>v i*t) ?_)
        calc
          B (endUnitAxis i) w = B (endUnitAxis i) (∑j:Ix3,w j • endUnitAxis j):=
            congrArg (B (endUnitAxis i)) (sum_smul_endUnitAxis w).symm
          _ = _ := by simp only [map_sum,map_smul,smul_eq_mul]
  have inner(w:V)(i:Ix3):|∑j:Ix3,w j*B (endUnitAxis i) (endUnitAxis j)|≤3*(‖w‖*C):=by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑_j:Ix3,‖w‖*C := by
        refine Finset.sum_le_sum (fun j _=>?_); rw [abs_mul]
        exact mul_le_mul (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le w j)
          (ev i j) (abs_nonneg _) (norm_nonneg _)
      _ = _ := by simp
  change ‖B‖≤_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v=>?_ )
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun w=>?_ )
  rw [Real.norm_eq_abs,expand]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑_i:Ix3,‖v‖*(3*(‖w‖*C)) := by
      refine Finset.sum_le_sum (fun i _=>?_); rw [abs_mul]
      exact mul_le_mul (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i)
        (inner w i) (abs_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

/-- A bound on the genuine slope and the nine genuine Hessian slots is
enough to bound the differential of its own complete graph jet; no
third derivative or another chart is used. -/
theorem c30rTod5_the_literal_full_graph_jet_has_a_uniform_differential_from_its_own_first_and_second_slots
    (u:V→ℝ)(x:V)(L C:ℝ)(L0:0≤L)(C0:0≤C)(hu:ContDiffAt ℝ 2 u x)
    (hd:‖fderiv ℝ u x‖≤L)(hh:∀i j:Ix3,|graphCoreHessian u x i j|≤C):
    ‖fderiv ℝ (actualGraphFullJetDisplay u) x‖≤
       1+L+‖actualGraphWrittenDualCLM‖*(9*C):=by
  let B:=fderiv ℝ (fderiv ℝ u) x
  let D:=actualGraphWrittenDualCLM
  have hB:HasFDerivAt (fderiv ℝ u) B x:=
    ((hu.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hb:‖B‖≤9*C:=
    c30rTod5_the_same_cartesian_hessian_slots_bound_the_actual_frechet_second_operator u x C C0 hu hh
  have fJ:HasFDerivAt (actualGraphFullJetDisplay u)
      ((ContinuousLinearMap.id ℝ V).prod ((fderiv ℝ u x).prod (D.comp B))) x:=
    (hasFDerivAt_id x).prodMk
      (((hu.differentiableAt (by norm_num)).hasFDerivAt).prodMk (D.hasFDerivAt.comp x hB))
  rw [fJ.fderiv]
  let K:=1+L+‖D‖*(9*C)
  have d0:0≤‖D‖*(9*C):=by positivity
  have K0:0≤K:=by dsimp only [K];positivity
  refine ContinuousLinearMap.opNorm_le_bound _ K0 (fun v=>?_ )
  change max ‖v‖ (max ‖fderiv ℝ u x v‖ ‖D (B v)‖)≤K*‖v‖
  have k₁:1≤K:=by dsimp only [K];linarith
  have k₂:L≤K:=by dsimp only [K];linarith
  have k₃:‖D‖*(9*C)≤K:=by dsimp only [K];linarith
  refine max_le (by simpa only [one_mul] using mul_le_mul_of_nonneg_right k₁ (norm_nonneg v))
    (max_le (((fderiv ℝ u x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hd.trans k₂) (norm_nonneg _))) ?_)
  calc
    ‖D (B v)‖ ≤ ‖D‖*‖B v‖:=D.le_opNorm _
    _ ≤ ‖D‖*((9*C)*‖v‖):=mul_le_mul_of_nonneg_left
          ((B.le_opNorm v).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))) D.opNorm_nonneg
    _ = (‖D‖*(9*C))*‖v‖:=by ring
    _ ≤ _ :=mul_le_mul_of_nonneg_right k₃ (norm_nonneg _)

#print axioms c30rTod5_the_same_cartesian_hessian_slots_bound_the_actual_frechet_second_operator
#print axioms c30rTod5_the_literal_full_graph_jet_has_a_uniform_differential_from_its_own_first_and_second_slots
end
end EMClassification.Tod4
