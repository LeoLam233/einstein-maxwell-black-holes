import TOD4_SCHAUDER_NEWTON_ACTUAL_NEAR_HOLDER_R3
import TOD4_SCHAUDER_NEWTON_ACTUAL_CENTER_SHIFT_SHELL_R2

/-! Exact shifted Newton ball moments and the critical truncated
first source moment. Both integrals are on real Cartesian Haar
volume; the logarithmic price is generated, not prescribed. -/
namespace EMClassification.Tod3.RestNewton
open Set Filter Function Metric MeasureTheory Tod4
open scoped Topology ContDiff ENNReal
noncomputable section
set_option autoImplicit false

def actualRestNewtonNear (a : SpaceModel) (R q : ℝ) (x : SpaceModel) : ℝ :=
  graphNewtonNearHolder (q+3) R ‖x-a‖

theorem actual_rest_Newton_shifted_near_power (a : SpaceModel) (R q : ℝ)
    (R0 : 0<R) (q0 : -3<q) :
    Integrable (actualRestNewtonNear a R q) volume ∧
      (∫ x,actualRestNewtonNear a R q x)=(4*Real.pi)*(R^(q+3)/(q+3)) := by
  let μ : Measure SpaceModel := volume
  let F := fun z : SpaceModel=>graphNewtonNearHolder (q+3) R ‖z‖
  let Y := fun x : SpaceModel=>x-a
  have m : MeasurePreserving Y μ μ := by
    change MeasurePreserving (fun x : SpaceModel=>x-a) μ μ
    simpa only [sub_eq_add_neg] using measurePreserving_add_right μ (-a)
  have iso : Isometry Y := by
    intro x y
    rw [edist_dist,edist_dist,dist_eq_norm,dist_eq_norm]
    congr 1
    dsimp [Y]
    abel
  obtain ⟨I,E⟩ := actualNewton_full_nearHolder_radial (q+3) R (by linarith only [q0]) R0
  have P := m.integrable_comp_emb (g:=F) iso.isClosedEmbedding.measurableEmbedding
  refine ⟨P.mpr I,?_⟩
  calc
    _=∫ z,F z ∂μ := m.integral_comp iso.isClosedEmbedding.measurableEmbedding F
    _=_ := E

theorem actual_rest_Newton_near_power_at_nonzero_point
    (a x : SpaceModel) (R q : ℝ) (hx : x≠a) (X : ‖x-a‖<R) :
    actualRestNewtonNear a R q x=‖x-a‖^q := by
  have p : 0<‖x-a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  unfold actualRestNewtonNear graphNewtonNearHolder
  rw [indicator_of_mem (show ‖x-a‖∈Ioo (0:ℝ) R from ⟨p,X⟩),show q+3-3=q by ring]

def actualRestCriticalMomentDensity (x : SpaceModel) : ℝ := ‖x‖/(1+‖x‖)^4

theorem actual_rest_critical_true_truncated_first_moment (R : ℝ) (R1 : 1≤R) :
    IntegrableOn actualRestCriticalMomentDensity (closedBall (0:SpaceModel) R) volume ∧
      (∫ x in closedBall (0:SpaceModel) R,actualRestCriticalMomentDensity x)≤
        (volume : Measure SpaceModel).real (closedBall 0 1)+(4*Real.pi)*Real.log R := by
  let μ : Measure SpaceModel := volume
  let U := closedBall (0:SpaceModel) 1
  let K := closedBall (0:SpaceModel) R
  let G := graphNewtonShellPrice 1 R
  let B := fun x=>U.indicator (fun _=>(1:ℝ)) x+G x
  have F : Continuous actualRestCriticalMomentDensity := by
    unfold actualRestCriticalMomentDensity
    exact continuous_norm.div ((continuous_const.add continuous_norm).pow 4)
      (fun x=>pow_ne_zero _ (by positivity : (1+‖x‖:ℝ)≠0))
  have I : IntegrableOn actualRestCriticalMomentDensity K μ :=
    F.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have Uc : IsCompact U := isCompact_closedBall _ _
  have UI : Integrable (U.indicator (fun _=>(1:ℝ))) μ :=
    (integrable_indicator_iff Uc.measurableSet).mpr (integrableOn_const Uc.measure_lt_top.ne)
  obtain ⟨GI,GE⟩ := actualNewton_shell_rpow_integral 1 R zero_lt_one R1
  have BI : Integrable B μ := UI.add GI
  have B0 (x : SpaceModel) : 0≤B x := by
    exact add_nonneg (indicator_nonneg (fun _ _=>zero_le_one) x)
      (indicator_nonneg (fun y _=>Real.rpow_nonneg (norm_nonneg y) _) x)
  have bound (x : SpaceModel) (hx : x∈K) : actualRestCriticalMomentDensity x≤B x := by
    have z : 0≤‖x‖ := norm_nonneg x
    have p : 0<1+‖x‖ := by positivity
    have zR : ‖x‖≤R := by simpa only [K,mem_closedBall,dist_zero_right] using hx
    by_cases s : ‖x‖≤1
    · have z1 : (1:ℝ)≤1+‖x‖ := by linarith only [z]
      have zw : 1≤(1+‖x‖)^4 := by
        simpa only [one_pow] using (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) z1 4)
      have F := div_le_self z zw
      have g : 0≤G x :=
        indicator_nonneg (fun y _=>Real.rpow_nonneg (norm_nonneg y) _) x
      change ‖x‖/(1+‖x‖)^4≤_
      rw [show B x=1+G x by
        unfold B
        rw [indicator_of_mem (show x∈U by simpa only [U,mem_closedBall,dist_zero_right] using s)]]
      exact F.trans (s.trans (le_add_of_nonneg_right g))
    · have s0 : 0<‖x‖ := zero_lt_one.trans (lt_of_not_ge s)
      have xR : x∈graphNewtonAnnulus 1 R := ⟨(lt_of_not_ge s).le,zR⟩
      have A : ‖x‖/(1+‖x‖)^4≤(‖x‖^3)⁻¹ := by
        rw [←one_div]
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        have M := pow_le_pow_left₀ z (show ‖x‖≤1+‖x‖ by linarith) 4
        simpa only [one_mul,show ‖x‖*‖x‖^3=‖x‖^4 by ring] using M
      have GN : G x=(‖x‖^3)⁻¹ := by
        unfold G graphNewtonShellPrice
        rw [indicator_of_mem xR,show (-3:ℝ)= -(↑(3:ℕ):ℝ) by norm_num,
          Real.rpow_neg z,Real.rpow_natCast]
      have F : 0≤U.indicator (fun _=>(1:ℝ)) x := indicator_nonneg (fun _ _=>zero_le_one) x
      rw [←GN] at A
      exact A.trans (le_add_of_nonneg_left F)
  refine ⟨I,?_⟩
  calc
    _≤∫ x in K,B x := integral_mono_ae I BI.integrableOn
      ((ae_restrict_mem (μ:=μ) isClosed_closedBall.measurableSet).mono bound)
    _≤∫ x,B x := by
      rw [←setIntegral_univ (f:=B) (μ:=μ)]
      exact setIntegral_mono_set BI.integrableOn (Eventually.of_forall B0)
        (Eventually.of_forall (fun _ _=>mem_univ _))
    _=_ := by
      unfold B
      rw [integral_add UI GI,integral_indicator Uc.measurableSet,integral_const,smul_eq_mul,mul_one,GE,div_one]
      simp [μ,U,Measure.real]

#print axioms actual_rest_Newton_shifted_near_power
#print axioms actual_rest_critical_true_truncated_first_moment
end
end EMClassification.Tod3.RestNewton