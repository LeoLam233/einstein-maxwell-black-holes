import integration_tod3.RecoveryActualMPMollifiedDerivative
import integration_tod3.RecoveryActualMPRadialMollification
import integration_tod3.RecoveryActualMPAnnularL1

/-! Original harmonic potential, its same annular restriction, and
actual finite convolution on an ordinary ball. This is the local
regularity input to the manuscript's physical puncture Green face. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actual_MP_bump_centered_radial_mass (ρ : ℝ) (ρ0 : 0<ρ) (z : SpaceModel) :
    (∫ y : SpaceModel,actualMPBumpRadial ρ ‖y-z‖)=1 := by
  have e : (fun y : SpaceModel=>actualMPBumpRadial ρ ‖y-z‖)=fun y=>actualMPBump ρ (y+(-z)) := by
    funext y
    rw [←sub_eq_add_neg,actual_MP_bump_radial_exact ρ ρ0]
  rw [e,integral_add_right_eq_self (μ:=volume) (actualMPBump ρ) (-z),actual_MP_bump_unit_mass ρ ρ0]

theorem actual_MP_same_annular_mollification_at
    (V : SpaceModel→ℝ) (S : Set SpaceModel) (ρ : ℝ) (ρ0 : 0<ρ) (z : SpaceModel)
    (sub : closedBall z ρ⊆S) (hV : ContinuousOn V S)
    (mean : ∀ r∈Ioo (0:ℝ) ρ,actualMPSphericalMean V z r=4*Real.pi*V z) :
    actualMPMollified ρ (S.indicator V) z=V z := by
  let k := actualMPBumpRadial ρ
  have kc : Continuous k :=
    continuous_const.mul (Real.smoothTransition.continuous.comp
      (continuous_const.sub ((continuous_const.mul continuous_id).pow 2)))
  have out : ∀ r≥ρ,k r=0 := fun r hr=>actual_MP_bump_radial_zero ρ r ρ0 hr
  have I := actual_MP_radial_test_integrable_in_actual_regular_ball V z k ρ out kc (hV.mono sub)
  have K := actual_MP_radial_test_integrable_in_actual_regular_ball
    (fun _=>(1:ℝ)) z k ρ out kc continuousOn_const
  have K' : Integrable (fun y : SpaceModel=>k ‖y-z‖) volume := by simpa only [mul_one] using K
  have H := actual_MP_radial_average_preserves_with_true_unit_mass V z k ρ out mean I K'
    (actual_MP_bump_centered_radial_mass ρ ρ0 z)
  unfold actualMPMollified
  rw [←H]
  apply integral_congr_ae
  refine Eventually.of_forall (fun y=>?_ )
  change S.indicator V y*actualMPBump ρ (z-y)=k ‖y-z‖*V y
  rw [actual_MP_bump_radial_exact ρ ρ0,norm_sub_rev z y]
  change S.indicator V y*k ‖y-z‖=k ‖y-z‖*V y
  by_cases hy : y∈closedBall z ρ
  · rw [indicator_of_mem (sub hy),mul_comm]
  · have h : ρ≤‖y-z‖ := (not_le.mp (by simpa only [mem_closedBall,dist_eq_norm] using hy)).le
    rw [out _ h,mul_zero,zero_mul]

theorem actual_MP_norm_gradient_paid_by_same_annulus
    (V : SpaceModel→ℝ) (a x : SpaceModel) (r ρ C : ℝ) (ρ0 : 0<ρ)
    (S : Set SpaceModel) (K : IsCompact S) (hV : ContinuousOn V S)
    (sub : ∀ z∈ball x ρ,closedBall z ρ⊆S)
    (mean : ∀ z∈ball x ρ,∀ t∈Ioo (0:ℝ) ρ,actualMPSphericalMean V z t=4*Real.pi*V z)
    (B : ∀ (d : ℝ) (w : SpaceModel),0<d → ‖fderiv ℝ (actualMPBump d) w‖≤C/d^4)
    (M : (∫ y in S,|V y|)≤r^2)
    (_a_read : a=a) :
    ‖fderiv ℝ V x‖≤(C/ρ^4)*r^2 := by
  let W := S.indicator V
  have WI : Integrable W volume := (integrable_indicator_iff K.isClosed.measurableSet).mpr
    (hV.integrableOn_compact K)
  have Ev : ∀ᶠ z in 𝓝 x,z∈ball x ρ := ball_mem_nhds x ρ0
  have E : actualMPMollified ρ W=ᶠ[𝓝 x] V :=
    Ev.mono (fun z hz=>actual_MP_same_annular_mollification_at V S ρ ρ0 z
      (sub z hz) hV (mean z hz))
  obtain ⟨D,Q⟩ := actual_MP_mollified_hasFrDeriv_with_budget C B ρ ρ0 W WI x
  have t : (∫ y,|W y|)=∫ y in S,|V y| := by
    have t' : (fun y=>|W y|)=S.indicator (fun y=>|V y|) := by
      funext y
      change |S.indicator V y| = S.indicator (fun y=>|V y|) y
      by_cases h : y∈S
      · rw [indicator_of_mem h,indicator_of_mem h]
      · rw [indicator_of_notMem h,indicator_of_notMem h,abs_zero]
    rw [t',integral_indicator K.isClosed.measurableSet]
  rw [←E.fderiv_eq,D.fderiv]
  rw [t] at Q
  have p : 0≤C/ρ^4 := (norm_nonneg _).trans (B ρ x ρ0)
  exact Q.trans (mul_le_mul_of_nonneg_left M p)

#print axioms actual_MP_bump_centered_radial_mass
#print axioms actual_MP_same_annular_mollification_at
#print axioms actual_MP_norm_gradient_paid_by_same_annulus
end
end EMClassification.Tod3.Recovery

