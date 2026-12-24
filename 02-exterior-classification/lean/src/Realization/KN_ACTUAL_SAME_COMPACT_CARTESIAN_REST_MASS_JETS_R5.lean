import TOD2_REALIZATION_KN_ACTUAL_SHIFTED_COMPACT_METRIC_ALL_AXES_R6
import TOD2_REALIZATION_KN_ACTUAL_COMPACT_METRIC_FIRST_MASS_AND_SECOND_PROFILES_R3
import TOD2_REALIZATION_ACTUAL_COMPACT_PROFILE_TIMES_TRUE_RADIUS_POWER_ALL_JETS_R4

/-! A single Cartesian chart gives the original mass monopole and
all angularly uniform residual derivatives. No alternate model or
direction-by-direction limiting chart is introduced. -/
namespace EMClassification.KNConverse
open Set Filter Function Metric ConverseGlue
open scoped ContDiff Manifold Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
local notation "E" => SpaceTimeModel

def knActualCompactResidualProfile (P:Parameters) (i j:Ix4) (z:ℝ×SpaceModel) : ℝ :=
  let q:=z.1
  let n:=WithLp.ofLp z.2
  Fin.cases (Fin.cases (knActualShiftedCompactTimeMassResidual P q n)
      (fun b:Ix3=>knActualShiftedCompactMixedQuadratic P q n b) j)
    (fun a:Ix3=>Fin.cases (knActualShiftedCompactMixedQuadratic P q n a)
      (fun b:Ix3=>knActualShiftedCompactSpaceMassResidual P q n a b) j) i

def knActualRestMassResidualInSameCartesian
    (P:Parameters) (i j:Ix4) (x:SpaceModel) : ℝ :=
  knActualCompactMetricSlots P (‖x‖⁻¹) (WithLp.ofLp (originalActualEuclideanDirection x)) i j-
    (eta i j+(if i=j then 2*P.M/‖x‖ else 0))

theorem kn_actual_same_compact_physical_residual_profiles_smooth
    (P:Parameters) (i j:Ix4) :
    ContDiffOn ℝ ∞ (knActualCompactResidualProfile P i j) (knActualFarProfileRoom P) := by
  refine Fin.cases ?_ (fun a=>?_) i <;> refine Fin.cases ?_ (fun b=>?_) j
  · exact (kn_actual_shifted_mass_residual_profiles_smooth_in_true_far_room P 0 0).1
  · exact (kn_actual_same_cartesian_compact_profiles_are_smooth P b b).2
  · exact (kn_actual_same_cartesian_compact_profiles_are_smooth P a a).2
  · exact (kn_actual_shifted_mass_residual_profiles_smooth_in_true_far_room P a b).2

theorem kn_actual_same_cartesian_metric_residual_exact_second_weight
    (P:Parameters) (x:SpaceModel) (X:originalActualRadiusDirection x∈knActualFarProfileRoom P)
    (i j:Ix4) :
    knActualRestMassResidualInSameCartesian P i j x=
      (‖x‖⁻¹)^2*knActualCompactResidualProfile P i j (originalActualRadiusDirection x) := by
  let q:=‖x‖⁻¹
  let n:=WithLp.ofLp (originalActualEuclideanDirection x)
  have hS:knActualShiftedCompactSigma P q n≠0:=X.1
  have F₀ := (kn_actual_shifted_compact_exact_mass_residuals P q n hS 0 0).1
  refine Fin.cases ?_ (fun a=>?_) i <;> refine Fin.cases ?_ (fun b=>?_) j
  · change -1+q*(knActualShiftedCompactPotential P q/knActualShiftedCompactSigma P q n)-
        (-1+2*P.M/‖x‖)=q^2*knActualShiftedCompactTimeMassResidual P q n
    rw [F₀,div_eq_mul_inv]
    change -1+q*(2*P.M+q*knActualShiftedCompactTimeMassResidual P q n)-
      (-1+2*P.M*q)=q^2*knActualShiftedCompactTimeMassResidual P q n
    ring
  · simp [knActualRestMassResidualInSameCartesian,knActualCompactMetricSlots,knActualCompactResidualProfile,
      originalActualRadiusDirection,eta,Ne.symm (Fin.succ_ne_zero b)]
  · simp [knActualRestMassResidualInSameCartesian,knActualCompactMetricSlots,knActualCompactResidualProfile,
      originalActualRadiusDirection,eta,Fin.succ_ne_zero]
  · have F := (kn_actual_shifted_compact_exact_mass_residuals P q n hS a b).2
    change ((if a=b then 1 else 0)+q*knActualShiftedCompactSpatialLinear P q n a b)-
      (eta a.succ b.succ+(if a.succ=b.succ then 2*P.M/‖x‖ else 0))=
      q^2*knActualShiftedCompactSpaceMassResidual P q n a b
    rw [F,div_eq_mul_inv]
    change ((if a=b then 1 else 0)+q*((if a=b then 2*P.M else 0)+
      q*knActualShiftedCompactSpaceMassResidual P q n a b))-
      (eta a.succ b.succ+(if a.succ=b.succ then 2*P.M*q else 0))=
      q^2*knActualShiftedCompactSpaceMassResidual P q n a b
    by_cases H:a=b
    · subst b
      simp [eta,Fin.succ_ne_zero]
      ring
    · have V:a.succ≠b.succ:=fun h=>H (Fin.succ_inj.mp h)
      simp [eta,H,V]
      ring

theorem kn_actual_same_shifted_cartesian_metric_has_uniform_weight_two_remainder
    (P:Parameters) :
    ∃R≥1,∀n:ℕ,∀i j:Ix4,∃C>0,∀x:SpaceModel,R<‖x‖→
      ‖iteratedFDeriv ℝ n (knActualRestMassResidualInSameCartesian P i j) x‖≤C/‖x‖^(n+2) := by
  obtain ⟨O,η,η₀,Room⟩:=kn_actual_same_BL_compact_profile_has_genuine_far_room P
  let R:=max (1:ℝ) (max η⁻¹ (outer P-P.M+1))
  have R₁ : 1≤R:=le_max_left _ _
  have Rη : η⁻¹≤R:=(le_max_left _ _).trans (le_max_right _ _)
  refine ⟨R,R₁,fun n i j=>?_⟩
  let v:=knActualCompactResidualProfile P i j
  let f:=fun y:SpaceModel=>(‖y‖⁻¹)^2*v (originalActualRadiusDirection y)
  obtain ⟨C,C₀,B⟩:=original_actual_compact_profile_times_radius_power_all_jets R η R₁ η₀ Rη v
    (knActualFarProfileRoom P) O Room (kn_actual_same_compact_physical_residual_profiles_smooth P i j) 2 n
  refine ⟨C,C₀,fun x X=>?_⟩
  have maps (y:SpaceModel) (Y:R<‖y‖):originalActualRadiusDirection y∈knActualFarProfileRoom P:=by
    have r:0<‖y‖:=zero_lt_one.trans (R₁.trans_lt Y)
    have h : ‖y‖⁻¹≤η:=by
      rw [show η=(η⁻¹)⁻¹ from (inv_inv η).symm]
      exact (inv_le_inv₀ r (inv_pos.mpr η₀)).mpr (Rη.trans Y.le)
    apply Room
    refine ⟨⟨(inv_pos.mpr r).le,h⟩,?_⟩
    change dist (‖y‖⁻¹ • y) 0=1
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr r),inv_mul_cancel₀ r.ne']
  have K : knActualRestMassResidualInSameCartesian P i j=ᶠ[𝓝 x] f:=
    ((isOpen_lt continuous_const continuous_norm).eventually_mem X).mono
      (fun y Y=>kn_actual_same_cartesian_metric_residual_exact_second_weight P y (maps y Y) i j)
  have J : knActualRestMassResidualInSameCartesian P i j=ᶠ[𝓝[(univ:Set SpaceModel)] x] f:=by
    simpa only [nhdsWithin_univ] using K
  have Eq : iteratedFDeriv ℝ n (knActualRestMassResidualInSameCartesian P i j) x=
      iteratedFDeriv ℝ n f x:=by
    simpa only [iteratedFDerivWithin_univ] using J.iteratedFDerivWithin_eq (𝕜:=ℝ) K.eq_of_nhds n
  rw [Eq]
  exact B x X

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_same_compact_physical_residual_profiles_smooth
#print axioms EMClassification.KNConverse.kn_actual_same_cartesian_metric_residual_exact_second_weight
#print axioms EMClassification.KNConverse.kn_actual_same_shifted_cartesian_metric_has_uniform_weight_two_remainder
