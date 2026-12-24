import integration_tod3.SpinActualTheTrueDistinguishedGrowingSpinorAndItsWeightedDiracErrorAreConstructedFromTheOriginalEndMetricJet
import integration_tod3.SpinActualOuterMixedHeightLogBudget

namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Tod4 SpinWeak SpinEnd
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000

theorem actual_spin_the_weaker_original_cartesian_graph_estimate_implies_both_nearly_flat_metric_and_true_weighted_Dirac_jet_with_exp_minus_one_third_height
    {X:Type*} {f:Filter X} (pt:X→SpaceModel) (r s:X→ℝ) (Λ:SpaceModel→ℝ) (V:SpaceModel→Ix3→ℝ) (γ h:SpatialCov2)
    (C:ℝ) (cn:0≤C) (far:Tendsto r f atTop) (clock:∀ᶠ z in f,s z=Real.log (r z))
    (read:∀ᶠ z in f,
      (∀i j,(fun y=>Λ y^2*h y i j)=ᶠ[𝓝 (pt z)] (fun y=>γ y i j-Λ y^2*V y i*V y j)) ∧
      DifferentiableAt ℝ Λ (pt z) ∧ (∀i,DifferentiableAt ℝ (fun y=>V y i) (pt z)) ∧
      (∀i j,DifferentiableAt ℝ (fun y=>γ y i j) (pt z)) ∧ (∀i j,DifferentiableAt ℝ (fun y=>h y i j) (pt z)) ∧
      |Λ (pt z)|≤C*r z ∧ (∀k,|actualGraphAxisDerivative k Λ (pt z)|≤C*(r z)^(1/24:ℝ)) ∧
      (∀i,|V (pt z) i|≤C*(r z)^(-(2:ℝ)+1/24)) ∧
      (∀i k,|actualGraphAxisDerivative k (fun y=>V y i) (pt z)|≤C*(r z)^(-(5/2:ℝ)+1/24)) ∧
      (∀i j,|γ (pt z) i j-(1:SpinRealMatrix) i j|≤C*(r z)^(-(2:ℝ)+1/24)) ∧
      (∀i j k,|actualGraphAxisDerivative k (fun y=>γ y i j) (pt z)|≤C*(r z)^(-(3:ℝ)+1/24))):
    let g:=nativeSpinConformalMetric h Λ
    Tendsto (fun z i j=>g (pt z) i j) f (𝓝 actualSpinIdentitySlots) ∧
      ∀ᶠ z in f,(Λ (pt z))^2*actualNativeMetricAxisJetCost g (pt z)≤
        (3*C^2*(C+4*C^4))*Real.exp (-(1/3:ℝ)*s z):=by
  intro g
  have pos:=far.eventually_ge_atTop (1:ℝ)
  have cost:∀ᶠ z in f,(∀i j,|g (pt z) i j-(1:SpinRealMatrix) i j|≤(C+C^4)*(r z)^(-(11/6:ℝ))) ∧
      actualNativeMetricAxisJetCost g (pt z)≤3*(C+4*C^4)*(r z)^(-(7/3:ℝ)):=by
    filter_upwards [read,pos] with z M t
    obtain ⟨same,da,dv,dg,dh,a,aD,v,vD,vv,dvv⟩:=M
    exact actual_outer_same_weak_hessian_pays_conformal_metric_matrix_jet Λ V γ h (pt z) (r z) C t cn same da dv dg dh a aD v vD vv dvv
  constructor
  · apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using ((_root_.tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<11/6)).comp far).const_mul (C+C^4))
      (Eventually.of_forall (fun _=>norm_nonneg _))
    exact cost.mono (fun z m=>by simpa only [Real.norm_eq_abs,actualSpinIdentitySlots,Function.comp_apply] using m.1 i j)
  · filter_upwards [read,cost,pos,clock] with z H E hz st
    have rp:0<r z:=zero_lt_one.trans_le hz
    have ca:0≤C*r z:=mul_nonneg cn rp.le
    have L:|Λ (pt z)|≤C*r z:=H.2.2.2.2.2.1
    have hL:(Λ (pt z))^2≤(C*r z)^2:=by
      calc (Λ (pt z))^2=|Λ (pt z)|^2:=(sq_abs _).symm
      _≤_:=sq_le_sq' ((neg_nonpos.mpr ca).trans (abs_nonneg _)) L
    have S:(r z)^2*(r z)^(-(7/3:ℝ))=Real.exp (-(1/3:ℝ)*s z):=by
      rw [st,←Real.rpow_natCast,←Real.rpow_add rp]
      rw [show ((2:ℕ):ℝ)+ -(7/3:ℝ)= -(1/3:ℝ) by norm_num,Real.rpow_def_of_pos rp,mul_comm]
    calc
      (Λ (pt z))^2*actualNativeMetricAxisJetCost g (pt z)≤(Λ (pt z))^2*(3*(C+4*C^4)*(r z)^(-(7/3:ℝ))):=mul_le_mul_of_nonneg_left E.2 (sq_nonneg _)
      _≤(C*r z)^2*(3*(C+4*C^4)*(r z)^(-(7/3:ℝ))):=mul_le_mul_of_nonneg_right hL (by positivity)
      _=(3*C^2*(C+4*C^4))*((r z)^2*(r z)^(-(7/3:ℝ))):=by ring
      _=_:=by rw [S]

#print axioms actual_spin_the_weaker_original_cartesian_graph_estimate_implies_both_nearly_flat_metric_and_true_weighted_Dirac_jet_with_exp_minus_one_third_height
end
end EMClassification.Tod3.SpinClifford