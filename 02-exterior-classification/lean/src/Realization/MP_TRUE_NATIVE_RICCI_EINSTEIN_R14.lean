import TOD2_REALIZATION_MP_TRUE_NATIVE_CONNECTION_WORDS_R14
import TOD2_REALIZATION_MP_ACTUAL_STATIC_FOUR_STRESS_R3

/-! At every actual point off the finitely many centers,
the native MP metric and its native signed field satisfy
the original Einstein equation. The Γ word is differentiated
on a true open puncture-complement germ, not manufactured
from its point value. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped Matrix BigOperators Topology ContDiff
noncomputable section
set_option maxRecDepth 4830
set_option maxHeartbeats 4620000
local notation "V" => SpaceTimeModel

namespace MPCenters
variable {k:ℕ}

def actualMPFullNativeLogGradient (P:MPCenters k) (z:V) : MPIndex→ℝ :=
  P.actualMPAmbientLogGradient (normMPNativeSpatialProjection z)

def actualMPFullNativeFaraday (P:MPCenters k) : Cov2 :=
  fun z=>mpStaticLogElectricFaraday (P.actualMPFullNativeH z) (P.actualMPFullNativeLogGradient z)

theorem actualMP_true_native_log_discriminant_and_connection
    (P:MPCenters k) (z:V) (x:P.Exterior) (Z:normMPNativeSpatialProjection z=x.val)
    (s a i j:Ix4) :
    let H := P.actualMPFullNativeH z
    let u := P.actualMPAmbientLogGradient x.val
    let w := P.actualMPAmbientLogHessian x.val
    chartPartial (fun y=>christoffel P.actualMPFullNativeMetric y a i j) z s=
      mpStaticFullGammaWord ((H⁻¹)^4) u w s a i j := by
  intro Hz u w
  let H := P.actualMPFullNativeH
  let A := fun y:V=>((H y)⁻¹)^4
  let U := P.actualMPFullNativeLogGradient
  have h₀ : 0<H z := by unfold H actualMPFullNativeH;change 0<P.actualMPAmbientH (normMPNativeSpatialProjection z);rw [Z];exact P.actualMPAmbientH_pos _
  obtain ⟨Hr,_⟩ := P.actualMP_native_exterior_smooth_field_and_axis_gradient x
  obtain ⟨_,Ur⟩ := P.actualMP_native_exterior_log_first_grad_smooth x
  have Hd : DifferentiableAt ℝ H z :=
    (show DifferentiableAt ℝ P.actualMPAmbientH (normMPNativeSpatialProjection z) from
      Z.symm ▸ Hr.differentiableAt (by simp)).comp z normMPNativeSpatialProjection.differentiableAt
  have Ad : DifferentiableAt ℝ A z := (Hd.inv h₀.ne').pow 4
  have Ud (i:MPIndex) : DifferentiableAt ℝ (fun y=>U y i) z :=
    (show DifferentiableAt ℝ (fun y=>P.actualMPAmbientLogGradient y i) (normMPNativeSpatialProjection z) from
      Z.symm ▸ (Ur i).differentiableAt (by simp)).comp z normMPNativeSpatialProjection.differentiableAt
  have un : U z=u := by unfold U actualMPFullNativeLogGradient;rw [Z]
  have hrow (s:Ix4) : fderiv ℝ H z (eAxis s)=H z*Fin.cases (0:ℝ) u s := by
    have t := (P.actualMP_native_all_cartesian_scalar_and_log_words z x Z s 0).1
    change fderiv ℝ H z (eAxis s)=_ at t
    rw [t]
    refine Fin.cases ?_ (fun i=>?_) s
    · simp
    · change P.actualMPAmbientAxisGradient x.val i=H z*(P.actualMPAmbientAxisGradient x.val i/P.actualMPAmbientH x.val)
      have e : H z=P.actualMPAmbientH x.val := by unfold H actualMPFullNativeH;change P.actualMPAmbientH (normMPNativeSpatialProjection z)=_;rw [Z]
      rw [e]
      field_simp [(P.actualMPAmbientH_pos x.val).ne']
  have Da (s:Ix4) : chartPartial A z s=Fin.cases 0 (fun i:MPIndex=> -4*A z*U z i) s := by
    have f := congrArg (fun L:V→L[ℝ]ℝ=>L (eAxis s)) ((((hasDerivAt_inv h₀.ne').hasFDerivAt.comp z Hd.hasFDerivAt).pow 4).fderiv)
    change (fderiv ℝ A z) (eAxis s)=_ at f
    unfold chartPartial
    rw [f,un]
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,_root_.smul_apply,smul_eq_mul,hrow]
    refine Fin.cases ?_ (fun i=>?_) s
    · simp
    · simp only [Fin.cases_succ,A,Function.comp_apply]
      field_simp [h₀.ne']
      have pp : H z ^ 3 * (H z)⁻¹ ^ 3 = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ h₀.ne', one_pow]
      linear_combination -4 * u i * pp
  have Du (s:Ix4) (i:MPIndex) :
      chartPartial (fun y=>U y i) z s=Fin.cases (0:ℝ) (fun j:MPIndex=>w j i) s :=
    (P.actualMP_native_all_cartesian_scalar_and_log_words z x Z 0 s).2.2 i
  have O : IsOpen ((normMPNativeSpatialProjection : V→Spatial) ⁻¹' (Set.range P.center)ᶜ) :=
    (Set.finite_range P.center).isClosed.isOpen_compl.preimage normMPNativeSpatialProjection.continuous
  have hz : z∈(normMPNativeSpatialProjection : V→Spatial) ⁻¹' (Set.range P.center)ᶜ := by
    change normMPNativeSpatialProjection z∉Set.range P.center
    rw [Z]
    rintro ⟨i,hi⟩
    exact x.property i hi.symm
  have eq : (fun y=>christoffel P.actualMPFullNativeMetric y a i j)=ᶠ[𝓝 z]
      (fun y=>mpStaticFullGamma (A y) (U y) a i j) := by
    filter_upwards [O.mem_nhds hz] with y hy
    have Y : ∀i:Fin k,normMPNativeSpatialProjection y≠P.center i :=
      fun m hm=>hy ⟨m,hm.symm⟩
    exact P.actualMP_true_native_Christoffel_slot y ⟨normMPNativeSpatialProjection y,Y⟩ rfl a i j
  unfold chartPartial
  rw [eq.fderiv_eq]
  change chartPartial (fun y=>mpStaticFullGamma (A y) (U y) a i j) z s=_
  rw [norm_MP_actual_static_connection_first_word_from_native_fields A U w z Ad Ud Da Du s a i j,un]

theorem actualMP_true_native_Einstein_original_equation
    (P:MPCenters k) (z:V) (x:P.Exterior) (Z:normMPNativeSpatialProjection z=x.val) (i j:Ix4) :
    ricci P.actualMPFullNativeMetric z i j=
      2*emStress P.actualMPFullNativeMetric P.actualMPFullNativeFaraday z i j := by
  let H := P.actualMPFullNativeH z
  let u := P.actualMPAmbientLogGradient x.val
  let w := P.actualMPAmbientLogHessian x.val
  have H0 : 0<H := by
    change 0<P.actualMPAmbientH (normMPNativeSpatialProjection z)
    rw [Z]
    exact P.actualMPAmbientH_pos x.val
  have un : P.actualMPFullNativeLogGradient z=u := by
    unfold actualMPFullNativeLogGradient
    rw [Z]
  obtain ⟨_,_,S,L⟩ := P.actualMP_true_log_first_second_and_harmonic x
  have curv : ricci P.actualMPFullNativeMetric z i j=mpStaticFullNativeRicci ((H⁻¹)^4) u w i j := by
    unfold ricci mpStaticFullNativeRicci
    simp_rw [P.actualMP_true_native_log_discriminant_and_connection z x Z,
      P.actualMP_true_native_Christoffel_slot z x Z]
    rw [Finset.sum_add_distrib]
  have stress : emStress P.actualMPFullNativeMetric P.actualMPFullNativeFaraday z i j=
      emStress (fun _=>mpStaticNativeMetric H) (fun _=>mpStaticLogElectricFaraday H u) z i j := by
    unfold emStress raiseTwo actualMPFullNativeMetric actualMPFullNativeFaraday
    rw [un]
  rw [curv,stress,norm_MP_full_native_log_harmonic_Ricci _ u w S L,
    norm_MP_static_full_EM_stress_exact H H0.ne' u z]

end MPCenters
end
end EMClassification
#print axioms EMClassification.MPCenters.actualMP_true_native_log_discriminant_and_connection
#print axioms EMClassification.MPCenters.actualMP_true_native_Einstein_original_equation
