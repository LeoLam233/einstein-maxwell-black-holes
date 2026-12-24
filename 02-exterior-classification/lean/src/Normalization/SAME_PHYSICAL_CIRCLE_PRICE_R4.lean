import TOD2_NORM_CIRCLE_INTERVAL_ENERGY_R4
import TOD2_NORM_TRANSVERSE_CLOSED_LOOP_STOKES_R5
import TOD2_NORM_PHYSICAL_TWIST_ON_SAME_PLANAR_SECTION_R6

/-! Apply C30R L581 to an actual physical polar circle in
the original lifted section. Its complex potential and its
twist are evaluated on exactly the same curve. -/
namespace EMClassification
open Set Filter Function MeasureTheory Tod4
open scoped ContDiff Real Topology
noncomputable section
set_option maxRecDepth 4150
set_option maxHeartbeats 2200000

theorem norm_actual_angular_complex_rows (Φ : NormPlane→ℂ)
    (x u : NormPlane) (hΦ : DifferentiableAt ℝ Φ x) :
    (fderiv ℝ (fun y=> (Φ y).re) x u=(fderiv ℝ Φ x u).re) ∧
    (fderiv ℝ (fun y=> (Φ y).im) x u=(fderiv ℝ Φ x u).im) := by
  have a := (Complex.reCLM.hasFDerivAt.comp x hΦ.hasFDerivAt).fderiv
  have b := (Complex.imCLM.hasFDerivAt.comp x hΦ.hasFDerivAt).fderiv
  exact ⟨congrArg (fun T:NormPlane→L[ℝ]ℝ=>T u) a,
    congrArg (fun T:NormPlane→L[ℝ]ℝ=>T u) b⟩

theorem norm_original_twist_same_circle_actual_energy
    (form : SectionCovector NormPlane) (Φ : NormPlane→ℂ)
    (cform : Differentiable ℝ form) (cΦ : ContDiff ℝ 2 Φ)
    (same : ∀x u v,sectionExteriorAt form x u v=
      4*(star (fderiv ℝ Φ x u)*fderiv ℝ Φ x v).im)
    (r : ℝ) (hr : 0<r) :
    |∫θ in Ioo (-Real.pi) Real.pi,
      form (normPhysicalCircle r θ) (normPhysicalCircleVelocity r θ)|≤
      (4*Real.pi)*r^2*(∫θ in Ioo (-Real.pi) Real.pi,
        ‖fderiv ℝ Φ (normPhysicalCircle r θ)‖^2) := by
  let P := fun x=> (Φ x).re
  let Q := fun x=> (Φ x).im
  have PP : ContDiff ℝ 2 P := Complex.reCLM.contDiff.comp cΦ
  have QQ : ContDiff ℝ 2 Q := Complex.imCLM.contDiff.comp cΦ
  have df := cΦ.differentiable (by decide)
  have rows (x u v : NormPlane) : sectionExteriorAt form x u v=
      4*(fderiv ℝ P x u*fderiv ℝ Q x v-fderiv ℝ P x v*fderiv ℝ Q x u) := by
    obtain ⟨Pu,Qu⟩ := norm_actual_angular_complex_rows Φ x u (df x)
    obtain ⟨Pv,Qv⟩ := norm_actual_angular_complex_rows Φ x v (df x)
    change fderiv ℝ P x u=_ at Pu
    change fderiv ℝ P x v=_ at Pv
    change fderiv ℝ Q x u=_ at Qu
    change fderiv ℝ Q x v=_ at Qv
    rw [same x u v,Pu,Pv,Qu,Qv,Complex.mul_im]
    simp only [Complex.star_def,Complex.conj_re,Complex.conj_im]
    ring
  let y := normPhysicalCircle r
  let v := normPhysicalCircleVelocity r
  let γ := fun t:ℝ=>y (t-Real.pi)
  let γ₁ := fun t:ℝ=>v (t-Real.pi)
  have yD (t : ℝ) : HasDerivAt y (v t) t := norm_actual_circle_parametric_velocity r t
  have cg (t : ℝ) : HasDerivAt γ (γ₁ t) t := by
    have tD : HasDerivAt (fun s:ℝ=>s-Real.pi) 1 t := (hasDerivAt_id t).sub_const _
    have H := (yD (t-Real.pi)).hasFDerivAt.comp_hasDerivAt t tD
    simpa only [γ,γ₁,Function.comp_def,ContinuousLinearMap.toSpanSingleton_apply,one_smul] using H
  have vg : Continuous γ₁ := by
    unfold γ₁ v normPhysicalCircleVelocity
    fun_prop
  have loop : γ (2*Real.pi)=γ 0 := by
    unfold γ y normPhysicalCircle
    rw [show (2*Real.pi-Real.pi)=Real.pi by ring,zero_sub]
    simp
  have L := norm_actual_twist_circulation_shift_to_basepoint form P Q cform PP QQ rows γ γ₁
    (2*Real.pi) (by positivity) (continuous_iff_continuousAt.mpr (fun t=>(cg t).continuousAt)) vg cg loop
  let Ψ := fun t=>Φ (y t)
  let V := fun t=>fderiv ℝ Φ (y t) (v t)
  let J := fun t=>2*(star (Ψ t-Ψ (-Real.pi))*V t).im
  let F := fun t=>form (y t) (v t)
  have Jid (t : ℝ) : J (t-Real.pi)=
      2*((P (γ t)-P (γ 0))*fderiv ℝ Q (γ t) (γ₁ t)-
        (Q (γ t)-Q (γ 0))*fderiv ℝ P (γ t) (γ₁ t)) := by
    obtain ⟨dP,dQ⟩ := norm_actual_angular_complex_rows Φ (γ t) (γ₁ t) (df _)
    change fderiv ℝ P (γ t) (γ₁ t)=_ at dP
    change fderiv ℝ Q (γ t) (γ₁ t)=_ at dQ
    rw [dP,dQ]
    have eq := norm_actual_complex_circle_wedge_read (Ψ (t-Real.pi)) (Ψ (-Real.pi)) (V (t-Real.pi))
    simpa only [J,Ψ,P,Q,γ,γ₁,zero_sub] using eq
  change (∫t in (0:ℝ)..(2*Real.pi),F (t-Real.pi))=
      ∫t in (0:ℝ)..(2*Real.pi),2*((P (γ t)-P (γ 0))*fderiv ℝ Q (γ t) (γ₁ t)-
        (Q (γ t)-Q (γ 0))*fderiv ℝ P (γ t) (γ₁ t)) at L
  simp_rw [←Jid] at L
  rw [intervalIntegral.integral_comp_sub_right,intervalIntegral.integral_comp_sub_right,
    zero_sub,show (2*Real.pi-Real.pi)=Real.pi by ring] at L
  have Y : Continuous y := continuous_iff_continuousAt.mpr (fun t=>(yD t).continuousAt)
  have Vc : Continuous v := by unfold v normPhysicalCircleVelocity;fun_prop
  have cV : Continuous V := ((cΦ.fderiv_right (m:=1) (by decide)).continuous.comp Y).clm_apply Vc
  have dΨ (t:ℝ) (_ : t∈Ioo (-Real.pi) Real.pi) : HasDerivAt Ψ (V t) t :=
    (norm_actual_angular_field_derivative Φ r t (df _) hr.le).1
  have order : -Real.pi<Real.pi := by linarith only [Real.pi_pos]
  have U := norm_actual_twist_oscillation_on_interval Ψ V (-Real.pi) Real.pi order
    (cΦ.continuous.comp Y).continuousOn cV.continuousOn dΨ
  change |∫θ in (-Real.pi)..Real.pi,J θ|≤_ at U
  rw [←L] at U
  have Jc : Continuous (fun t=>‖fderiv ℝ Φ (y t)‖^2) :=
    (((cΦ.fderiv_right (m:=1) (by decide)).continuous.comp Y).norm).pow 2
  have Du (t:ℝ) (_ : t∈Icc (-Real.pi) Real.pi) :
      ‖V t‖^2 ≤ r^2*‖fderiv ℝ Φ (y t)‖^2 :=
    (norm_actual_angular_field_derivative Φ r t (df _) hr.le).2
  have A : IntervalIntegrable (fun t=>‖V t‖^2) volume (-Real.pi) Real.pi :=
    (cV.norm.pow 2).intervalIntegrable _ _
  have B : IntervalIntegrable (fun t=>r^2*‖fderiv ℝ Φ (y t)‖^2) volume (-Real.pi) Real.pi :=
    (continuous_const.mul Jc).intervalIntegrable _ _
  have I := intervalIntegral.integral_mono_on order.le A B Du
  rw [intervalIntegral.integral_const_mul] at I
  have H := U.trans (mul_le_mul_of_nonneg_left I (by linarith only [Real.pi_pos]))
  rw [show (2*(Real.pi- -Real.pi))=4*Real.pi by ring,mul_assoc] at H
  simp only [intervalIntegral.integral_of_le order.le,integral_Ioc_eq_integral_Ioo] at H
  exact H.trans_eq (by ring)

end
end EMClassification
#print axioms EMClassification.norm_actual_angular_complex_rows
#print axioms EMClassification.norm_original_twist_same_circle_actual_energy

