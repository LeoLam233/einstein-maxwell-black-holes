import TOD2_NORM_TRANSVERSE_TWIST_CORRECTED_PRIMITIVE_R5
import TOD2_NORM_CIRCLE_OSCILLATION_R2

/-! The exact closed-loop form of L581. Subtract the actual
potential value at the basepoint inside the integral; the
difference is an ordinary endpoint derivative, identically zero. -/
namespace EMClassification
open Set Filter Function MeasureTheory Tod4
open scoped Topology ContDiff
noncomputable section
set_option maxRecDepth 4250
set_option maxHeartbeats 2150000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem norm_actual_twist_circulation_shift_to_basepoint
    (form : SectionCovector E) (P Q : E→ℝ)
    (hform : Differentiable ℝ form) (hP : ContDiff ℝ 2 P) (hQ : ContDiff ℝ 2 Q)
    (source : ∀x u v,sectionExteriorAt form x u v=
      4*(fderiv ℝ P x u*fderiv ℝ Q x v-fderiv ℝ P x v*fderiv ℝ Q x u))
    (γ γ₁ : ℝ→E) (l : ℝ) (l0 : 0≤l)
    (cg : Continuous γ) (cdg : Continuous γ₁) (dg : ∀t,HasDerivAt γ (γ₁ t) t) (loop : γ l=γ 0) :
    let p := fun t=>P (γ t)
    let q := fun t=>Q (γ t)
    let dp := fun t=>fderiv ℝ P (γ t) (γ₁ t)
    let dq := fun t=>fderiv ℝ Q (γ t) (γ₁ t)
    (∫t in (0:ℝ)..l,form (γ t) (γ₁ t))=
      ∫t in (0:ℝ)..l,2*((p t-p 0)*dq t-(q t-q 0)*dp t) := by
  intro p q dp dq
  obtain ⟨ψ,Hψ⟩ := norm_original_twist_real_closed_has_primitive form P Q hform hP hQ source
  let F := fun t=>ψ (γ t)+2*(p 0*q t-q 0*p t)
  let W := fun t=>form (γ t) (γ₁ t)
  let K := fun t=>2*((p t-p 0)*dq t-(q t-q 0)*dp t)
  have cP : Continuous p := hP.continuous.comp cg
  have cQ : Continuous q := hQ.continuous.comp cg
  have cdp : Continuous dp := ((hP.fderiv_right (m:=1) (by decide)).continuous.comp cg).clm_apply cdg
  have cdq : Continuous dq := ((hQ.fderiv_right (m:=1) (by decide)).continuous.comp cg).clm_apply cdg
  have cW : Continuous W := (hform.continuous.comp cg).clm_apply cdg
  have cK : Continuous K := continuous_const.mul
    (((cP.sub continuous_const).mul cdq).sub ((cQ.sub continuous_const).mul cdp))
  have hF (t : ℝ) : HasDerivAt F (W t-K t) t := by
    have dψ := (Hψ (γ t)).comp_hasDerivAt t (dg t)
    have dP : HasDerivAt p (dp t) t :=
      (hP.differentiable (by decide) (γ t)).hasFDerivAt.comp_hasDerivAt t (dg t)
    have dQ : HasDerivAt q (dq t) t :=
      (hQ.differentiable (by decide) (γ t)).hasFDerivAt.comp_hasDerivAt t (dg t)
    have d₀ := dψ.add (((dQ.const_mul (p 0)).sub (dP.const_mul (q 0))).const_mul (2:ℝ))
    change HasDerivAt F _ t at d₀
    apply d₀.congr_deriv
    simp only [W,K,normTwistPotentialCorrection,sub_apply,smul_apply,smul_eq_mul,p,q,dp,dq]
    ring
  have contF : Continuous F := continuous_iff_continuousAt.mpr (fun t=>(hF t).continuousAt)
  have I := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le l0 contF.continuousOn
    (fun t _=>hF t) ((cW.sub cK).intervalIntegrable 0 l)
  have E : F l=F 0 := by simp only [F,p,q,loop]
  rw [E,sub_self,intervalIntegral.integral_sub (cW.intervalIntegrable 0 l) (cK.intervalIntegrable 0 l)] at I
  exact sub_eq_zero.mp I

end
end EMClassification
#print axioms EMClassification.norm_actual_twist_circulation_shift_to_basepoint

