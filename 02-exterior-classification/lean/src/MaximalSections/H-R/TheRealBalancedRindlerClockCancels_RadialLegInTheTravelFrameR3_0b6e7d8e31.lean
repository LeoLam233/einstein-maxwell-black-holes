import C30RSeatEndsTheSmoothAngularMotionInAnArbitraryContinuousReceivingChartOfBothRindlerAxesIsAlreadyReadOnOneTruePositiveOrbitBeforeTakingAnyDerivativeAtThePossiblyMissingCornerR2
import C30RTod5TheActualNativeSwitchKeepsTheExactModelTravelDirectionWhenTheSameTwoPhysicalLapseAndShiftMarginsArePaidR3

namespace EMClassification.Tod4
open Set Filter Function Topology ContinuousLinearMap
open C30RSeatEnds Tod3.StationaryRicci Tod3.ChartCovariance
open scoped ContDiff Manifold
noncomputable section
set_option autoImplicit false

local notation "Ω" => (ℝ×ℝ)
local notation "V" => (ℝ×(ℝ×Ω))
local notation "W" => (ℝ×Ω)

private def writtenTravelTime:V→L[ℝ]ℝ:=ContinuousLinearMap.fst ℝ ℝ (ℝ×Ω)
private def writtenTravelRadial:V→L[ℝ]ℝ:=(ContinuousLinearMap.fst ℝ ℝ Ω).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ×Ω))
private def writtenTravelAngle:V→L[ℝ]Ω:=(ContinuousLinearMap.snd ℝ ℝ Ω).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ×Ω))

def c30rTod5InputStationaryRindlerTravelFrame (r v:ℝ)(Y:Ω):V→L[ℝ]V:=
  (r⁻¹ • writtenTravelTime).prod
    ((v⁻¹ • writtenTravelRadial).prod
      (writtenTravelAngle-(r⁻¹ • writtenTravelTime).smulRight Y))

theorem c30rTod5_the_true_rindler_model_travel_frame_is_a_time_preserving_scaled_invertible_shear
    (r v:ℝ)(R:r≠0)(V₀:v≠0)(Y:Ω):
    let L:=c30rTod5InputStationaryRindlerTravelFrame r v Y
    Function.Bijective L ∧
    ∀w:V,L w=(w.1/r,(w.2.1/v,w.2.2-(w.1/r) • Y)):=by
  intro L
  have form(w:V):L w=(w.1/r,(w.2.1/v,w.2.2-(w.1/r) • Y)):=by
    change (r⁻¹*w.1,(v⁻¹*w.2.1,w.2.2-(r⁻¹*w.1) • Y))=_
    rw [mul_comm r⁻¹,mul_comm v⁻¹,←div_eq_mul_inv,←div_eq_mul_inv]
  refine ⟨⟨?_,?_⟩,form⟩
  · intro a b same
    rw [form,form] at same
    have h₀:a.1=b.1:=by
      have q:a.1/r=b.1/r:=congrArg Prod.fst same
      exact (div_mul_cancel₀ a.1 R).symm.trans ((congrArg (fun t:ℝ=>t*r) q).trans (div_mul_cancel₀ b.1 R))
    have rest:=congrArg Prod.snd same
    have h₁:a.2.1=b.2.1:=by
      have q:a.2.1/v=b.2.1/v:=congrArg Prod.fst rest
      exact (div_mul_cancel₀ a.2.1 V₀).symm.trans ((congrArg (fun t:ℝ=>t*v) q).trans (div_mul_cancel₀ b.2.1 V₀))
    have h₂:a.2.2-(a.1/r) • Y=b.2.2-(b.1/r) • Y:=congrArg Prod.snd rest
    rw [h₀] at h₂
    have hp:=congrArg (fun z:Ω=>z+(b.1/r) • Y) h₂
    exact Prod.ext h₀ (Prod.ext h₁ (by simpa only [sub_add_cancel] using hp))
  · intro b
    refine ⟨(r*b.1,(v*b.2.1,b.2.2+b.1 • Y)),?_⟩
    rw [form]
    have rs(x:ℝ):r*x/r=x:=by rw [mul_comm];exact mul_div_cancel_right₀ x R
    have vs(x:ℝ):v*x/v=x:=by rw [mul_comm];exact mul_div_cancel_right₀ x V₀
    simp only [rs,vs,add_sub_cancel_right]

/-- Differentiate the actual two-normal Rindler change at the literal
zero-clock section and remove only the original angular generator.
The two true normal slots are κ times time with opposite signs,
and the same physical radial differential on both. -/
theorem c30rTod5_the_actual_balanced_normal_writer_and_its_true_stationary_angle_have_the_literal_rindler_travel_columns
    (κ r d v:ℝ)(rp:0<r)(vv:v≠0)
    (rad:ℝ→ℝ)(hr:rad d=r)(dr:HasDerivAt rad v d)
    (y:Ω)(P:W→Ω)(J:W→L[ℝ]Ω)
    (pS:HasFDerivAt P J (0,y))(pId:∀ᶠ z:Ω in 𝓝 y,P (0,z)=z):
    let Y:=J (1,0)
    let F(z:V):V:=(rad z.2.1*Real.exp (κ*z.1),(rad z.2.1*Real.exp (-(κ*z.1)),P (z.1,z.2.2)))
    let L:=c30rTod5InputStationaryRindlerTravelFrame r v Y
    (F (0,(d,y))=(r,(r,y))) ∧
    DifferentiableAt ℝ F (0,(d,y)) ∧
    ∀w:V,fderiv ℝ F (0,(d,y)) (L w)=(κ*w.1+w.2.1,(-(κ*w.1)+w.2.1,w.2.2)):=by
  intro Y F L
  let x:V:=(0,(d,y))
  let a:V→L[ℝ]ℝ:=writtenTravelTime
  let b:V→L[ℝ]ℝ:=writtenTravelRadial
  let c:V→L[ℝ]Ω:=writtenTravelAngle
  let G:V→L[ℝ]W:=a.prod c
  have identity:P (0,y)=y:=pId.self_of_nhds
  have base:F x=(r,(r,y)):=by change (rad d*Real.exp (κ*0),(rad d*Real.exp (-(κ*0)),P (0,y)))=_;simp [hr,identity]
  have radDer:HasFDerivAt (fun w:V=>rad w.2.1) (v • b) x:=by
    have h:=dr.hasFDerivAt.comp x b.hasFDerivAt
    convert h using 1 <;> first | rfl | (apply ContinuousLinearMap.ext;intro u;change v*u.2.1=u.2.1*v;exact mul_comm _ _)
  have expr(k:ℝ):HasDerivAt (fun t:ℝ=>Real.exp (k*t)) k 0:=by
    have h:= (Real.hasDerivAt_exp (k*0)).comp 0 ((hasDerivAt_id (0:ℝ)).const_mul k)
    simpa only [id_eq,mul_zero,Real.exp_zero,one_mul,mul_one,Function.comp_def] using h
  have A(k:ℝ):HasFDerivAt (fun w:V=>Real.exp (k*w.1)) (k • a) x:=by
    have h:=(expr k).hasFDerivAt.comp x a.hasFDerivAt
    convert h using 1 <;> first | rfl | (apply ContinuousLinearMap.ext;intro u;change k*u.1=u.1*k;exact mul_comm _ _)
  have dA(k:ℝ):HasFDerivAt (fun w:V=>rad w.2.1*Real.exp (k*w.1))
    ((r*k) • a+v • b) x:=by
    have h:=radDer.mul (A k)
    convert h using 1 <;> first | rfl | (
      apply ContinuousLinearMap.ext
      intro u
      change (r*k)*u.1+v*u.2.1=rad d*(k*u.1)+Real.exp (k*0)*(v*u.2.1)
      rw [hr,mul_zero,Real.exp_zero,one_mul]
      ring)
  have dp:HasFDerivAt (fun w:V=>P (w.1,w.2.2)) (J.comp G) x:=pS.comp x G.hasFDerivAt
  have hD:HasFDerivAt F (((r*κ) • a+v • b).prod (((r*(-κ)) • a+v • b).prod (J.comp G))) x:=by
    simpa only [F,neg_mul] using ((dA κ).prodMk ((dA (-κ)).prodMk dp))
  let at0:Ω→L[ℝ]W:=(0:Ω→L[ℝ]ℝ).prod (ContinuousLinearMap.id ℝ Ω)
  have dP:=pS.comp y at0.hasFDerivAt
  have hE:(P ∘ at0:Ω→Ω)=ᶠ[𝓝 y] id:=pId
  have idD(v₀:Ω):J (0,v₀)=v₀:=by
    have h : fderiv ℝ (P ∘ at0) y=ContinuousLinearMap.id ℝ Ω:=
      hE.fderiv_eq.trans (hasFDerivAt_id y).fderiv
    exact DFunLike.congr_fun (dP.fderiv.symm.trans h) v₀
  have ang(t:ℝ)(u:Ω):J (t,u)=t • Y+u:=by
    rw [show (t,u)=t • ((1,0):W)+(0,u) by simp]
    rw [map_add,map_smul,idD]
  refine ⟨base,hD.differentiableAt,?_⟩
  intro w
  have leg: L w=(w.1/r,(w.2.1/v,w.2.2-(w.1/r) • Y)):=
    (c30rTod5_the_true_rindler_model_travel_frame_is_a_time_preserving_scaled_invertible_shear r v rp.ne' vv Y).2 w
  rw [show fderiv ℝ F (0,(d,y))=fderiv ℝ F x by rfl,hD.fderiv,leg]
  change ((r*κ)*(w.1/r)+v*(w.2.1/v),
    ((r*(-κ))*(w.1/r)+v*(w.2.1/v),J (w.1/r,w.2.2-(w.1/r) • Y)))=_
  rw [ang,show (w.1/r) • Y+(w.2.2-(w.1/r) • Y)=w.2.2 by abel]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  all_goals field_simp [rp.ne',vv] <;> ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_rindler_model_travel_frame_is_a_time_preserving_scaled_invertible_shear
#print axioms EMClassification.Tod4.c30rTod5_the_actual_balanced_normal_writer_and_its_true_stationary_angle_have_the_literal_rindler_travel_columns
