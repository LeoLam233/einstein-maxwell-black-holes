import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_NONLINEAR_WRITTEN_JET_FORMULA_R4
import integration_tod3.SpinActualNativeSpinCurrent

/-! Time-stationary graph pressure and numerator are respectively
quadratic and affine in a slope perturbation. Their mixed
parameter/space derivative needs only first spatial derivatives
of these coefficients, hence only two derivatives of the height. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix TopologicalSpace
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

def actualFillingRayAffine (a b : SpaceModel→ℝ) (t : ℝ) (x : SpaceModel) : ℝ :=
  a x+t*b x

def actualFillingRayQuadratic (a b c : SpaceModel→ℝ) (t : ℝ) (x : SpaceModel) : ℝ :=
  a x+t*b x+t^2*c x

theorem actualFilling_ray_affine_axis_row
    (a b : SpaceModel→ℝ) (t : ℝ) (x : SpaceModel) (i : Ix3)
    (A : DifferentiableAt ℝ a x) (B : DifferentiableAt ℝ b x) :
    HasFDerivAt (actualFillingRayAffine a b t) (fderiv ℝ a x+t • fderiv ℝ b x) x ∧
    chartDirectional (endUnitAxis i) (actualFillingRayAffine a b t) x=
      actualFillingRayAffine (chartDirectional (endUnitAxis i) a) (chartDirectional (endUnitAxis i) b) t x := by
  have P : HasFDerivAt (actualFillingRayAffine a b t) (fderiv ℝ a x+t • fderiv ℝ b x) x :=
    A.hasFDerivAt.add (B.hasFDerivAt.const_smul t)
  refine ⟨P,?_⟩
  change (fderiv ℝ (actualFillingRayAffine a b t) x) (endUnitAxis i)=_
  rw [P.fderiv]
  rfl

theorem actualFilling_ray_quadratic_axis_row
    (a b c : SpaceModel→ℝ) (t : ℝ) (x : SpaceModel) (i : Ix3)
    (A : DifferentiableAt ℝ a x) (B : DifferentiableAt ℝ b x) (C : DifferentiableAt ℝ c x) :
    HasFDerivAt (actualFillingRayQuadratic a b c t) (fderiv ℝ a x+t • fderiv ℝ b x+t^2 • fderiv ℝ c x) x ∧
    chartDirectional (endUnitAxis i) (actualFillingRayQuadratic a b c t) x=
      actualFillingRayQuadratic (chartDirectional (endUnitAxis i) a)
        (chartDirectional (endUnitAxis i) b) (chartDirectional (endUnitAxis i) c) t x := by
  have P : HasFDerivAt (actualFillingRayQuadratic a b c t) (fderiv ℝ a x+t • fderiv ℝ b x+t^2 • fderiv ℝ c x) x :=
    (A.hasFDerivAt.add (B.hasFDerivAt.const_smul t)).add (C.hasFDerivAt.const_smul (t^2))
  refine ⟨P,?_⟩
  change (fderiv ℝ (actualFillingRayQuadratic a b c t) x) (endUnitAxis i)=_
  rw [P.fderiv]
  rfl

theorem actualFilling_ray_affine_derivative_at_actual_zero
    (a b : SpaceModel→ℝ) (x : SpaceModel) :
    HasDerivAt (fun t=>actualFillingRayAffine a b t x) (b x) 0 := by
  simpa only [actualFillingRayAffine,id_eq,one_mul] using
    (((hasDerivAt_id' (0:ℝ)).mul_const (b x)).const_add (a x))

theorem actualFilling_ray_quadratic_derivative_at_actual_zero
    (a b c : SpaceModel→ℝ) (x : SpaceModel) :
    HasDerivAt (fun t=>actualFillingRayQuadratic a b c t x) (b x) 0 := by
  have D := (actualFilling_ray_affine_derivative_at_actual_zero a b x).add
    (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (c x))
  convert D using 1
  · rfl
  · norm_num [id_eq]

set_option maxHeartbeats 2550000 in
theorem actualFilling_compact_flux_commutes_parameter_derivative_with_written_axis
    (q₀ q₁ p₀ p₁ p₂ : SpaceModel→ℝ) (x : SpaceModel) (i : Ix3)
    (Dq₀ : DifferentiableAt ℝ q₀ x) (Dq₁ : DifferentiableAt ℝ q₁ x)
    (Dp₀ : DifferentiableAt ℝ p₀ x) (Dp₁ : DifferentiableAt ℝ p₁ x) (Dp₂ : DifferentiableAt ℝ p₂ x)
    (s s' : ℝ→ℝ) (s'' : ℝ)
    (R : ∀ᶠ y in 𝓝 (p₀ x),HasDerivAt s (s' y) y)
    (S : HasDerivAt s' s'' (p₀ x)) :
    let Q := actualFillingRayAffine q₀ q₁
    let P := actualFillingRayQuadratic p₀ p₁ p₂
    HasDerivAt (fun t=>chartDirectional (endUnitAxis i) (fun y=>Q t y*s (P t y)) x)
      (chartDirectional (endUnitAxis i) (fun y=>q₁ y*s (p₀ y)+q₀ y*s' (p₀ y)*p₁ y) x) 0 := by
  intro Q P
  let d := chartDirectional (endUnitAxis i)
  let X := fun t=>actualFillingRayAffine (d q₀) (d q₁) t x
  let Y := fun t=>actualFillingRayQuadratic (d p₀) (d p₁) (d p₂) t x
  have pD := actualFilling_ray_quadratic_derivative_at_actual_zero p₀ p₁ p₂ x
  have qD := actualFilling_ray_affine_derivative_at_actual_zero q₀ q₁ x
  have xD := actualFilling_ray_affine_derivative_at_actual_zero (d q₀) (d q₁) x
  have yD := actualFilling_ray_quadratic_derivative_at_actual_zero (d p₀) (d p₁) (d p₂) x
  have pZ : P 0 x=p₀ x := by simp [P,actualFillingRayQuadratic]
  have qZ : Q 0 x=q₀ x := by simp [Q,actualFillingRayAffine]
  have xZ : X 0=d q₀ x := by simp [X,actualFillingRayAffine]
  have yZ : Y 0=d p₀ x := by simp [Y,actualFillingRayQuadratic]
  have R₀ : HasDerivAt s (s' (P 0 x)) (P 0 x) := by
    rw [pZ]
    exact R.self_of_nhds
  have S₀ : HasDerivAt s' s'' (P 0 x) := by rwa [pZ]
  have Ds := R₀.comp 0 pD
  have Dp' := S₀.comp 0 pD
  have T := (xD.mul Ds).add ((qD.mul Dp').mul yD)
  have near : (fun t=>d (fun y=>Q t y*s (P t y)) x)=ᶠ[𝓝 (0:ℝ)]
      fun t=>X t*s (P t x)+Q t x*s' (P t x)*Y t := by
    have L : Tendsto (fun t=>P t x) (𝓝 0) (𝓝 (p₀ x)) := by
      rw [←pZ]
      exact pD.continuousAt.tendsto
    filter_upwards [L.eventually R] with t H
    obtain ⟨DQ,DQ'⟩ := actualFilling_ray_affine_axis_row q₀ q₁ t x i Dq₀ Dq₁
    obtain ⟨DP,DP'⟩ := actualFilling_ray_quadratic_axis_row p₀ p₁ p₂ t x i Dp₀ Dp₁ Dp₂
    have C := H.hasFDerivAt.comp x DP
    have scalar : d (s∘P t) x=s' (P t x)*Y t := by
      change (fderiv ℝ (s∘P t) x) (endUnitAxis i)=_
      rw [C.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul]
      rw [←DP.fderiv]
      change d (P t) x*s' (P t x)=_
      change d (P t) x=Y t at DP'
      rw [DP',mul_comm]
    have U := actual_native_spin_scalar_axis_mul (Q t) (s∘P t) x i DQ.differentiableAt C.differentiableAt
    change d (fun y=>Q t y*s (P t y)) x=d (Q t) x*(s∘P t) x+Q t x*d (s∘P t) x at U
    change d (Q t) x=X t at DQ'
    rw [U,DQ',scalar]
    change X t * s (P t x)+Q t x*(s' (P t x)*Y t)=_
    ring
  have D₁ := actual_native_spin_scalar_axis_mul q₁ (s∘p₀) x i Dq₁
    ((R.self_of_nhds.hasFDerivAt.comp x Dp₀.hasFDerivAt).differentiableAt)
  have unit (f : ℝ→ℝ) (r : ℝ) (h : HasDerivAt f r (p₀ x)) :
      d (f∘p₀) x=r*d p₀ x := by
    change (fderiv ℝ (f∘p₀) x) (endUnitAxis i)=_
    rw [(h.hasFDerivAt.comp x Dp₀.hasFDerivAt).fderiv]
    change d p₀ x*r=r*d p₀ x
    exact mul_comm _ _
  have dq : DifferentiableAt ℝ (q₁*(s∘p₀)) x :=
    Dq₁.mul ((R.self_of_nhds.hasFDerivAt.comp x Dp₀.hasFDerivAt).differentiableAt)
  have dp : DifferentiableAt ℝ (q₀*(s'∘p₀)*p₁) x :=
    (Dq₀.mul ((S.hasFDerivAt.comp x Dp₀.hasFDerivAt).differentiableAt)).mul Dp₁
  refine (T.congr_of_eventuallyEq near).congr_deriv ?_
  change (d q₁ x*(s∘fun t=>P t x) 0+X 0*(s' (P 0 x)*p₁ x))+
    ((q₁ x*(s'∘fun t=>P t x) 0+Q 0 x*(s''*p₁ x))*Y 0+
      Q 0 x*(s'∘fun t=>P t x) 0*d p₁ x)=_
  rw [Function.comp_apply,Function.comp_apply,pZ,xZ,qZ,yZ]
  have E : d (fun y=>q₁ y*s (p₀ y)+q₀ y*s' (p₀ y)*p₁ y) x=
      d (q₁*(s∘p₀)) x+d (q₀*(s'∘p₀)*p₁) x := by
    unfold d chartDirectional
    rw [show (fun y=>q₁ y*s (p₀ y)+q₀ y*s' (p₀ y)*p₁ y)=
        q₁*(s∘p₀)+q₀*(s'∘p₀)*p₁ from rfl,fderiv_add dq dp,_root_.add_apply]
  change _=d (fun y=>q₁ y*s (p₀ y)+q₀ y*s' (p₀ y)*p₁ y) x
  change d (q₁*(s∘p₀)) x=d q₁ x*(s∘p₀) x+q₁ x*d (s∘p₀) x at D₁
  have u₀ := actual_native_spin_scalar_axis_mul q₀ (s'∘p₀) x i Dq₀
    ((S.hasFDerivAt.comp x Dp₀.hasFDerivAt).differentiableAt)
  change d (q₀*(s'∘p₀)) x=d q₀ x*(s'∘p₀) x+q₀ x*d (s'∘p₀) x at u₀
  have u₁ := actual_native_spin_scalar_axis_mul (q₀*(s'∘p₀)) p₁ x i
    (Dq₀.mul ((S.hasFDerivAt.comp x Dp₀.hasFDerivAt).differentiableAt)) Dp₁
  change d (q₀*(s'∘p₀)*p₁) x=d (q₀*(s'∘p₀)) x*p₁ x+
    (q₀*(s'∘p₀)) x*d p₁ x at u₁
  rw [E,D₁,u₁,u₀,unit s (s' (p₀ x)) R.self_of_nhds,unit s' s'' S]
  change _=d q₁ x*s (p₀ x)+q₁ x*(s' (p₀ x)*d p₀ x)+
    ((d q₀ x*s' (p₀ x)+q₀ x*(s''*d p₀ x))*p₁ x+q₀ x*s' (p₀ x)*d p₁ x)
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_compact_flux_commutes_parameter_derivative_with_written_axis
