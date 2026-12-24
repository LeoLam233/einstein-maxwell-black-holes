import C30RTod5TheOriginalOuterWeightedFieldsKeepTheirOwnDerivativeAndPureCoefficientUnderTrueRadiusRestrictionsR2
import C30RTod5TheOriginalLinearHarmonicRadiusRemovesOneWeightedOrderWithoutChangingItsLogarithmicWeightR2

namespace EMClassification.Tod4
open Set Filter Function Metric
open Tod3.RestHarmonic Tod3.SpinClifford
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
local notation "E" => SpaceModel
local notation "SS" => C30RTod5TrueWeightedScalar
local notation "∂" => normCutSpatialPartial

theorem c30rTod5_the_actual_derivative_of_the_true_original_harmonic_radius_has_all_pure_zero_order_words
    (R:ℝ)(R1:1≤R)(i:Ix3):SS R 0 0 (fun x=>∂ (fun y:E=>‖y‖) x i):=by
  let O:=restActualExteriorOpen R
  let q:=fun x:E=>(‖x‖)⁻¹
  let r:=fun x:E=>‖x‖
  let d:=fun x=>∂ q x i
  have Q:SS R 1 0 q:=c30rTod5_the_true_unit_reciprocal_harmonic_radius_has_its_full_pure_first_graded_order R R1
  have d2:SS R 2 0 d:=Q.derivative i
  have rp(x:E)(hx:x∈O):0<r x:=zero_lt_one.trans (R1.trans_lt hx)
  have Rsm:ContDiffOn ℝ ∞ r O:=
    (Q.1.inv (fun x hx=>inv_ne_zero (rp x hx).ne')).congr (fun x _=>by simp [q,r])
  have ww:SS R 0 0 (fun x=>‖x‖^2*d x):=
    ⟨(Rsm.pow 2).mul d2.1,
    c30rTod5_the_literal_squared_radius_removes_two_graded_orders_without_losing_the_true_cartesian_weight
      d _ R 0 d2.1 d2.2⟩
  refine (ww.scale (-1)).congr (fun x hx=>?_ )
  have hO:O∈𝓝 x:=(rest_actual_exterior_isOpen R).mem_nhds hx
  have near:∀ᶠ y in 𝓝 x,y∈O:=hO
  have line:q*r=ᶠ[𝓝 x](fun _=>(1:ℝ)):=near.mono (fun y hy=>inv_mul_cancel₀ (rp y hy).ne')
  have qd:HasFDerivAt q (fderiv ℝ q x) x:=((Q.1.contDiffAt hO).differentiableAt (by simp)).hasFDerivAt
  have rd:HasFDerivAt r (fderiv ℝ r x) x:=((Rsm.contDiffAt hO).differentiableAt (by simp)).hasFDerivAt
  have eq:fderiv ℝ (q*r) x=fderiv ℝ (fun _ : E=>(1:ℝ)) x:=line.fderiv_eq
  rw [(qd.mul rd).fderiv,(hasFDerivAt_const (𝕜:=ℝ) 1 x).fderiv] at eq
  have D:=congrArg (fun f:E→L[ℝ]ℝ=>f (endUnitAxis i)) eq
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,ContinuousLinearMap.zero_apply] at D
  change (r x)⁻¹*∂ r x i+r x*∂ q x i=0 at D
  have er:=rp x hx
  field_simp [er.ne'] at D
  change (-1:ℝ)*(r x^2*∂ q x i)=∂ r x i
  linear_combination -D

theorem c30rTod5_differentiating_the_same_raw_harmonic_scalar_discards_only_its_own_constant_and_no_weight
    {R:ℝ}{k j:ℕ}(f:E→ℝ)(c:ℝ)(u:SS R k j (fun x=>f x-c))(i:Ix3):
    SS R (k+1) j (fun x=>∂ f x i):=by
  have fs:ContDiffOn ℝ ∞ f (restActualExteriorOpen R):=
    (u.1.add contDiffOn_const).congr (fun x _=>(sub_add_cancel (f x) c).symm)
  refine (u.derivative i).congr (fun x hx=>?_ )
  have d:=((fs.contDiffAt ((rest_actual_exterior_isOpen R).mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  exact congrArg (fun D:E→L[ℝ]ℝ=>D (endUnitAxis i)) (d.sub_const c).fderiv

theorem c30rTod5_the_same_linearly_growing_potential_with_a_graded_radial_ratio_has_its_true_pure_bounded_differential
    (P:E→ℝ)(M R:ℝ)(R1:1≤R)(price:SS R 1 1 (fun x=>P x/‖x‖-M))(i:Ix3):
    SS R 0 0 (fun x=>∂ P x i):=by
  let r:=fun x:E=>‖x‖
  let v:=fun x=>P x-M*r x
  let O:=restActualExteriorOpen R
  have rp(x:E)(hx:x∈O):0<r x:=zero_lt_one.trans (R1.trans_lt hx)
  have vr:SS R 0 1 v:=by
    refine (c30rTod5_multiplying_by_the_same_true_original_harmonic_radius_removes_exactly_one_weighted_grade R1 price).congr
      (fun x hx=>?_ )
    change r x*(P x/r x-M)=P x-M*r x
    field_simp [(rp x hx).ne'] <;> ring
  have rSm:ContDiffOn ℝ ∞ r O:=by
    have q:=c30rTod5_the_true_unit_reciprocal_harmonic_radius_has_its_full_pure_first_graded_order R R1
    exact (q.1.inv (fun x hx=>inv_ne_zero (rp x hx).ne')).congr (fun x _=>by symm;exact inv_inv _)
  have ds:=((vr.derivative i).trade).add
    ((c30rTod5_the_actual_derivative_of_the_true_original_harmonic_radius_has_all_pure_zero_order_words R R1 i).scale M)
  refine ds.congr (fun x hx=>?_ )
  have hO:O∈𝓝 x:=(rest_actual_exterior_isOpen R).mem_nhds hx
  have vd:=((vr.1.contDiffAt hO).differentiableAt (by simp)).hasFDerivAt
  have rd:=((rSm.contDiffAt hO).differentiableAt (by simp)).hasFDerivAt
  have Eq:EqOn (fun y=>v y+M*r y) P O:=fun y _=>sub_add_cancel _ _
  have wh:HasFDerivAt P (fderiv ℝ v x+M • fderiv ℝ r x) x:=
    (vd.add (rd.const_mul M)).congr_of_eventuallyEq (Eq.eventuallyEq_of_mem hO).symm
  exact (congrArg (fun D:E→L[ℝ]ℝ=>D (endUnitAxis i)) wh.fderiv).symm

#print axioms c30rTod5_the_actual_derivative_of_the_true_original_harmonic_radius_has_all_pure_zero_order_words
#print axioms c30rTod5_differentiating_the_same_raw_harmonic_scalar_discards_only_its_own_constant_and_no_weight
#print axioms c30rTod5_the_same_linearly_growing_potential_with_a_graded_radial_ratio_has_its_true_pure_bounded_differential
end
end EMClassification.Tod4
