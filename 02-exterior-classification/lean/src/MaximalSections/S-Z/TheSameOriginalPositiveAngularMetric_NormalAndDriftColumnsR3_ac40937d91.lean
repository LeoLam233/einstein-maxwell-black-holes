import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Tactic

namespace EMClassification.Tod4
open Set Function ContinuousLinearMap
noncomputable section
set_option autoImplicit false

variable {E V:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][NormedAddCommGroup V][NormedSpace ℝ V]

/-- This is precisely the coefficient of the physical stationary
rank-one subtraction at the limiting end, where f=-γ(Y,Y). -/
def c30rTod5NativeEndRankCoefficient (jitter q:ℝ):ℝ :=
  jitter*(2+jitter*q)/(1+jitter*q)^2

def c30rTod5NativeSharpEndScreen (γ:E→L[ℝ]E→L[ℝ]ℝ)(Y:E)(jitter:ℝ):E→L[ℝ]E→L[ℝ]ℝ :=
  γ-c30rTod5NativeEndRankCoefficient jitter (γ Y Y) • ((γ Y).smulRight (γ Y))

private theorem samePositiveScreenCauchySchwarz
    (γ:E→L[ℝ]E→L[ℝ]ℝ)(sym:∀u v,γ u v=γ v u)
    (pos:∀u,u≠0→0<γ u u)(Y u:E):
    (γ Y u)^2≤(γ Y Y)*γ u u := by
  have nn(v:E):0≤γ v v:=by
    by_cases h:v=0
    · simp [h]
    · exact (pos v h).le
  by_cases y₀:Y=0
  · rw [y₀,map_zero]
    simp
  let q:=γ Y Y
  have qp:0<q:=pos Y y₀
  let a:=γ Y u
  let t:=a/q
  have h:0≤γ (u-t • Y) (u-t • Y):=nn _
  have expand:γ (u-t • Y) (u-t • Y)=γ u u-2*t*a+t^2*q:=by
    simp only [map_sub,map_smul,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    rw [sym u Y]
    change γ u u-t*a-t*(a-t*q)=_
    ring
  rw [expand] at h
  have price:q*(γ u u-2*t*a+t^2*q)=q*γ u u-a^2:=by
    dsimp only [t]
    field_simp [qp.ne'] <;> ring
  exact sub_nonneg.mp (price ▸ mul_nonneg qp.le h)

/-- No prescribed lower bound for an independently selected transformed
screen is needed: the complete positive screen is paid by the very
original γ,T of the limiting metric. -/
theorem c30rTod5_the_original_positive_screen_pays_its_strict_projective_lower_bound_and_its_actual_symmetry
    (γ:E→L[ℝ]E→L[ℝ]ℝ)(sym:∀u v,γ u v=γ v u)
    (pos:∀u,u≠0→0<γ u u)(Y:E)(jitter:ℝ)(jitterp:0≤jitter):
    let q:=γ Y Y
    let a:=1+jitter*q
    let G:=c30rTod5NativeSharpEndScreen γ Y jitter
    0<a ∧ (∀u v,G u v=G v u) ∧
      (∀u,γ u u/a^2≤G u u) ∧ ∀u,u≠0→0<G u u := by
  intro q a G
  have q0:0≤q:=by
    by_cases h:Y=0
    · simp [q,h]
    · exact (pos Y h).le
  have ap:0<a:=add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg jitterp q0)
  let b:=c30rTod5NativeEndRankCoefficient jitter q
  have b0:0≤b:=by dsimp only [b,c30rTod5NativeEndRankCoefficient];positivity
  have read(u v:E):G u v=γ u v-b*(γ Y u*γ Y v):=by
    simp only [G,b,q,c30rTod5NativeSharpEndScreen,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply,smul_eq_mul]
  have budget:b*q=1-(a^2)⁻¹:=by
    change (jitter*(2+jitter*q)/(1+jitter*q)^2)*q=1-((1+jitter*q)^2)⁻¹
    have h:1+jitter*q≠0:=ap.ne'
    field_simp [h] <;> ring
  have lower(u:E):γ u u/a^2≤G u u:=by
    have h:=mul_le_mul_of_nonneg_left (samePositiveScreenCauchySchwarz γ sym pos Y u) b0
    rw [←mul_assoc,budget] at h
    rw [read,←pow_two,div_eq_mul_inv]
    nlinarith only [h]
  refine ⟨ap,fun u v=>?_,lower,fun u h=>(div_pos (pos u h) (sq_pos_of_pos ap)).trans_le (lower u)⟩
  rw [read,read,sym u v,mul_comm (γ Y u) (γ Y v)]

/-- The two normal factors and the original drift map are unchanged
inside the angular rank-one algebra. This applies both to the full
extreme corotating form and the original positive-gravity limit. -/
theorem c30rTod5_the_actual_end_rank_one_deformation_changes_only_the_same_physical_screen_and_the_common_positive_scale
    (γ:E→L[ℝ]E→L[ℝ]ℝ)(N:V→L[ℝ]V→L[ℝ]ℝ)
    (P:V→L[ℝ]E)(X:V)(Y:E)(read:P X=Y)(perp:∀v,N X v=0)
    (jitter H:ℝ)(u v:V):
    let g:=fun u v=>N u v+γ (P u) (P v)
    let q:= -g X X
    H*(g u v-(jitter*(2-jitter*q)/(1-jitter*q)^2)*(g X u*g X v)) =
      H*(N u v+(c30rTod5NativeSharpEndScreen γ Y jitter) (P u) (P v)) := by
  intro g q
  have gx(v:V):g X v=γ Y (P v):=by rw [show g X v=N X v+γ (P X) (P v) from rfl,perp,read,zero_add]
  have qX:q= -(γ Y Y):=by change -(g X X)=_;rw [gx,read]
  rw [gx,gx,qX]
  change H*((N u v+γ (P u) (P v))-(jitter*(2-jitter* -(γ Y Y))/(1-jitter* -(γ Y Y))^2)*(γ Y (P u)*γ Y (P v))) =
    H*(N u v+(c30rTod5NativeSharpEndScreen γ Y jitter) (P u) (P v))
  simp only [c30rTod5NativeSharpEndScreen,c30rTod5NativeEndRankCoefficient,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.smulRight_apply,smul_eq_mul,mul_neg,sub_neg_eq_add]
  ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_original_positive_screen_pays_its_strict_projective_lower_bound_and_its_actual_symmetry
#print axioms EMClassification.Tod4.c30rTod5_the_actual_end_rank_one_deformation_changes_only_the_same_physical_screen_and_the_common_positive_scale
