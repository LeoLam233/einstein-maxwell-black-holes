import C30RSeatEndsTheActualTwoUnequalNormalUnitsAndTheSamePhysicalProjectiveScreenPayTheExactDeterminantAndTimeInverseOfTheStaticPositiveGravityBarrierMetricForAllParametersR2

namespace EMClassification.C30RSeatEnds
open Set Function Matrix ContinuousLinearMap Tod4
open scoped BigOperators
noncomputable section
set_option autoImplicit false

local notation "Ang" => (ℝ×ℝ)
local notation "Bilin" => (Ang→L[ℝ]Ang→L[ℝ]ℝ)

/-- The exact physical log-radial covector for either orientation of any
real two-normal `κ>0` end. The full original screen is retained; its value
does not enter the normal two-plane pricing. Hence the first, radial
part of the log wall is chosen before a radial box or angular width. -/
theorem c30rTod5_the_same_true_rindler_normal_plane_pays_the_exact_radial_comparison_clock_before_any_choice_of_angular_aperture
    (B:Bilin)(bs:∀u v:Ang,B u v=B v u)(bp:∀u:Ang,u≠0→0<B u u)
    (L μ ν κ r a:ℝ)(lp:0<L)(mp:0<μ)(np:0<ν)(kp:0<κ)(rp:0<r):
    let A:=L*μ*ν
    let M:=actualUnequalRindlerStaticFourGram L μ ν κ r B
    let p:Ix4→ℝ:=![1,a/r,0,0]
    M.det<0 ∧
      -dotProduct p (M⁻¹ *ᵥ p)=((κ⁻¹)^2-a^2)/(A*r^2) ∧
      (|a|≤(2*κ)⁻¹→0< -dotProduct p (M⁻¹ *ᵥ p)):=by
  intro A M p
  let C:Bilin:=L⁻¹ • B
  have cs(u v:Ang):C u v=C v u:=by
    change L⁻¹*B u v=L⁻¹*B v u
    rw [bs]
  have cp(u:Ang)(un:u≠0):0<C u u:=mul_pos (inv_pos.mpr lp) (bp u un)
  have eq:L • c30rTod5NativeSharpEndScreen C 0 0=B:=by
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    simp [c30rTod5NativeSharpEndScreen,c30rTod5NativeEndRankCoefficient,C,←mul_assoc,lp.ne']
  have d: M.det<0:=by
    have F:=the_static_true_two_normal_rindler_barrier_matrix_owns_its_uniformly_temporal_signature_and_its_exact_inverse_clock_for_its_own_unequal_normal_ratios
      C 0 cs cp 0 L μ ν κ r le_rfl lp mp np kp rp
    have DD:(actualUnequalRindlerStaticFourGram L μ ν κ r (L • c30rTod5NativeSharpEndScreen C 0 0)).det<0:=F.2.2.2.1
    rw [eq] at DD
    exact DD
  have ap:0<A:=mul_pos (mul_pos lp mp) np
  let q:Ix4→ℝ:=![-(A*κ^2*r^2)⁻¹,a/(A*r),0,0]
  have read:M *ᵥ q=p:=by
    funext i
    fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_four,M,p,q,actualUnequalRindlerStaticFourGram] <;>
      simp only [←show A=L*μ*ν from rfl] <;>
      field_simp [ap.ne',kp.ne',rp.ne'] <;>ring
  have inv:M⁻¹ *ᵥ p=q:=by
    rw [←read,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr d.ne),Matrix.one_mulVec]
  have sq:-dotProduct p (M⁻¹ *ᵥ p)=((κ⁻¹)^2-a^2)/(A*r^2):=by
    rw [inv]
    simp [dotProduct,Fin.sum_univ_four,p,q]
    field_simp [ap.ne',kp.ne',rp.ne'] <;>ring
  refine ⟨d,sq,?_⟩
  intro ha
  rw [sq]
  apply div_pos _ (mul_pos ap (sq_pos_of_pos rp))
  have hi:0<κ⁻¹:=inv_pos.mpr kp
  have K':(2*κ)⁻¹=κ⁻¹/2:=by field_simp [kp.ne'] <;>ring
  have hlt:|a|<κ⁻¹:=ha.trans_lt (by rw [K'];linarith only [hi])
  have hh:0<(κ⁻¹-|a|)*(κ⁻¹+|a|):=mul_pos (sub_pos.mpr hlt) (add_pos_of_pos_of_nonneg hi (abs_nonneg _))
  have es:|a|^2=a^2:=sq_abs _
  nlinarith only [hh,es]

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod5_the_same_true_rindler_normal_plane_pays_the_exact_radial_comparison_clock_before_any_choice_of_angular_aperture
