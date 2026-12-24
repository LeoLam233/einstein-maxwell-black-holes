import C30RSeatEndsTheExactSignedNondegenerateSharpCornerOnItsTruePositiveAngularScreenHasItsInvertibleFourGramAndTheStrictInverseOfItsActualLogarithmicTimeCovector
namespace EMClassification.C30RSeatEnds
open Set Function Tod4
open scoped BigOperators Matrix
noncomputable section
set_option autoImplicit false
local notation "A2" => (ℝ×ℝ)
local notation "e₀" => (((1:ℝ),0):A2)
local notation "e₁" => (((0:ℝ),1):A2)

def originalSharpAngularGramDet (g:A2→L[ℝ]A2→L[ℝ]ℝ):ℝ:=
 g e₀ e₀*g e₁ e₁-(g e₀ e₁)^2

/-- Both eigenvalues are measured in the given physical screen.  In
particular, the old area density is not silently used for the new model. -/
theorem the_actual_Ernst_rank_one_angular_screen_has_its_exact_two_dimensional_determinant_and_its_own_area_density_in_the_same_real_frame
 (g:A2→L[ℝ]A2→L[ℝ]ℝ)(V:A2)(sym:∀u v,g u v=g v u)(pos:∀u,u≠0→0<g u u)
 (l H:ℝ)(hl:0≤l)(hp:0<H):
 let q:=g V V
 let den:=1+l*q
 let G:=H • c30rTod5NativeSharpEndScreen g V l
 0<den ∧ 0<originalSharpAngularGramDet g ∧
 originalSharpAngularGramDet G=(H/den)^2*originalSharpAngularGramDet g ∧
 Real.sqrt (originalSharpAngularGramDet G)=(H/den)*Real.sqrt (originalSharpAngularGramDet g):=by
 intro q den G
 have denp:0<den:=(c30rTod5_the_original_positive_screen_pays_its_strict_projective_lower_bound_and_its_actual_symmetry g sym pos V l hl).1
 have detp:0<originalSharpAngularGramDet g:=by
   have h:=c30rTod5_the_actual_positive_angular_screen_has_its_true_nonzero_two_by_two_determinant g sym pos
   rw [sym e₁ e₀] at h
   simpa only [originalSharpAngularGramDet,pow_two] using h
 let c:=c30rTod5NativeEndRankCoefficient l q
 have row (u v:A2):G u v=H*(g u v-c*(g V u*g V v)):=by
   change H*(c30rTod5NativeSharpEndScreen g V l) u v=_
   simp only [c30rTod5NativeSharpEndScreen,sub_apply,ContinuousLinearMap.smulRight_apply,smul_apply,smul_eq_mul,c,q]
 let a:=g e₀ e₀
 let b:=g e₀ e₁
 let d:=g e₁ e₁
 have expV:V=V.1 • e₀+V.2 • e₁:=by ext <;>simp
 have V₀:g V e₀=V.1*a+V.2*b:=by
   conv_lhs => rw [expV]
   simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,sym e₁ e₀,a,b]
 have V₁:g V e₁=V.1*b+V.2*d:=by
   conv_lhs => rw [expV]
   simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,b,d]
 have qv:q=V.1*(V.1*a+V.2*b)+V.2*(V.1*b+V.2*d):=by
   change g V V=_
   conv_lhs => arg 2; rw [expV]
   rw [map_add,map_smul,map_smul,V₀,V₁,smul_eq_mul,smul_eq_mul]
 have scalar:1-c*q=1/den^2:=by
   change 1-(l*(2+l*q)/(1+l*q)^2)*q=1/(1+l*q)^2
   have nz:1+l*q≠0:=denp.ne'
   field_simp [nz] <;>ring
 have det:originalSharpAngularGramDet G=(H/den)^2*originalSharpAngularGramDet g:=by
   have h:originalSharpAngularGramDet G=H^2*(a*d-b^2)*(1-c*q):=by
     unfold originalSharpAngularGramDet
     rw [row,row,row,V₀,V₁,qv]
     change _=H^2*(g e₀ e₀*g e₁ e₁-(g e₀ e₁)^2)*_
     dsimp only [a,b,d];ring
   rw [h,scalar,div_pow]
   change H^2*(a*d-b^2)*(1/den^2)=(H^2/den^2)*(a*d-b^2)
   ring
 refine ⟨denp,detp,det,?_⟩
 rw [det,Real.sqrt_mul (sq_nonneg (H/den)),Real.sqrt_sq (div_pos hp denp).le]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_Ernst_rank_one_angular_screen_has_its_exact_two_dimensional_determinant_and_its_own_area_density_in_the_same_real_frame
