import C30RSeatEndsTheActualRankOneSharpScreenHasExactlyItsOriginalAngularAreaTimesTheCanonicalDilatonDividedByTheSameStationaryDenominatorR2
import C30RTod5TheOriginalAngularFieldsAndSignedRadiusProduceAllThreeCapsOnTheirOwnTruncationR5
namespace EMClassification.C30RSeatEnds
open Set Function ContinuousLinearMap Tod4
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {E Z:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][NormedAddCommGroup Z][NormedSpace ℝ Z]

def actualAngularCapJitter (s:ℝ):ℝ:=(1-s)/(1+s)
def actualAngularCapCanonicalD (s q a b w:ℝ):ℝ:=
  let U:=(1+q+a^2+b^2)/2
  (U+s*(1-U))^2+((s-1)*w/2)^2
def actualAngularCapCanonicalFactor (s q a b w:ℝ):ℝ:=
 let d:=actualAngularCapCanonicalD s q a b w
 (d/(1+actualAngularCapJitter s*q))^(-(2:ℝ)/3)*d

/-- The intrinsic angular and normal fields of the cap depend on the same
Ernst traces as the actual uncut metric. This is a smooth family on its
true positive parameter chamber, and is literally the undeformed family
at s=1. No separately chosen denominator bound or angular positivity
for the transformed cap is required. -/
theorem the_same_true_Ernst_trace_triple_and_positive_angular_metric_determine_the_whole_smooth_parameter_dependent_inner_cap_with_its_original_value_at_parameter_one
    (O:Set Z)(s Γ a b w:Z→ℝ)(g:Z→E→L[ℝ]E→L[ℝ]ℝ)(Y:Z→E)
    (sm:ContDiffOn ℝ ∞ s O)(sg:ContDiffOn ℝ ∞ Γ O)
    (sa:ContDiffOn ℝ ∞ a O)(sb:ContDiffOn ℝ ∞ b O)(sw:ContDiffOn ℝ ∞ w O)
    (gS:ContDiffOn ℝ ∞ g O)(yS:ContDiffOn ℝ ∞ Y O)
    (range:∀z∈O,s z∈Icc (0:ℝ) 1)
    (pos:∀z∈O,0<Γ z ∧ (∀u v,g z u v=g z v u) ∧ ∀u,u≠0→0<g z u u):
    let q:=fun z=>g z (Y z) (Y z)
    let h:=fun z=>actualAngularCapCanonicalFactor (s z) (q z) (a z) (b z) (w z)
    let G:=fun z=>h z • c30rTod5NativeSharpEndScreen (g z) (Y z) (actualAngularCapJitter (s z))
    ContDiffOn ℝ ∞ (fun z=>h z*Γ z) O ∧ ContDiffOn ℝ ∞ G O ∧
      (∀z∈O,0<h z ∧ 0<h z*Γ z ∧ (∀u v,G z u v=G z v u) ∧ ∀u,u≠0→0<G z u u) ∧
      ∀z,s z=1→h z=1 ∧ h z*Γ z=Γ z ∧ G z=g z:=by
  intro q h G
  let l:=fun z=>actualAngularCapJitter (s z)
  let U:=fun z=>(1+q z+(a z)^2+(b z)^2)/2
  let d:=fun z=>actualAngularCapCanonicalD (s z) (q z) (a z) (b z) (w z)
  let v:=fun z=>1+l z*q z
  have qs:ContDiffOn ℝ ∞ q O:=(gS.clm_apply yS).clm_apply yS
  have qb:∀z∈O,0≤q z:=by
    intro z hz
    by_cases yz:Y z=0
    · simp [q,yz]
    · exact ((pos z hz).2.2 _ yz).le
  have Us:ContDiffOn ℝ ∞ U O:=(((contDiffOn_const.add qs).add (sa.pow 2)).add (sb.pow 2)).div_const _
  have lS:ContDiffOn ℝ ∞ l O:=
    (contDiffOn_const.sub sm).div (contDiffOn_const.add sm) (by intro z hz; linarith only [(range z hz).1])
  have lp(z)(hz:z∈O):0≤l z:=div_nonneg (sub_nonneg.mpr (range z hz).2) (by linarith only [(range z hz).1])
  have vp(z)(hz:z∈O):0<v z:=by
    change 0<1+l z*q z
    linarith only [mul_nonneg (lp z hz) (qb z hz)]
  have ds:ContDiffOn ℝ ∞ d O:=
    ((Us.add (sm.mul (contDiffOn_const.sub Us))).pow 2).add ((((sm.sub contDiffOn_const).mul sw).div_const _).pow 2)
  have dp(z)(hz:z∈O):0<d z:=by
    have up:0<U z:=by dsimp [U]; linarith only [qb z hz,sq_nonneg (a z),sq_nonneg (b z)]
    have first:0<U z+s z*(1-U z):=by
      by_cases ss:s z=0
      · simpa only [ss,zero_mul,add_zero] using up
      · have sp:=lt_of_le_of_ne (range z hz).1 (Ne.symm ss)
        nlinarith only [sp,mul_nonneg (sub_nonneg.mpr (range z hz).2) up.le]
    change 0<(U z+s z*(1-U z))^2+((s z-1)*w z/2)^2
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos first) (sq_nonneg _)
  have divS:ContDiffOn ℝ ∞ (fun z=>d z/v z) O:=ds.div (contDiffOn_const.add (lS.mul qs)) (fun z hz=>(vp z hz).ne')
  have power:ContDiffOn ℝ ∞ (fun z=>(d z/v z)^(-(2:ℝ)/3)) O:=by
    intro z hz
    exact (Real.contDiffAt_rpow_const_of_ne (n:=∞) (p:=(-(2:ℝ)/3)) (div_pos (dp z hz) (vp z hz)).ne').comp_contDiffWithinAt z (divS z hz)
  have hS:ContDiffOn ℝ ∞ h O:=power.mul ds
  have K:ContDiffOn ℝ ∞ (fun z=>c30rTod5NativeEndRankCoefficient (l z) (q z)) O:=
    (lS.mul (contDiffOn_const.add (lS.mul qs))).div ((contDiffOn_const.add (lS.mul qs)).pow 2) (fun z hz=>pow_ne_zero 2 (vp z hz).ne')
  have cov:=gS.clm_apply yS
  letI innerSpace : NormedSpace ℝ (E→L[ℝ]ℝ) := ContinuousLinearMap.toNormedSpace
  letI outerSpace : NormedSpace ℝ (E→L[ℝ]E→L[ℝ]ℝ) := ContinuousLinearMap.toNormedSpace
  have std:ContDiffOn ℝ ∞ G O:=hS.smul (gS.sub (K.smul (cov.smulRight cov)))
  refine ⟨hS.mul sg,std,?_,?_⟩
  · intro z hz
    have hp:0<h z:=mul_pos (Real.rpow_pos_of_pos (div_pos (dp z hz) (vp z hz)) _) (dp z hz)
    obtain ⟨_,sym,_,p⟩:=c30rTod5_the_original_positive_screen_pays_its_strict_projective_lower_bound_and_its_actual_symmetry
      (g z) (pos z hz).2.1 (pos z hz).2.2 (Y z) (l z) (lp z hz)
    exact ⟨hp,mul_pos hp (pos z hz).1,fun u v=>congrArg (fun t:ℝ=>h z*t) (sym u v),fun u hu=>mul_pos hp (p u hu)⟩
  · intro z sz
    have lz:actualAngularCapJitter (s z)=0:=by simp [sz,actualAngularCapJitter]
    have dz:actualAngularCapCanonicalD (s z) (q z) (a z) (b z) (w z)=1:=by unfold actualAngularCapCanonicalD;rw [sz];ring
    have h1:h z=1:=by simp [h,actualAngularCapCanonicalFactor,dz,lz]
    exact ⟨h1,by rw [h1,one_mul],by
      ext x y
      simp [G,h1,lz,c30rTod5NativeSharpEndScreen,c30rTod5NativeEndRankCoefficient,ContinuousLinearMap.smul_apply,smul_eq_mul]⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_true_Ernst_trace_triple_and_positive_angular_metric_determine_the_whole_smooth_parameter_dependent_inner_cap_with_its_original_value_at_parameter_one
