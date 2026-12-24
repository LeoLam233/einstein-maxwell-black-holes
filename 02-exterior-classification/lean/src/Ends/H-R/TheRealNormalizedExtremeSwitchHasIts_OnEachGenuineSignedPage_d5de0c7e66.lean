import C30RSeatEndsTheActualInverseScaledCorotatingChartOfEitherOriginalSignedSwitchIsSmoothWithAnInvertibleFullJacobianAndTheExactPhysicalTimeRowR3
import C30RTod5TheActualInnerAndOuterSwitchRadiiAreExactlyUnroundedOnBothPagesWithTheirTrueSignedRadialDerivativeR3

namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Tod4 Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)

/-- No interior shrink of the closed switch or one-sided derivative at its
ends is required. The signed inverse used on the actual physical double
sees the literal ratio on an open neighborhood of every closed-band point. -/
theorem the_rounded_radius_of_the_same_installed_extreme_cap_in_its_actual_signed_inverse_coordinates_agrees_as_a_germ_with_its_true_ratio_on_the_entire_closed_switch
 {C:Type*}[TopologicalSpace C][ChartedSpace Ω C](L:(ℝ×Ω)≃L[ℝ]SpaceModel)
 (σ side g ε:ℝ)(ss:side^2=1)(gp:0<g)(ep:0<ε)(P:StationaryFlow C)(θ:OpenPartialHomeomorph C Ω)(i:C)(z:E)
 (window:axisRead 1 z∈Icc (1/2:ℝ) 1):
 let h:=actualChargedExtremeSignedSwitchInverse L σ side g ε P θ i
 let b:=fun w:E=>c30rTod5PhysicalSignedEndRadius ε ((L.symm (actualAxisRepack (h w)).2).1/g)
 b=ᶠ[𝓝 z] fun w:E=>ε*axisRead 1 w:=by
 intro h b
 let u:=fun w:E=>side*g*ε*(axisRead 1 w-1/4)
 have U(w:E):(L.symm (actualAxisRepack (h w)).2).1=u w:=by
   dsimp only [h,actualChargedExtremeSignedSwitchInverse]
   simp only [ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.symm_apply_apply]
   rfl
 have sd:|side|=1:=by
   rcases (sq_eq_one_iff.mp ss) with hs|hs <;> simp [hs]
 have absu(w:E)(hw:0<axisRead 1 w-1/4):|u w|=g*ε*(axisRead 1 w-1/4):=by
   simp only [u,abs_mul,sd,one_mul,abs_of_pos gp,abs_of_pos ep,abs_of_pos hw]
 have hu:0<axisRead 1 z-1/4:=by linarith [window.1]
 have lo:g*(if false then ε else ε/4)≤|u z|:=by
   rw [absu z hu];simp only [Bool.false_eq_true,if_false]
   have m:=mul_le_mul_of_nonneg_left (show (1/4:ℝ)≤axisRead 1 z-1/4 by linarith [window.1]) (mul_pos gp ep).le
   linarith
 have hi:|u z|≤g*(if false then 2*ε else 3*ε/4):=by
   rw [absu z hu];simp only [Bool.false_eq_true,if_false]
   have m:=mul_le_mul_of_nonneg_left (show axisRead 1 z-1/4≤(3/4:ℝ) by linarith [window.2]) (mul_pos gp ep).le
   linarith
 have unround: c30rTod5NativeSignedRoundedRadius false ε g =ᶠ[𝓝 (u z)] c30rTod5NativeSignedAffineRadius false ε g:=
   (c30rTod5_the_true_physical_switch_on_either_page_reads_the_unrounded_native_radius_and_its_actual_signed_derivative false ε g (u z) ep gp lo hi).2.2.2.1
 have uc:Continuous u:=continuous_const.mul ((axisRead (1:Ix4)).continuous.sub continuous_const)
 have localP:∀ᶠ w in 𝓝 z,0<axisRead 1 w-1/4:=
   ((axisRead (1:Ix4)).continuous.sub continuous_const).continuousAt.tendsto (lt_mem_nhds hu)
 filter_upwards [unround.comp_tendsto uc.continuousAt.tendsto,localP] with w hz hw
 change c30rTod5PhysicalSignedEndRadius ε ((L.symm (actualAxisRepack (h w)).2).1/g)=_
 rw [U]
 change c30rTod5PhysicalSignedEndRadius ε (u w/g)= ε/4+|u w|/g at hz
 rw [hz,absu w hw]
 field_simp
 ring
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_rounded_radius_of_the_same_installed_extreme_cap_in_its_actual_signed_inverse_coordinates_agrees_as_a_germ_with_its_true_ratio_on_the_entire_closed_switch
