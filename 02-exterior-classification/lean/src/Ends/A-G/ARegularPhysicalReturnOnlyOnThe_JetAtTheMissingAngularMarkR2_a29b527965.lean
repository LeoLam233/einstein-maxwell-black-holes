import C30RSeatEndsTheActualNormalBoostPricesEveryLogarithmicRadialStationaryAndAngularWordOfBothPhysicalFieldsAtItsSharpOrderInTheBalancedDiagonalCoframeR3
import C30RSeatEndsBothOriginalFieldsOnAMovingCompletedArmAgreeUpToTheClosedCornerByTheirTruePositiveWedgeWithoutAnyOriginalSpacetimePointAtAnOmittedOriginR4
open Set Filter Function TopologicalSpace
open scoped ContDiff Topology BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification Tod4 WedgeEdge Tod3.ChartCovariance
noncomputable section
local notation "E" => SpaceTimeModel

private theorem legsSmooth(κ:ℝ)(i:Ix4):ContDiff ℝ ∞ (originalMixedPhysicalDifferentiationLeg κ i):=by
 by_cases e:i=0
 · simp only [originalMixedPhysicalDifferentiationLeg,e,if_true]
   exact (((axisRead 0).contDiff.smul contDiff_const).sub ((axisRead 1).contDiff.smul contDiff_const)).const_smul κ
 · by_cases q:i=1
   · simp only [originalMixedPhysicalDifferentiationLeg,e,q,if_false,if_true]
     exact ((axisRead 0).contDiff.smul contDiff_const).add ((axisRead 1).contDiff.smul contDiff_const)
   · have h : originalMixedPhysicalDifferentiationLeg κ i=(fun _:E=>eAxis i):=funext (fun x=>by simp only [originalMixedPhysicalDifferentiationLeg,e,q,if_false])
     rw [h];exact contDiff_const

private theorem scaleColumns(a:ℝ)(i:Ix4):gncActualFourQuadrantBoostCL a (eAxis i)=actualFaceBoostScalar a i • eAxis i:=by
 have e:=gnc_actual_four_quadrant_boost_true_derivative_normal_eigenvalues a 0
 rw [(gnc_actual_four_quadrant_boost_has_true_fderiv a 0).fderiv] at e
 fin_cases i
 · simpa [actualFaceBoostScalar,actualFaceBoostExponent] using e.1
 · simpa [actualFaceBoostScalar,actualFaceBoostExponent] using e.2.1
 · simpa [actualFaceBoostScalar,actualFaceBoostExponent] using e.2.2.1
 · simpa [actualFaceBoostScalar,actualFaceBoostExponent] using e.2.2.2

private theorem commuteLegs(κ a:ℝ)(i:Ix4)(x:E):
 gncActualFourQuadrantBoostCL a (originalMixedPhysicalDifferentiationLeg κ i x)=
 originalMixedPhysicalDifferentiationLeg κ i (gncActualFourQuadrantBoostCL a x):=by
 let P:=gncActualFourQuadrantBoostCL a
 obtain ⟨u,v,_,_⟩:=gnc_actual_four_quadrant_boost_reads_all_coordinates a x
 have h0:axisRead 0 (P x)=a*axisRead 0 x:=by rw [show P x=_ from gnc_actual_four_quadrant_boost_is_same_linear_map a x];exact u
 have h1:axisRead 1 (P x)=(axisRead 1 x)*a⁻¹:=by rw [show P x=_ from gnc_actual_four_quadrant_boost_is_same_linear_map a x, v,div_eq_mul_inv]
 change axisRead 0 (gncActualFourQuadrantBoostCL a x)=_ at h0
 change axisRead 1 (gncActualFourQuadrantBoostCL a x)=_ at h1
 change P (_)=_
 by_cases z:i=0
 · subst i;simp only [originalMixedPhysicalDifferentiationLeg,if_true,map_smul,map_sub,scaleColumns,h0,h1,smul_smul]
   norm_num [P,scaleColumns,actualFaceBoostScalar,actualFaceBoostExponent,smul_smul,h0,h1,mul_comm]
 · by_cases u:i=1
   · subst i;simp only [originalMixedPhysicalDifferentiationLeg,z,if_false,if_true,map_add,map_smul,scaleColumns,h0,h1,smul_smul]
     norm_num [P,scaleColumns,actualFaceBoostScalar,actualFaceBoostExponent,smul_smul,h0,h1,mul_comm]
   · simp only [originalMixedPhysicalDifferentiationLeg,z,u,if_false]
     simpa [P,actualFaceBoostScalar,actualFaceBoostExponent,z,u] using scaleColumns a i

private theorem realWordSmooth(κ m:ℝ)(O:Opens E)(f:E→ℝ)(fs:ContDiffOn ℝ ∞ f O)(I:List Ix4):
 ContDiffOn ℝ ∞ (originalMixedPhysicalCoframeWord κ m I f) O:=by
 induction I with
 | nil =>exact fs
 | cons i I ih =>exact ((ih.fderiv_of_isOpen O.isOpen (by simp)).clm_apply (legsSmooth κ i).contDiffOn).add (contDiffOn_const.mul ih)

private theorem realWordBoost(κ m c a:ℝ)(O:Opens E)(f:E→ℝ)(fs:ContDiffOn ℝ ∞ f O)(p:E)(hp:p∈O)
 (po:gncActualFourQuadrantBoostCL a p∈O)
 (inv:f=ᶠ[𝓝 p](fun x=>c*f (gncActualFourQuadrantBoostCL a x)))(I:List Ix4):
 (originalMixedPhysicalCoframeWord κ m I f)=ᶠ[𝓝 p](fun x=>c*originalMixedPhysicalCoframeWord κ m I f (gncActualFourQuadrantBoostCL a x)):=by
 let P:=gncActualFourQuadrantBoostCL a
 have inside:∀ᶠ x in 𝓝 p,P x∈O:=P.continuous.continuousAt.eventually (O.isOpen.mem_nhds po)
 induction I with
 | nil=>exact inv
 | cons i I ih=>
   let q:=originalMixedPhysicalCoframeWord κ m I f
   filter_upwards [ih.eventuallyEq_nhds,inside] with x germ hx
   have D:=((((realWordSmooth κ m O f fs I).contDiffAt (O.isOpen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.comp x P.hasFDerivAt).const_mul c
   have g:q=ᶠ[𝓝 x](fun z=>c*q (P z)):=germ
   have value:q x=c*q (P x):=g.self_of_nhds
   have dr:fderiv ℝ q x (originalMixedPhysicalDifferentiationLeg κ i x)=c*fderiv ℝ q (P x) (originalMixedPhysicalDifferentiationLeg κ i (P x)):=by
     rw [g.fderiv_eq,show fderiv ℝ (fun z=>c*q (P z)) x=_ from D.fderiv,_root_.smul_apply,ContinuousLinearMap.comp_apply,commuteLegs,smul_eq_mul]
   change fderiv ℝ q x _+_*q x=c*(fderiv ℝ q (P x) _+_*q (P x))
   rw [dr,value];ring


/-- The boost equality is imposed strictly on physical points (A>0,B>0).
The Taylor jet is that of the smooth *written* tensor; no actual event is
adjoined at the missing point, and no stationarity is imposed outside DOC. -/
theorem the_positive_quadrant_return_at_a_possibly_missing_origin_pays_the_closed_value_and_both_normal_derivatives_of_every_actual_stationary_radial_angular_coframe_word
 (κ m c a:ℝ)(O:Opens E)(f:E→ℝ)(fs:ContDiffOn ℝ ∞ f O)(y:E)(yo:y∈O)
 (ha:0≤y 0)(hb:0≤y 1)(fix:gncActualFourQuadrantBoostCL a y=y)
 (inv:∀ᶠ z in 𝓝 y,0<z 0→0<z 1→f z=c*f (gncActualFourQuadrantBoostCL a z))(I:List Ix4):
 let u:=originalMixedPhysicalCoframeWord κ m I f
 u y=c*u y ∧ ∀j:Ix4,fderiv ℝ u y (eAxis j)=
    (c*actualFaceBoostScalar a j)*fderiv ℝ u y (eAxis j):=by
 intro u
 let P:=gncActualFourQuadrantBoostCL a
 obtain ⟨W,inc,ow,yw⟩:=mem_nhds_iff.mp inv
 let O':Set E:=(W∩O)∩P ⁻¹' (O:Set E)
 have op:IsOpen O':=(ow.inter O.isOpen).inter (O.isOpen.preimage P.continuous)
 have yp:P y∈O:=by change gncActualFourQuadrantBoostCL a y∈O;rw [fix];exact yo
 have yO:y∈O':=⟨⟨yw,yo⟩,yp⟩
 let V:=O'∩{z:E|0<z 0 ∧ 0<z 1}
 have vo:IsOpen V:=op.inter ((isOpen_lt continuous_const (axisRead 0).continuous).inter (isOpen_lt continuous_const (axisRead 1).continuous))
 have cl:y∈closure V:=the_two_positive_normal_coordinates_are_dense_in_the_genuine_closed_quadrant_of_each_open_room O' op y yO ha hb
 letI : (𝓝[V] y).NeBot:=mem_closure_iff_nhdsWithin_neBot.mp cl
 have own(z:E)(vz:z∈V):u=ᶠ[𝓝 z](fun w=>c*u (P w)):=by
   have orig:f=ᶠ[𝓝 z](fun w=>c*f (P w)):= (vo.eventually_mem vz).mono (fun w hw=>inc hw.1.1.1 hw.2.1 hw.2.2)
   exact realWordBoost κ m c a O f fs z vz.1.1.2 vz.1.2 orig I
 have sm:ContDiffOn ℝ ∞ u O:=realWordSmooth κ m O f fs I
 have s₀:=sm.contDiffAt (O.isOpen.mem_nhds yo)
 have s₁:=sm.contDiffAt (O.isOpen.mem_nhds yp)
 have bb(z:E)(vz:z∈V)(j:Ix4):fderiv ℝ u z (eAxis j)=(c*actualFaceBoostScalar a j)*fderiv ℝ u (P z) (eAxis j):=by
   have d:=(((sm.contDiffAt (O.isOpen.mem_nhds vz.1.2)).differentiableAt (by simp)).hasFDerivAt.comp z P.hasFDerivAt).const_mul c
   rw [(own z vz).fderiv_eq,show fderiv ℝ (fun w=>c*u (P w)) z=_ from d.fderiv,_root_.smul_apply,ContinuousLinearMap.comp_apply]
   change c*(fderiv ℝ u (P z)) (gncActualFourQuadrantBoostCL a (eAxis j))=_
   rw [scaleColumns,map_smul,smul_eq_mul];ring
 have ev:∀ᶠ z in 𝓝[V] y,z∈V:=self_mem_nhdsWithin
 have e₀:=tendsto_nhds_unique_of_eventuallyEq s₀.continuousAt.continuousWithinAt
   ((s₁.continuousAt.comp P.continuous.continuousAt).const_mul c).continuousWithinAt
   (ev.mono (fun z vz=>(own z vz).self_of_nhds))
 have py:P y=y:=fix
 constructor
 · simpa only [Function.comp_apply,py] using e₀
 · intro j
   let d:=fun z:E=>fderiv ℝ u z (eAxis j)
   have da:ContinuousAt d y:=((s₀.fderiv_right (m:=0) (by simp)).clm_apply contDiffAt_const).continuousAt
   have db:ContinuousAt d (P y):=((s₁.fderiv_right (m:=0) (by simp)).clm_apply contDiffAt_const).continuousAt
   have eq:=tendsto_nhds_unique_of_eventuallyEq da.continuousWithinAt
     ((db.comp P.continuous.continuousAt).const_mul (c*actualFaceBoostScalar a j)).continuousWithinAt (ev.mono (fun z vz=>bb z vz j))
   simpa only [Function.comp_apply,py,d] using eq

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_positive_quadrant_return_at_a_possibly_missing_origin_pays_the_closed_value_and_both_normal_derivatives_of_every_actual_stationary_radial_angular_coframe_word
