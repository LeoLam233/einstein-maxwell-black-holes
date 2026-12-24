import C30RSeatEndsTheOriginalOrdinaryGaussianSwitchHasBothTruePhysicalTimeOrientationsInItsGenuineSmoothSignedCoordinateChangeWithTheExactCompensatedAngularAndRadialColumnsR2
import C30RSeatEndsTheTrueMixedAxisAngularZoomHasExactlyItsOriginalSignedFourDifferentialColumnsIncludingTheBackwardsStationaryDriftOnEitherInstalledSwitchR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function ContinuousLinearMap Tod4 Tod3.ChartCovariance Tod3.StationaryRicci
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "V" => (ℝ×ℝ×Ω)
local notation "PC" => 𝓘(ℝ,Ω)
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold PC ∞ C]

private theorem trueCompensatedColumnToSignedPhase6 (L:(ℝ×Ω)≃L[ℝ]SpaceModel)(v:E)(σ:ℝ)(sg:σ=1∨σ= -1)(V₀:Ω)
 (given:c30rTod5TrueSignedTubeColumns L v=(σ,0,-V₀)):
 v=σ • actualAxisRepack.symm ((1:ℝ),L (0,-(σ • V₀))):=by
 let S:=c30rTod5AbsoluteStationarySignedTravelSlots L
 apply S.injective
 change c30rTod5TrueSignedTubeColumns L v = _
 rw [given]
 change (σ,(0:ℝ),-V₀)=((actualAxisRepack (σ • actualAxisRepack.symm ((1:ℝ),L (0,-(σ • V₀))))).1,
   L.symm (actualAxisRepack (σ • actualAxisRepack.symm ((1:ℝ),L (0,-(σ • V₀))))).2)
 rw [map_smul,ContinuousLinearEquiv.apply_symm_apply]
 rcases sg with rfl|rfl <;> simp [Prod.smul_mk]

private theorem trueRindlerTravelFirstPhysicalBasis6 :
 c30rTod5CanonicalTravelSlots.symm ((1:ℝ),(0:ℝ),(0:Ω))=eAxis 0:=by
 apply c30rTod5CanonicalTravelSlots.injective
 rw [ContinuousLinearEquiv.apply_symm_apply]
 change ((1:ℝ),(0:ℝ),(0:Ω))=((eAxis 0) 0,(eAxis 0) 1,(eAxis 0) 2,(eAxis 0) 3)
 simp [eAxis] <;> rfl

theorem c30rTod6_on_the_same_ordinary_physical_shoulder_the_actual_ratio_time_leg_is_the_signed_native_compensated_travel_phase
 (L:(ℝ×Ω)≃L[ℝ]SpaceModel)(side g ε T σ:ℝ)(sg:σ=1∨σ= -1)(center:Ω)
 (P:StationaryFlow C)(flow:ContMDiff (RModel.prod PC) PC ∞ (fun w:ℝ×C=>P.eval w.1 w.2))
 (a θ:OpenPartialHomeomorph C Ω)(cb:ContMDiffOn PC PC ∞ a.symm a.target)(fw:ContMDiffOn PC PC ∞ θ θ.source)(z:E):
 let R:=c30rTod5CanonicalTravelSlots
 let foot:=center+ε • (R z).2.2
 let y:=P.eval (-(R z).1) (a.symm foot)
 let m:=σ • deriv (fun t:ℝ=>θ (P.eval t y)) 0
 let f:=actualOrdinaryOrientedRatioInverse L side g ε T σ center P a θ
 foot∈a.target→ y∈θ.source→ fderiv ℝ f z (eAxis 0)=σ • actualAxisRepack.symm ((1:ℝ),L (0,-m)):=by
 intro R foot y m f h₁ h₂
 have got:=the_two_physical_ordinary_normal_scales_have_the_actual_compensated_angular_and_radial_columns_with_their_correct_original_time_orientation
   L side g ε T σ center P flow a θ cb fw z h₁ h₂ ((1:ℝ),(0:ℝ),(0:Ω))
 rw [trueRindlerTravelFirstPhysicalBasis6] at got
 apply trueCompensatedColumnToSignedPhase6 L _ σ sg (deriv (fun t:ℝ=>θ (P.eval t y)) 0)
 simpa only [mul_one,mul_zero,smul_zero,map_zero,zero_add,neg_one_smul] using got

theorem c30rTod6_on_the_same_mixed_physical_shoulder_the_actual_ratio_time_leg_is_the_native_compensated_travel_phase
 (L:(ℝ×Ω)≃L[ℝ]SpaceModel)(side g ε T:ℝ)(center:Ω)
 (P:StationaryFlow C)(flow:ContMDiff (RModel.prod PC) PC ∞ (fun w:ℝ×C=>P.eval w.1 w.2))
 (a θ:OpenPartialHomeomorph C Ω)(cb:ContMDiffOn PC PC ∞ a.symm a.target)(fw:ContMDiffOn PC PC ∞ θ θ.source)(z:E):
 let R:=c30rTod5CanonicalTravelSlots
 let foot:=center+ε • (R z).2.2
 let y:=P.eval (-(R z).1) (a.symm foot)
 let m:=deriv (fun t:ℝ=>θ (P.eval t y)) 0
 let f:=actualMixedCorotatingSignedRatioInverse L side g ε T center P a θ
 foot∈a.target→y∈θ.source→ fderiv ℝ f z (eAxis 0)=actualAxisRepack.symm ((1:ℝ),L (0,-m)):=by
 intro R foot y m f h₁ h₂
 have got:=the_true_original_mixed_two_axis_zoom_has_the_literal_compensated_time_and_spatial_columns_of_its_own_signed_physical_material_chart
   L side g ε T center P flow a θ cb fw z h₁ h₂ ((1:ℝ),(0:ℝ),(0:Ω))
 rw [trueRindlerTravelFirstPhysicalBasis6] at got
 have rows:c30rTod5TrueSignedTubeColumns L (fderiv ℝ f z (eAxis 0))=((1:ℝ),(0:ℝ),-m):=by
   simpa only [mul_one,mul_zero,smul_zero,map_zero,zero_add,neg_one_smul] using got
 simpa only [one_smul] using trueCompensatedColumnToSignedPhase6 L _ 1 (Or.inl rfl) m rows
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_on_the_same_ordinary_physical_shoulder_the_actual_ratio_time_leg_is_the_signed_native_compensated_travel_phase
#print axioms EMClassification.C30RSeatEnds.c30rTod6_on_the_same_mixed_physical_shoulder_the_actual_ratio_time_leg_is_the_native_compensated_travel_phase
