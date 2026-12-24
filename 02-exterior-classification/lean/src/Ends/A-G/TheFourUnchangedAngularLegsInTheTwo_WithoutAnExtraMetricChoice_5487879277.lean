import C30RSeatEndsTheTwoActualOrdinaryGaussianReceivingRoomsReadTheirOneOriginalCanonicalFourTensorOnTheirSharedPositiveWedgeAndAtItsSignedAxisR2
import C30RSeatEndsTheInstalledParameterizedCapOnEveryTrueMixedSignedDoubleIsTheCanonicalMovingAngularRindlerLimitUsingItsOwnPhysicalScreenAndTheThreeLiteralErnstTracesR3
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ContinuousLinearMap Tod4 Tod3.ChartCovariance Tod3.RestHarmonic Tod3.StationaryRicci Tod3.StationaryTransform
open scoped Topology Manifold ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "V" => (ℝ×ℝ×Ω)
local notation "C₄" => c30rTod5CanonicalTravelSlots
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C][ChartedSpace Ω C]


local notation "PC" => 𝓘(ℝ,Ω)
local notation "Bil" => (Ω→L[ℝ]Ω→L[ℝ]ℝ)
variable [IsManifold PC ∞ C]

theorem the_original_four_angular_entries_of_one_signed_Gaussian_screen_determine_its_whole_measured_angular_bilinear_form_at_the_very_same_native_center
 (i:C)(κ:ℝ)(G:Cov2)(γ:Bil)
 (own:∀k l:Fin 2,G (nativeArmOriginalCenter i) k.succ.succ l.succ.succ=(c30rTod5NormalizedMixedRindlerFourMatrix κ γ) k.succ.succ l.succ.succ):
 c30rTod5GenuineMixedLimitingAngularGram G ((chartAt Ω i) i)=γ:=by
 let B:=c30rTod5GenuineMixedLimitingAngularGram G ((chartAt Ω i) i)
 let a:Ω:=(1,0)
 let b:Ω:=(0,1)
 let L:=c30rTod5GenuineMixedAngularInjection
 have la:L a=eAxis 2:=by simp [L,a,c30rTod5GenuineMixedAngularInjection]
 have lb:L b=eAxis 3:=by simp [L,b,c30rTod5GenuineMixedAngularInjection]
 have h(p q:Ω):B p q=chartB G (nativeArmOriginalCenter i) (L p) (L q):=rfl
 have eaa:B a a=γ a a:=by rw [h,la,chartB_axes];exact own 0 0
 have eab:B a b=γ a b:=by rw [h,la,lb,chartB_axes];exact own 0 1
 have eba:B b a=γ b a:=by rw [h,lb,la,chartB_axes];exact own 1 0
 have ebb:B b b=γ b b:=by rw [h,lb,chartB_axes];exact own 1 1
 have de(u:Ω):u=u.1 • a+u.2 • b:=by ext <;>simp [a,b]
 apply ContinuousLinearMap.ext;intro u
 apply ContinuousLinearMap.ext;intro v
 change B u v=γ u v
 rw [de u,de v]
 simp only [map_add,map_smul,add_apply,smul_apply,eaa,eab,eba,ebb]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_four_angular_entries_of_one_signed_Gaussian_screen_determine_its_whole_measured_angular_bilinear_form_at_the_very_same_native_center
