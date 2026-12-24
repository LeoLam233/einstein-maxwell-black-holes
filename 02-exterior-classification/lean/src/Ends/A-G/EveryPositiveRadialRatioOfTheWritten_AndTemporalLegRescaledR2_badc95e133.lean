import C30RSeatEndsTheActuallyMeasuredStaticTimeExtremeModelHasItsOwnNegativeDeterminantAndExactInverseClockColumnInTheNativeFourAxesR2
import C30RSeatEndsTheAngularAreaAndTrueHorizontalNormalDensityOfAllCanonicalErnstParametersBelongToTheExactFourMetricInTheActualOriginalDegenerateCorotatingEventR2
namespace EMClassification.C30RSeatEnds
open Set Function Filter Matrix Topology Tod4 Tod3.StationaryTransform Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
local notation "Ω" => (ℝ×ℝ)

def actualExtremeRadialBasisScale (r:ℝ)(a:Ix4):ℝ:=if a=0 then r else if a=1 then r⁻¹ else 1

/-- Every positive radial ratio is allowed, regardless of the angular
velocity and of the original Ernst parameter. -/
theorem each_positive_native_ratio_of_the_original_extreme_canonical_model_is_the_unit_ratio_matrix_on_its_exact_rescaled_time_and_radial_basis
 (g:Ω→L[ℝ]Ω→L[ℝ]ℝ)(Γ r:ℝ)(xp:0<r)(w v:Ω)(s b c ψ:ℝ)(a k:Ix4):
 originalExtremeSharpHorizonSlot g Γ r w v s b c ψ a k=
   actualExtremeRadialBasisScale r a*actualExtremeRadialBasisScale r k*originalExtremeSharpHorizonSlot g Γ 1 w v s b c ψ a k:=by
 let I:=fun (a:Ix4)=>originalLinearPhaseReading (eAxis a)
 have basis(B:Ω→L[ℝ]Ω→L[ℝ]ℝ)(h:ℝ):
   actualNHDegenerateStaticTimeModel B h r w (I a) (I k)=
     actualExtremeRadialBasisScale r a*actualExtremeRadialBasisScale r k*
       actualNHDegenerateStaticTimeModel B h 1 w (I a) (I k):=by
   have zeroL(y:Ω):B (0,0) y=0:=by change B 0 y=0;simp
   have zeroR(y:Ω):B y (0,0)=0:=by change B y 0=0;simp
   fin_cases a <;>fin_cases k <;>
     simp [I,actualNHDegenerateStaticTimeModel,originalLinearPhaseReading,chargedGaussianAngleProjection,
       axisRead,eAxis,actualExtremeRadialBasisScale,map_smul,smul_eq_mul,zeroL,zeroR] <;>
     field_simp [xp.ne'] <;>ring
 exact basis _ _
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.each_positive_native_ratio_of_the_original_extreme_canonical_model_is_the_unit_ratio_matrix_on_its_exact_rescaled_time_and_radial_basis
