import C30RSeatEndsTheGenuineTwoNormalHorizonAxisGivesItsStaticRadialAndAngularBarrierCoefficientsAndActualCompactJetMarginsDirectlyFromItsSignedFourDimensionalFieldR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Matrix Tod4
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "Bil" => (Ω→L[ℝ]Ω→L[ℝ]ℝ)
local notation "Mat" => (Matrix Ix4 Ix4 ℝ)

/-- All angular derivatives are retained: the model identity holds on
an open germ, even when the centre alone has been fixed. -/
theorem on_the_same_open_angular_ratio_germ_the_physical_canonical_two_normal_cap_equals_the_actual_radial_and_angular_blocks_of_its_own_signed_axis
 (L:ℝ→Ω→ℝ)(G:ℝ→Ω→Bil)(F:ℝ→Ω→Mat)(O:Set Ω)(op:IsOpen O)(s μ ν κ ε:ℝ)(center:Ω)(z:E):
 let C₀:=fun (t:ℝ)(x:Ω)(i j:Ix4)=>L t x*((eAxis i 0*eAxis j 1+eAxis i 1*eAxis j 0)/2+
      G t x (eAxis i 2,eAxis i 3) (eAxis j 2,eAxis j 3))
 let ψ:=actualTwoRatioRindlerShape μ ν κ
 let foot:=fun w:E=>center+ε • (axisRead 2 w,axisRead 3 w)
 (∀x∈O,F s x=C₀ s x)→foot z∈O→
 actualMeasuredRindlerCapInItsMovingAngularRatio C₀ ψ center ε s=ᶠ[𝓝 z]
 fun w:E=>let A:=F s (foot w);c30rTod5RindlerStationaryPhysicalMatrix (2*μ*ν*A 0 1) (κ*w 1) (actualRindlerAngularBlock A) 0:=by
 intro C₀ ψ foot owns hit
 have fc:Continuous foot:=continuous_const.add ((continuous_const (y:=ε)).smul ((axisRead 2).continuous.prodMk (axisRead 3).continuous))
 have zero:c30rTod5RindlerStationaryShear 0=1:=by ext i j;fin_cases i <;>fin_cases j <;>rfl
 filter_upwards [fc.continuousAt.preimage_mem_nhds (op.mem_nhds hit)] with w hw
 have point:=the_true_all_time_rindler_comparison_pays_its_lapse_and_radial_and_screen_blocks_at_the_actual_moving_mark_without_setting_either_normal_ratio_equal_to_one μ ν κ L G s ε center w
 have orig:F s (foot w)=C₀ s (foot w):=owns _ hw
 ext i j
 rw [show actualMeasuredRindlerCapInItsMovingAngularRatio C₀ ψ center ε s w i j=_ from point i j,orig]
 have zz:((0,0):Ω)=0:=rfl
 simp only [c30rTod5RindlerStationaryPhysicalMatrix,zero,Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one]
 change L s (foot w)*(μ*ν*(eAxis i 1*eAxis j 1-κ^2*(w 1)^2*eAxis i 0*eAxis j 0)+G s (foot w) (eAxis i 2,eAxis i 3) (eAxis j 2,eAxis j 3))=_
 fin_cases i <;>fin_cases j <;>
   simp [c30rTod5RindlerStationaryDiagonal,actualRindlerAngularBlock,C₀,eAxis,zz] <;>ring
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.on_the_same_open_angular_ratio_germ_the_physical_canonical_two_normal_cap_equals_the_actual_radial_and_angular_blocks_of_its_own_signed_axis
