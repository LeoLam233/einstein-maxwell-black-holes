import C30RTod5TheOriginalInnerClockInversePriceSurvivesItsTrueScaledPhysicalCoframeR3
import C30RSeatEndsTheActualZeroTimeEventOfTheOrdinaryPositiveGravityClockUsesItsPreciseConstantRatioOnTheOriginalTwoGaussianAxesAndItsActualSpatialLabelR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Matrix Tod4 Tod3.StationaryTransform Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel

/-- This is the differential of the very same physical clock, not an
independent covector chart. An arbitrary material angular registration or
a stationary translate changes neither of the two normal derivatives. -/
theorem the_logarithmic_reading_of_one_genuine_physical_clock_on_its_positive_double_axis_room_pays_its_exact_scaled_covector_and_dual_square_at_any_fixed_positive_normal_ratio
    (time:E→ℝ)(z:E)(κ σ c r μ ν:ℝ)(kp:0<κ)(rp:0<r)(mp:0<μ)(np:0<ν)
    (sign:σ^2=1)(za:z 0=μ*r)(zb:z 1=ν*r)
    (read:time=ᶠ[𝓝 z] fun w=>c+(σ/(2*κ))*(Real.log (w 0)-Real.log (w 1))):
    let α:Ix4→ℝ:= ![(2*κ*μ)⁻¹,-(2*κ*ν)⁻¹,0,0]
    r • chartPartial time z=σ • α ∧ ∀G:Matrix Ix4 Ix4 ℝ,
      r^2*c30rTod5ActualClockDualSquare G (chartPartial time z)=c30rTod5ActualClockDualSquare G α:=by
  intro α
  have pa:0<z 0:=za ▸ mul_pos mp rp
  have pb:0<z 1:=zb ▸ mul_pos np rp
  let l₀:=fun x:E=>Real.log (axisRead 0 x)
  let l₁:=fun x:E=>Real.log (axisRead 1 x)
  have da:HasFDerivAt l₀ ((z 0)⁻¹ • axisRead 0) z :=by
    change HasFDerivAt (Real.log ∘ ⇑(axisRead 0)) ((axisRead 0 z)⁻¹ • axisRead 0) z
    have realLog : HasDerivAt Real.log (axisRead 0 z)⁻¹ (axisRead 0 z):=Real.hasDerivAt_log pa.ne'
    exact realLog.comp_hasFDerivAt z (axisRead 0).hasFDerivAt
  have db:HasFDerivAt l₁ ((z 1)⁻¹ • axisRead 1) z :=by
    change HasFDerivAt (Real.log ∘ ⇑(axisRead 1)) ((axisRead 1 z)⁻¹ • axisRead 1) z
    have realLog : HasDerivAt Real.log (axisRead 1 z)⁻¹ (axisRead 1 z):=Real.hasDerivAt_log pb.ne'
    exact realLog.comp_hasFDerivAt z (axisRead 1).hasFDerivAt
  let V:=(σ/(2*κ)) • ((z 0)⁻¹ • axisRead 0-(z 1)⁻¹ • axisRead 1)
  have h:HasFDerivAt time V z:=by
    apply HasFDerivAt.congr_of_eventuallyEq _ read
    exact ((da.sub db).const_smul (σ/(2*κ))).const_add c
  have eq:r • chartPartial time z=σ • α:=by
    funext j
    simp only [Pi.smul_apply,chartPartial,h.fderiv]
    fin_cases j <;>simp [V,α,za,zb,axisRead,eAxis] <;>field_simp [mp.ne',np.ne',kp.ne',rp.ne'] <;>ring
  refine ⟨eq,?_⟩
  intro G
  let d:=chartPartial time z
  have e:c30rTod5ActualClockDualSquare G (r • d)=c30rTod5ActualClockDualSquare G (σ • α):=congrArg (c30rTod5ActualClockDualSquare G) eq
  unfold c30rTod5ActualClockDualSquare at e ⊢
  rw [frameTwoEval_smul_left,frameTwoEval_smul_right,frameTwoEval_smul_left,frameTwoEval_smul_right] at e
  change r^2*frameTwoEval G⁻¹ d d=frameTwoEval G⁻¹ α α
  calc _=r*(r*frameTwoEval G⁻¹ d d):=by ring
       _=σ*(σ*frameTwoEval G⁻¹ α α):=e
       _=σ^2*frameTwoEval G⁻¹ α α:=by ring
       _=frameTwoEval G⁻¹ α α:=by rw[sign,one_mul]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_logarithmic_reading_of_one_genuine_physical_clock_on_its_positive_double_axis_room_pays_its_exact_scaled_covector_and_dual_square_at_any_fixed_positive_normal_ratio
