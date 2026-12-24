import C30RTod6TheActualStationaryGeneratorInTheRegularFiniteComparisonCoordinatesIsThePhysicalBoostAndItsOwnAngularAction

namespace EMClassification.Tod4
open Set Function ContinuousLinearMap C30RSeatEnds WedgeEdge
open Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "A" => (ℝ×ℝ)

theorem c30rTod5_the_true_written_signed_boost_generator_reads_both_actual_normal_legs_of_its_own_physical_time_motion
    (κ:ℝ)(P:ℝ×A→A)(z:E)(ps:ContDiffAt ℝ ∞ P (0,(z 2,z 3))):
    let K:=genuineMaterialActionGenerator (originalErnstTwoNormalAction κ P) z
    K 0=κ*z 0 ∧ K 1= -(κ*z 1):=by
  intro K
  let B:=originalErnstTwoNormalAction κ P
  let a:ℝ→ℝ×E:=fun t=>(t,z)
  have ad:HasDerivAt a ((1:ℝ),(0:E)) 0:=(hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) z)
  have k:ContDiff ℝ ∞ (fun w:ℝ×E=>κ*w.1):=contDiff_const.mul contDiff_fst
  have c(i:Ix4):ContDiff ℝ ∞ (fun w:ℝ×E=>w.2 i):=(axisRead i).contDiff.comp contDiff_snd
  have p:=ps.comp (0,z) (contDiff_fst.prodMk ((c 2).prodMk (c 3))).contDiffAt
  have bs:ContDiffAt ℝ ∞ B (0,z):=
    (((((Real.contDiff_exp.comp k).mul (c 0)).contDiffAt.smul contDiffAt_const).add
       (((Real.contDiff_exp.comp k.neg).mul (c 1)).contDiffAt.smul contDiffAt_const)).add
       ((contDiffAt_fst.comp _ p).smul contDiffAt_const)).add ((contDiffAt_snd.comp _ p).smul contDiffAt_const)
  have d:HasDerivAt (B∘a) K 0:=(bs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 ad
  have d₀:HasDerivAt (fun t:ℝ=>(B (t,z)) 0) (K 0) 0:=(axisRead 0).hasFDerivAt.comp_hasDerivAt 0 d
  have d₁:HasDerivAt (fun t:ℝ=>(B (t,z)) 1) (K 1) 0:=(axisRead 1).hasFDerivAt.comp_hasDerivAt 0 d
  have o₀:HasDerivAt (fun t:ℝ=>(B (t,z)) 0) (κ*z 0) 0:=by
    simpa [B,originalErnstTwoNormalAction,originalErnstAngularCoordinateLift,axisRead,eAxis] using
      (((hasDerivAt_id (0:ℝ)).const_mul κ).exp.mul_const (z 0))
  have o₁:HasDerivAt (fun t:ℝ=>(B (t,z)) 1) (-(κ*z 1)) 0:=by
    simpa [B,originalErnstTwoNormalAction,originalErnstAngularCoordinateLift,axisRead,eAxis,neg_mul] using
      (((hasDerivAt_id (0:ℝ)).const_mul κ).neg.exp.mul_const (z 1))
  exact ⟨d₀.unique o₀,d₁.unique o₁⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_written_signed_boost_generator_reads_both_actual_normal_legs_of_its_own_physical_time_motion
