import C30RTod5TheOriginalTrueUnequalClockHarmonicLogarithmicNormalizationHasBothGenuineMetricGermsAndExactSpatialInverseR3
import C30RTod5TheOldHarmonicLogComparisonCenterKeepsTheSameUnscaledTrueCartesianHeightDifferentialExactlyR2

namespace EMClassification.Tod4
open Set Filter Function Topology ContinuousLinearMap
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel

set_option maxHeartbeats 0 in
/-- Smoothness of the actual comparison roof is smoothness of the same
unscaled original Cartesian height at the real center. The positive
clock multiplier is the only new factor in the three first derivatives. -/
theorem c30rTod5_the_true_unequal_clock_log_roof_pays_its_literal_cartesian_smooth_height_and_its_exact_unscaled_center_gradient
    (v:V→ℝ)(q:V)(e ν:ℝ)(ep:0<e)(νp:0<ν):
    let F:=c30rTod5TrueAffineHarmonicLogRoom q e ν
    let X:=fun y:V=>(actualAxisRepack (F (actualAxisRepack.symm (0,y)))).2
    let h:=fun y=>v (X y)/(e*ν)
    let x:=endUnitAxis (0:Ix3)
    ContDiffAt ℝ ∞ h x→
    ContDiffAt ℝ ∞ v q ∧ fderiv ℝ v q=ν • fderiv ℝ h x:=by
  intro F X h x hs
  let I:=c30rTod5TrueAffineHarmonicLogRoomInverse q e ν
  let L:=fun y:V=>(actualAxisRepack (I (actualAxisRepack.symm (0,y)))).2
  obtain ⟨Is,FI,IF⟩:=c30rTod5_the_true_compensated_cartesian_and_logarithmic_rooms_are_exact_smooth_local_inverses q e ν ep.ne' νp.ne'
  have Ls:ContDiff ℝ ∞ L:=
    (contDiff_snd.comp actualAxisRepack.contDiff).comp
      (Is.comp (actualAxisRepack.symm.contDiff.comp (contDiff_const.prodMk contDiff_id)))
  have xp:x 0=1:=by simp [x,endUnitAxis]
  let z:=actualAxisRepack.symm ((0:ℝ),x)
  have zp:0<axisRead 1 z:=by change 0<x 0;rw [xp];norm_num
  have zx:axisRead 0 z=0:=rfl
  have z2:axisRead 2 z=0:=by change x 1=0;simp [x,endUnitAxis]
  have z3:axisRead 3 z=0:=by change x 2=0;simp [x,endUnitAxis]
  have ζ:c30rTod5HarmonicLogSpatialReceiver z=0:=by
    have z1:axisRead 1 z=1:=xp
    simp [c30rTod5HarmonicLogSpatialReceiver,z1,z2,z3]
  have eq:F z=actualAxisRepack.symm (0,q):=by
    apply actualAxisRepack.injective
    rw [(c30rTod5_the_actual_affine_harmonic_log_room_keeps_its_own_time_space_and_every_written_differential_column q e ν z zp).1,
      actualAxisRepack.apply_symm_apply,zx,ζ,smul_zero,add_zero,mul_zero]
  have Lq:L q=x:=by
    unfold L
    rw [←eq,show I (F z)=z from IF z zp]
    change (actualAxisRepack (actualAxisRepack.symm (0,x))).2=x
    rw [actualAxisRepack.apply_symm_apply]
  have XI (y:V):X (L y)=y:=by
    let a:=actualAxisRepack.symm ((0:ℝ),y)
    have c:(actualAxisRepack (I a)).1=0:=by
      have a₀:a 0=0:=rfl
      change I a 0=0
      simp [I,c30rTod5TrueAffineHarmonicLogRoomInverse,eAxis,a₀]
    have w:actualAxisRepack.symm (0,L y)=I a:=by
      apply actualAxisRepack.injective
      rw [actualAxisRepack.apply_symm_apply]
      exact Prod.ext c.symm rfl
    change (actualAxisRepack (F (actualAxisRepack.symm (0,L y)))).2=y
    rw [w,show F (I a)=a from FI a]
    change (actualAxisRepack (actualAxisRepack.symm (0,y))).2=y
    rw [actualAxisRepack.apply_symm_apply]
  have vh:v=(fun y=>e*ν*h (L y)):=by
    funext y
    change v y=e*ν*(v (X (L y))/(e*ν))
    rw [XI]
    field_simp [ep.ne',νp.ne']
  have g:ContDiffAt ℝ ∞ h (L q):=by rw [Lq];exact hs
  have LL:ContDiffAt ℝ ∞ L q:=Ls.contDiffAt
  have hh:ContDiffAt ℝ ∞ (h ∘ L) q:=g.comp q LL
  have vs:ContDiffAt ℝ ∞ v q:=by
    rw [vh]
    exact contDiffAt_const.mul hh
  have xnear:∀ᶠ y in 𝓝 x,0<y 0:=(isOpen_lt continuous_const
    (normActualEuclideanAxisProjection (0:Ix3)).continuous).eventually_mem (show 0<x 0 by rw [xp];norm_num)
  let h₀:=fun y: V=>e⁻¹*v (q+e • c30rTod5HarmonicLogSpatialReceiver (actualAxisRepack.symm (0,y)))
  have hEq:h₀=ᶠ[𝓝 x](fun y=>ν*h y):=by
    filter_upwards [xnear] with y hy
    have dx:X y=q+e • c30rTod5HarmonicLogSpatialReceiver (actualAxisRepack.symm (0,y)):=
      congrArg Prod.snd
        (c30rTod5_the_actual_affine_harmonic_log_room_keeps_its_own_time_space_and_every_written_differential_column q e ν
          (actualAxisRepack.symm (0,y)) hy).1
    change e⁻¹*v (q+e • c30rTod5HarmonicLogSpatialReceiver (actualAxisRepack.symm (0,y)))=ν*(v (X y)/(e*ν))
    rw [dx]
    field_simp [ep.ne',νp.ne']
  have old:=c30rTod5_the_same_old_harmonic_height_recovers_its_exact_unscaled_cartesian_slope_at_the_true_logarithmic_wall_center
    v q e ep (vs.differentiableAt (by simp))
  have hd:HasFDerivAt h (fderiv ℝ h x) x:=(hs.differentiableAt (by simp)).hasFDerivAt
  have j:fderiv ℝ h₀ x=fderiv ℝ v q:=old.2.1
  exact ⟨vs,j.symm.trans (hEq.fderiv_eq.trans (hd.const_mul ν).fderiv)⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_unequal_clock_log_roof_pays_its_literal_cartesian_smooth_height_and_its_exact_unscaled_center_gradient
