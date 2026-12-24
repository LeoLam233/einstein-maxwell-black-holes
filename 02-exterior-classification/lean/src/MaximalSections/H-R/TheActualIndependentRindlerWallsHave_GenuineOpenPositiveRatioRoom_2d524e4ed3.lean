import C30RTod5TheActualScaledPositiveOldEndGetsIndependentTrueRadialAndAngularComparisonWallsWithoutAWidthApertureCycle
import C30RTod5TheOneTrueNativeShrinkMetricFamilyPaysTheEntireUniformWeightedAngleReserveFromItsPositiveReferenceClockAtTheActualZeroScaleR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

local notation "E" => SpaceTimeModel

def c30rTod5TrueRectangularLogWallClock (cr ca d:ℝ)(z:E):ℝ :=
    axisRead 0 z+d-c30rTod5CenteredRealFixedLogOrAngleWall cr (Real.log (axisRead 1 z))-
    c30rTod5CenteredRealFixedLogOrAngleWall ca (axisRead 2 z)-
    c30rTod5CenteredRealFixedLogOrAngleWall ca (axisRead 3 z)

/-- The two independent spatial walls live on the physical normalized
spacetime chart, not a frozen value of the angular label. It is the
same temporal differential used by the graph observer. -/
theorem c30rTod5_the_true_physical_rectangular_wall_has_its_exact_log_radial_and_two_angular_covector_components
    (B cr ca:ℝ)(Bp:0≤B)(cp:0<cr)(ap:0<ca)(z:E)(zp:0<axisRead 1 z):
    let wr:=c30rTod5CenteredRealFixedLogOrAngleWall cr
    let wa:=c30rTod5CenteredRealFixedLogOrAngleWall ca
    let θ:=c30rTod5TrueRectangularLogWallClock cr ca (B+1)
    let a:=-deriv wr (Real.log (axisRead 1 z))
    let b:=-deriv wa (axisRead 2 z)
    let c:=-deriv wa (axisRead 3 z)
    ContDiffOn ℝ ∞ θ {q:E|0<axisRead 1 q} ∧ |a|≤cr ∧ |b|≤ca ∧ |c|≤ca ∧
    graphActualClockCovector θ z= ![1,a/(axisRead 1 z),b,c] ∧
    (∀v:E,axisRead 0 v=1→axisRead 1 v=0→axisRead 2 v=0→axisRead 3 v=0→fderiv ℝ θ z v=1) ∧
    (axisRead 1 z=1→axisRead 2 z=0→axisRead 3 z=0→fderiv ℝ θ z=axisRead 0):=by
  intro wr wa θ a b c
  obtain ⟨_,_,wrs,was,wrB,waB,wrZ,waZ,_,_⟩:=
    c30rTod5_actual_old_wall_uses_independent_radial_and_angular_widths_and_has_zero_physical_spatial_slope_at_its_center
      B cr ca Bp cp ap
  let q:=fun x:E=>Real.log (axisRead 1 x)
  have qs:ContDiffOn ℝ ∞ q {x:E|0<axisRead 1 x}:=
    ((axisRead 1).contDiff.contDiffOn).log (fun x hx=>ne_of_gt hx)
  have dr:HasFDerivAt q ((axisRead 1 z)⁻¹ • axisRead 1) z:=
    (Real.hasDerivAt_log zp.ne').comp_hasFDerivAt z (axisRead 1).hasFDerivAt
  have wrD:HasDerivAt wr (deriv wr (q z)) (q z):=(wrs.differentiable (by simp) _).hasDerivAt
  have waD(t:ℝ):HasDerivAt wa (deriv wa t) t:=(was.differentiable (by simp) _).hasDerivAt
  have g₁:HasFDerivAt (wr∘q) ((deriv wr (q z)*(axisRead 1 z)⁻¹) • axisRead 1) z:=by
    simpa only [smul_smul] using wrD.comp_hasFDerivAt z dr
  have g₂:HasFDerivAt (wa∘axisRead 2) ((deriv wa (axisRead 2 z)) • axisRead 2) z:=
    (waD _).comp_hasFDerivAt z (axisRead 2).hasFDerivAt
  have g₃:HasFDerivAt (wa∘axisRead 3) ((deriv wa (axisRead 3 z)) • axisRead 3) z:=
    (waD _).comp_hasFDerivAt z (axisRead 3).hasFDerivAt
  have D:HasFDerivAt θ (axisRead 0-(deriv wr (q z)*(axisRead 1 z)⁻¹) • axisRead 1-
      (deriv wa (axisRead 2 z)) • axisRead 2-(deriv wa (axisRead 3 z)) • axisRead 3) z:=
    ((((axisRead 0).hasFDerivAt.add_const (B+1)).sub g₁).sub g₂).sub g₃
  refine ⟨((((axisRead 0).contDiff.contDiffOn.add contDiffOn_const).sub
    (wrs.contDiffOn.comp qs (fun _ _=>mem_univ _))).sub
      (was.comp (axisRead 2).contDiff).contDiffOn).sub (was.comp (axisRead 3).contDiff).contDiffOn,
    ?_,?_,?_,?_,?_,?_⟩
  · simpa only [a,abs_neg] using wrB (q z)
  · simpa only [b,abs_neg] using waB (axisRead 2 z)
  · simpa only [c,abs_neg] using waB (axisRead 3 z)
  · funext i
    change (fderiv ℝ θ z) (eAxis i)=_
    rw [D.fderiv]
    fin_cases i <;>simp [a,b,c,q,axisRead,eAxis,div_eq_mul_inv]
  · intro v vt vr v₂ v₃
    rw [D.fderiv]
    simp [vt,vr,v₂,v₃]
  · intro r u v
    rw [D.fderiv,show q z=0 by simp [q,r],u,v,wrZ,waZ]
    simp

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_physical_rectangular_wall_has_its_exact_log_radial_and_two_angular_covector_components
