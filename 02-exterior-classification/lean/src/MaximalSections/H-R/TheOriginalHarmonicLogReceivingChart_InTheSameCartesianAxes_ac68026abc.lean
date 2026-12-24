import C30RTod5TheLiteralHarmonicCartesianLogRatioDilationRetainsItsTrueTimeAndFourColumnsAtEveryActualFarPointR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel

def c30rTod5HarmonicLogSpatialReceiver (z:E):V :=
  Real.log (axisRead 1 z) • endUnitAxis 0+
    (axisRead 2 z) • endUnitAxis 1+(axisRead 3 z) • endUnitAxis 2

def c30rTod5HarmonicLogSpatialLeg (z:E)(i:Ix3):ℝ :=
  if i=0 then (axisRead 1 z)⁻¹ else 1

def c30rTod5HarmonicLogSpatialJacobian (z:E):E→L[ℝ]V :=
  (((axisRead 1 z)⁻¹ • axisRead 1).smulRight (endUnitAxis 0))+
    (axisRead 2).smulRight (endUnitAxis 1)+(axisRead 3).smulRight (endUnitAxis 2)

/-- No angular frame or fourth time column is introduced by the
logarithmic recut. Its spatial derivative is in the original
harmonic Cartesian axes, with the inverse-radius leg prescribed by
the actual receiving coordinate. -/
theorem c30rTod5_the_true_harmonic_log_receiver_has_the_original_three_Cartesian_legs_and_keeps_the_exact_four_dimensional_shape
    (z:E)(zp:0<axisRead 1 z):
    let ζ:=c30rTod5HarmonicLogSpatialReceiver
    let D:=c30rTod5HarmonicLogSpatialJacobian z
    (actualAxisRepack (c30rTod5HarmonicLogRatioShape z)).2=ζ z ∧
    ContDiffOn ℝ ∞ ζ {w:E|0<axisRead 1 w} ∧
    HasFDerivAt ζ D z ∧
    D (eAxis 0)=0 ∧
    ∀i:Ix3,D (eAxis i.succ)=c30rTod5HarmonicLogSpatialLeg z i • endUnitAxis i:=by
  intro ζ D
  have shape:(actualAxisRepack (c30rTod5HarmonicLogRatioShape z)).2=ζ z:=by
    apply PiLp.ext
    intro i
    change (c30rTod5HarmonicLogRatioShape z) i.succ = ζ z i
    fin_cases i <;> simp [c30rTod5HarmonicLogRatioShape,ζ,c30rTod5HarmonicLogSpatialReceiver, eAxis,endUnitAxis]
  have logS:ContDiffOn ℝ ∞ (fun w:E=>Real.log (axisRead 1 w)) {w:E|0<axisRead 1 w}:=
    fun w hw=>((Real.contDiffAt_log.mpr (show 0<axisRead 1 w from hw).ne').comp w
      (axisRead 1).contDiff.contDiffAt).contDiffWithinAt
  have S:ContDiffOn ℝ ∞ ζ {w:E|0<axisRead 1 w}:=by
    unfold ζ c30rTod5HarmonicLogSpatialReceiver
    exact ((logS.smul contDiffOn_const).add ((axisRead 2).contDiff.contDiffOn.smul contDiffOn_const)).add
      ((axisRead 3).contDiff.contDiffOn.smul contDiffOn_const)
  have logD:= (Real.hasDerivAt_log zp.ne').comp_hasFDerivAt z (axisRead 1).hasFDerivAt
  have d:HasFDerivAt ζ D z:=by
    unfold ζ c30rTod5HarmonicLogSpatialReceiver D c30rTod5HarmonicLogSpatialJacobian
    exact ((logD.smul_const (endUnitAxis 0)).add ((axisRead 2).hasFDerivAt.smul_const (endUnitAxis 1))).add
      ((axisRead 3).hasFDerivAt.smul_const (endUnitAxis 2))
  refine ⟨shape,S,d,?_,?_⟩
  · simp [D,c30rTod5HarmonicLogSpatialJacobian,_root_.add_apply,_root_.smul_apply,
      ContinuousLinearMap.smulRight_apply,eAxis,axisRead]
  · intro i
    fin_cases i <;> simp [D,c30rTod5HarmonicLogSpatialJacobian,c30rTod5HarmonicLogSpatialLeg,
      _root_.add_apply,_root_.smul_apply,ContinuousLinearMap.smulRight_apply,eAxis,axisRead]

/-- The same scalar coefficient's true first derivative in the
physical receiving chart. In particular stationarity gives a
vanishing time derivative rather than an asymptotic estimate. -/
theorem c30rTod5_the_cartesian_coefficient_in_the_same_log_room_reads_its_exact_time_and_spatial_first_derivatives
    (f:V→ℝ)(z:E)(zp:0<axisRead 1 z)(d:DifferentiableAt ℝ f (c30rTod5HarmonicLogSpatialReceiver z)):
    let ζ:=c30rTod5HarmonicLogSpatialReceiver
    fderiv ℝ (f∘ζ) z (eAxis 0)=0 ∧
      ∀i:Ix3,fderiv ℝ (f∘ζ) z (eAxis i.succ)=
        c30rTod5HarmonicLogSpatialLeg z i*graphDir (endUnitAxis i) f (ζ z):=by
  intro ζ
  have P:=c30rTod5_the_true_harmonic_log_receiver_has_the_original_three_Cartesian_legs_and_keeps_the_exact_four_dimensional_shape z zp
  have X:HasFDerivAt (f∘ζ) ((fderiv ℝ f (ζ z)).comp (c30rTod5HarmonicLogSpatialJacobian z)) z:=
    d.hasFDerivAt.comp z P.2.2.1
  rw [X.fderiv]
  refine ⟨?_,?_⟩
  · rw [ContinuousLinearMap.comp_apply,P.2.2.2.1,map_zero]
  · intro i
    rw [ContinuousLinearMap.comp_apply,P.2.2.2.2 i,map_smul,smul_eq_mul]
    rfl

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_harmonic_log_receiver_has_the_original_three_Cartesian_legs_and_keeps_the_exact_four_dimensional_shape
#print axioms EMClassification.Tod4.c30rTod5_the_cartesian_coefficient_in_the_same_log_room_reads_its_exact_time_and_spatial_first_derivatives
