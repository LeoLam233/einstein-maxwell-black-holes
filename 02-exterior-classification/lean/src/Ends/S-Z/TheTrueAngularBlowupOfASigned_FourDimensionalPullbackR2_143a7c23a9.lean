import C30RSeatEndsTheSameGenuineMixedRindlerRoomOwnsItsActualErnstDeformedNormalFormAndFullCoframePricesAtOnceWithoutAddingTheOriginOrRechoosingThePhysicalTensorR3
import C30RSeatEndsTheSameActuallyInstalledPhysicalDoubleReadsItsNonlinearCutoffAndFirstMetricJetInEveryTrueRescaledTransitionRoomR2

namespace EMClassification.C30RSeatEnds
open Set Function Filter Metric Matrix ClassificationInput Tod4 Tod3.ChartCovariance Tod3.RestHarmonic Tod3.StationaryTransform
open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "A4" => (Matrix Ix4 Ix4 ℝ)

def normalizedRindlerShapeJacobian (ψ:E→E) (z:E):A4:=
 fun i j=>(fderiv ℝ ψ z (eAxis j)) i

/-- Current radius and time are rescaled on the same true signed axes.  The
last two entries are increments in the *receiving* angular coordinates. Thus
the angular compensation and the two physical normal ratios are not discarded. -/
def actualTwoRatioRindlerShape (μ ν κ:ℝ) (z:E):E:=
   (μ*(axisRead 1 z)*Real.exp (κ*axisRead 0 z)) • eAxis 0+
   (ν*(axisRead 1 z)*Real.exp (-(κ*axisRead 0 z))) • eAxis 1+
   c30rTod5LiftArmScreen (axisRead 2 z,axisRead 3 z)

def actualRindlerAngularIncrement (z:E):E:=c30rTod5LiftArmScreen (axisRead 2 z,axisRead 3 z)

theorem both_material_normal_ratios_and_the_genuine_receiving_angle_are_smooth_in_the_same_rescaled_rindler_room (μ ν κ:ℝ):
    ContDiff ℝ ∞ (actualTwoRatioRindlerShape μ ν κ) ∧ ContDiff ℝ ∞ actualRindlerAngularIncrement:=by
  have a:ContDiff ℝ ∞ actualRindlerAngularIncrement:=by
    change ContDiff ℝ ∞ (fun z:E=>(axisRead 2 z) • eAxis 2+(axisRead 3 z) • eAxis 3)
    exact ((axisRead 2).contDiff.smul contDiff_const).add ((axisRead 3).contDiff.smul contDiff_const)
  refine ⟨?_,a⟩
  have tim:ContDiff ℝ ∞ (fun z:E=>κ*axisRead 0 z):=contDiff_const.mul (axisRead 0).contDiff
  have ha:ContDiff ℝ ∞ (fun z:E=>μ*axisRead 1 z*Real.exp (κ*axisRead 0 z)):=(contDiff_const.mul (axisRead 1).contDiff).mul tim.exp
  have hb:ContDiff ℝ ∞ (fun z:E=>ν*axisRead 1 z*Real.exp (-(κ*axisRead 0 z))):=(contDiff_const.mul (axisRead 1).contDiff).mul tim.neg.exp
  exact ((ha.smul contDiff_const).add (hb.smul contDiff_const)).add a

/-- Exact chart/coframe identity for the true physical tensor (also on a
positive side whose limiting corner is unavailable in the spacetime). -/
theorem the_original_two_normal_writer_after_angular_blowup_has_exactly_the_rescaled_signed_metric_with_both_derivative_columns_and_no_remaining_inverse_radius
    (g:Cov2)(ψ:E→E)(c z:E)(ε:ℝ)(ep:ε≠0)(dz:DifferentiableAt ℝ ψ z):
    let f:=fun w:E=>c+ε • ψ w
    let J:=normalizedRindlerShapeJacobian f z
    let P:=normalizedRindlerShapeJacobian ψ z
    (ε⁻¹^2) • (J.transpose * g (f z) * J)=P.transpose*g (f z)*P:=by
  intro f J P
  have df:fderiv ℝ f z=ε • fderiv ℝ ψ z:=
    ((dz.hasFDerivAt.const_smul ε).const_add c).fderiv
  have j:J=ε • P:=by
    ext i k
    change (fderiv ℝ f z (eAxis k)) i=ε*((fderiv ℝ ψ z (eAxis k)) i)
    rw [df];rfl
  rw [j,Matrix.transpose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_smul,
      show ε⁻¹^2*ε*ε=1 by field_simp,one_smul]

variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]

theorem the_same_actual_counted_mixed_rindler_end_reads_the_uncut_deformed_tensor_on_its_positive_angular_blowup_without_putting_the_zero_corner_in_spacetime
    {H:ClassificationInput (M:=M) (S:=S)}(Q:ActualNormalizedErnstPotentials H){τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)
    {Y:Ω×C→M}{κ:ℝ}{i:C}{A:OriginalCountedPhysicalRindlerPatch H Y κ i}
    (B:OriginalCountedSignedSharpRindlerRoom Q adm A)(s:ℝ)(hs:s∈Icc (0:ℝ) 1)
    (μ ν ε:ℝ)(ep:ε≠0)(c z:E):
    let ψ:=actualTwoRatioRindlerShape μ ν κ
    let f:=fun w:E=>c+ε • ψ w
    let J:=normalizedRindlerShapeJacobian f z
    let P:=normalizedRindlerShapeJacobian ψ z
    f z∈B.O → 0<(f z) 0 → 0<(f z) 1 →
    (ε⁻¹^2) • (J.transpose * restMassActualNativeSpacetimeTensorPull A.X (c30rGlobalSharpTensor Q s) (f z) * J)
      =P.transpose*B.g s (f z)*P:=by
  intro ψ f J P ho ha hb
  rw [←B.physical s hs _ ho ha hb]
  exact the_original_two_normal_writer_after_angular_blowup_has_exactly_the_rescaled_signed_metric_with_both_derivative_columns_and_no_remaining_inverse_radius
       (B.g s) ψ c z ε ep ((both_material_normal_ratios_and_the_genuine_receiving_angle_are_smooth_in_the_same_rescaled_rindler_room μ ν κ).1.contDiffAt.differentiableAt (by simp))

#print axioms both_material_normal_ratios_and_the_genuine_receiving_angle_are_smooth_in_the_same_rescaled_rindler_room
#print axioms the_same_actual_counted_mixed_rindler_end_reads_the_uncut_deformed_tensor_on_its_positive_angular_blowup_without_putting_the_zero_corner_in_spacetime
end
end EMClassification.C30RSeatEnds
