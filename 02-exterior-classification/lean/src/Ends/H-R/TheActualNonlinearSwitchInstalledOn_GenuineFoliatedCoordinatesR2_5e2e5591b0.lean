import C30RSeatEndsTheTrueTemporalInputsAndSymmetricInstalledFourTensorAreRetainedInEveryActualFoliatedMovingCoframeOfTheSameSignedAnnularSwitch
namespace EMClassification.C30RSeatEnds
open Set Function Filter Metric Matrix Tod4 Tod3.StationaryTransform Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

variable {B I J L:Type*} [TopologicalSpace B] {d:B→ℝ} {S:Set ℝ}
variable {C:ActualPhysicalDoubleChartCover d I SpaceModel}


/-- A positive-gravity blowup divides all four metric slots by the same
physical epsilon squared. Realize that factor in the *same* invertible
four columns, so the nonlinear ADM switch commutes, even at either
endpoint of its actual cutoff. -/
theorem the_installed_original_closed_switch_after_its_genuine_positive_gravity_scale_has_exactly_the_same_normalized_ADM_endpoints_and_actual_symmetric_four_matrix
   (W:C30RTod5PhysicalRawAndModelSource C S J L)(j:J)(l:L)(kind:W.kind j=.switch l)
   (s:ℝ)(ss:s∈S)(x:ActualFillingDouble d)(inRoom:x∈W.room j)
   (P:Matrix Ix4 Ix4 ℝ)(pu:IsUnit P.det)(pt:P 0 0≠0)(px:∀i:Ix3,P 0 i.succ=0)
   (ε:ℝ)(ep:ε≠0):
   let y:=C.chart (W.home j) x
   let G:=W.G j s y;let M:=W.M j s y;let F:=W.signedPhysicalSeed.wholeGenuineFamily.actualTensor s (W.home j) y
   let read:=fun a:Matrix Ix4 Ix4 ℝ=>(ε⁻¹^2) • (P.transpose*a*P)
   read F=c30rTod5GenuineNativeTemporalCutoff (read G) (read M) (W.cut j y) ∧
   read G∈genuineTemporalTerminalMatrixRoom ∧ read M∈genuineTemporalTerminalMatrixRoom ∧ (read F).transpose=read F:=by
 intro y G M F read
 let D:Matrix Ix4 Ix4 ℝ:=ε⁻¹ • P
 have dn:IsUnit D.det:=by
   apply isUnit_iff_ne_zero.mpr
   rw [show D=ε⁻¹ • P from rfl,Matrix.det_smul]
   exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero ep)) (isUnit_iff_ne_zero.mp pu)
 have tz:D 0 0≠0:=mul_ne_zero (inv_ne_zero ep) pt
 have zz(k:Ix3):D 0 k.succ=0:=by change ε⁻¹*P 0 k.succ=0;rw [px,mul_zero]
 have mix:=the_installed_physical_double_in_its_real_signed_switch_room_reads_the_nonlinear_ADM_formula_in_its_original_scaled_coframe W j l kind s ss x inRoom D dn (D 0 0) tz rfl zz
 have sides:=the_true_receiving_switch_has_temporal_raw_and_model_matrices_and_the_actual_installed_tensor_is_symmetric_in_its_original_rescaled_foliated_coframe W j l kind s ss x inRoom D dn tz zz
 have same(a:Matrix Ix4 Ix4 ℝ):D.transpose*a*D=read a:=by
   simp only [D,read,Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,pow_two]
 constructor
 · simpa only [same] using mix.1
 · simpa only [same] using sides
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_installed_original_closed_switch_after_its_genuine_positive_gravity_scale_has_exactly_the_same_normalized_ADM_endpoints_and_actual_symmetric_four_matrix
