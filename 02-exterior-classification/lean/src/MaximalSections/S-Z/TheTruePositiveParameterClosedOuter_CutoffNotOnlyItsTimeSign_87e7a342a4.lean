import C30RTod5TheSameActualHarmonicFarEndHasOneClosedShoulderTimeDirectionThroughoutTheEntirePositiveSharpBand

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix ContinuousLinearMap
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

/-- The actual raw and flat endpoint matrices meet in the same
genuine signed polar differential. The interpolation is nonlinear in
these matrices: transport its lapse-square, spatial Gram and shift
together, without replacing the switch by a full-tensor convex mix. -/
theorem c30rTod5_the_actual_outer_blend_at_each_parameter_is_the_whole_nonlinear_cutoff_in_its_physical_signed_polar_differential
    {K I U Lab:Type*}[TopologicalSpace K]{d:K→ℝ}{S:Set ℝ}
    {C:ActualPhysicalDoubleChartCover d I SpaceModel}
    (F:C30RTod5PhysicalRawAndModelSource C S U Lab)
    (s:ℝ)(hs:s∈S)(i:U)(l:Lab)(kind:F.kind i=.switch l)(x:ActualFillingDouble d)
    (G₀ M₀:Matrix Ix4 Ix4 ℝ)(J:Matrix Ix3 Ix3 ℝ)(gp:G₀.det<0)(gt:(G₀⁻¹) 0 0<0)
    (mp:IsUnit M₀.det)(mt:(M₀⁻¹) 0 0<0):
    let Z:=F.signedPhysicalSeed.wholeGenuineFamily
    let y:=(C.chart (F.home i)) x
    let E:=actualFillingStationaryBlock J
    x∈F.room i →
    F.G i s y=E.transpose*G₀*E →
    F.M i s y=E.transpose*M₀*E →
    Z.actualTensor s (F.home i) y=
      E.transpose*c30rTod5GenuineNativeTemporalCutoff G₀ M₀ (F.cut i y)*E:=by
  intro Z y E xs raw cap
  have hr:(F.kind i).hasRaw:=by rw [kind];trivial
  have neg:(F.G i s y).det<0:=(F.rawFrame i hr s hs x xs).1
  have Ej:IsUnit E.det:=isUnit_iff_ne_zero.mpr (by
    intro nope
    apply ne_of_lt neg
    rw [raw,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,nope,zero_mul,mul_zero])
  have f:=EMClassification.C30RSeatEnds.the_full_nonlinear_ADM_cutoff_of_the_actual_two_physical_rim_tensors_is_exactly_the_cutoff_in_the_same_scaled_foliated_chart
    G₀ M₀ E 1 (F.cut i y) one_ne_zero (isUnit_iff_ne_zero.mpr (ne_of_lt gp)) mp Ej gt mt rfl (fun _=>rfl)
  have orig:=F.actual_physical_filling_reads_its_written_home s hs i x xs
  change Z.actualTensor s (F.home i) y=F.tensor i s y at orig
  rw [orig]
  unfold C30RTod5PhysicalRawAndModelSource.tensor
  rw [kind,raw,cap,f]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_outer_blend_at_each_parameter_is_the_whole_nonlinear_cutoff_in_its_physical_signed_polar_differential
