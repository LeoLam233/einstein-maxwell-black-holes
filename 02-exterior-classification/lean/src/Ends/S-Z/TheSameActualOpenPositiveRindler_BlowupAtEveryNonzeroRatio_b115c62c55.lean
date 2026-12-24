import C30RSeatEndsTheActualPositiveRindlerWedgeWriterAndItsCanonicallyWeightedMovingAxisCapHaveOneUniformLinearMetricAndDerivativeErrorAfterTheirLiteralNonlinearStationarySwitchR2
namespace EMClassification.C30RSeatEnds
open Set Function Filter Metric Matrix ClassificationInput Tod4 Tod3.ChartCovariance Tod3.RestHarmonic Tod3.StationaryTransform
open scoped Topology Manifold ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "A4" => (Matrix Ix4 Ix4 ℝ)

variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]
 {H:ClassificationInput (M:=M) (S:=S)}


/-- Read smoothness on the actual positive wedge from its own signed axis
extension, and symmetry from the canonical tensor at the very same event.
This applies before a double cut is selected, on both mixed and ordinary
positive-gravity receivers. -/
theorem each_true_canonical_rindler_metric_read_in_its_nonzero_angular_and_normal_ratio_chart_is_a_symmetric_smooth_field_on_its_original_positive_neighborhood
 (X:E→M)(Q:ActualNormalizedErnstPotentials H)(g:ℝ→Cov2)(O:Set E)(op:IsOpen O)
 (gs:∀s∈Icc (0:ℝ) 1,∀z∈O,∀k l:Ix4,ContDiffAt ℝ ∞ (fun u:ℝ×E=>g u.1 u.2 k l) (s,z))
 (read:∀s∈Icc (0:ℝ) 1,∀z∈O,0<z 0→0<z 1→g s z=restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Q s) z)
 (s ε:ℝ)(c z:E)(ψ:E→E)(ps:ContDiff ℝ ∞ ψ)(hs:s∈Icc (0:ℝ) 1)(ep:ε≠0):
 let f:=fun w:E=>c+ε • ψ w
 let raw:=actualRindlerShrunkFourTensor X Q s ε c ψ
 f z∈O→0<f z 0→0<f z 1→ContDiffAt ℝ ∞ raw z ∧ (raw z).transpose=raw z:=by
 intro f raw ho ha hb
 let ff:=fun w:E=>originalRindlerPhysicalAngularZoom g ψ ψ (ε,(s,c),w)
 have df:ContDiff ℝ ∞ f:=(contDiff_const (c:=c)).add ((contDiff_const (c:=ε)).smul ps)
 have fg(i j:Ix4):ContDiffAt ℝ ∞ (fun w:E=>g s (f w) i j) z:=
    (gs _ hs _ ho i j).comp (f:=fun w:E=>(s,f w)) z (contDiff_const.prodMk df).contDiffAt
 have jac(i j:Ix4):ContDiffAt ℝ ∞ (fun w:E=>normalizedRindlerShapeJacobian ψ w i j) z:=by
    have jd:ContDiffAt ℝ ∞ (fun w:E=>fderiv ℝ ψ w (eAxis j)) z:=(ps.contDiffAt.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
    exact (axisRead i).contDiff.contDiffAt.comp z jd
 have sm:ContDiffAt ℝ ∞ ff z:=by
    refine contDiffAt_pi.mpr (fun i=>contDiffAt_pi.mpr (fun j=>?_))
    change ContDiffAt ℝ ∞ (fun w:E=>∑k:Ix4,(∑l:Ix4,normalizedRindlerShapeJacobian ψ w l i*g s (f w) l k)*normalizedRindlerShapeJacobian ψ w k j) z
    exact ContDiffAt.sum (fun k _=>(ContDiffAt.sum (fun l _=>(jac l i).mul (fg l k))).mul (jac k j))
 have fc:=df.continuous
 have pa:Continuous (fun w:E=>(f w) 0):=(axisRead 0).continuous.comp fc
 have pb:Continuous (fun w:E=>(f w) 1):=(axisRead 1).continuous.comp fc
 have tg:raw=ᶠ[𝓝 z]ff:=by
   filter_upwards [fc.continuousAt.preimage_mem_nhds (op.mem_nhds ho),pa.continuousAt.preimage_mem_nhds (Ioi_mem_nhds ha),pb.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hb)] with w hw ap bp
   change (ε⁻¹^2) • ((normalizedRindlerShapeJacobian f w).transpose*restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Q s) (f w)*normalizedRindlerShapeJacobian f w)=_
   rw [←read s hs _ hw ap bp]
   exact the_original_two_normal_writer_after_angular_blowup_has_exactly_the_rescaled_signed_metric_with_both_derivative_columns_and_no_remaining_inverse_radius (g s) ψ c w ε ep (ps.contDiffAt.differentiableAt (by simp))
 have sy:(g s (f z)).transpose=g s (f z):=by
   rw [read s hs _ ho ha hb]
   ext k l
   let v:=fun t:Ix4=>mfderiv STModel STModel X (f z) (eAxis t)
   change c30rGlobalSharpTensor Q s (X (f z)) (v l) (v k)=c30rGlobalSharpTensor Q s (X (f z)) (v k) (v l)
   rw [c30rGlobalSharpEval,c30rGlobalSharpEval,actualMetric_symmetry H.g H.lorentz _ (v l) (v k)];ring
 refine ⟨sm.congr_of_eventuallyEq tg,?_⟩
 rw [tg.self_of_nhds]
 let D:=normalizedRindlerShapeJacobian ψ z
 change (D.transpose*g s (f z)*D).transpose=D.transpose*g s (f z)*D
 simp only [Matrix.transpose_mul,Matrix.transpose_transpose,sy,Matrix.mul_assoc]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.each_true_canonical_rindler_metric_read_in_its_nonzero_angular_and_normal_ratio_chart_is_a_symmetric_smooth_field_on_its_original_positive_neighborhood
