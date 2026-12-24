import C30RSeatEndsTheSameClosedParameterFamilyOfActualPositiveWedgeBoostsPaysOneAllOrderQuadraticAndLinearCoframeBudgetOnEachCompactMaterialCorner
import C30RSeatEndsTheSameCanonicalErnstMetricAndBothOfItsStationaryCovectorSlotsArePreservedByEveryOriginalFlowTimeOnTheActualExteriorBeforeAnyEndOrClockIsChosen
import Mathlib.Topology.MetricSpace.Thickening
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic
open TopologicalSpace Metric Tod3.ChartCovariance Tod3.StationaryTransform Tod3.StationaryRicci
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]


private theorem sharpBoostAxes (a:ℝ)(j:Ix4):gncActualFourQuadrantBoostCL a (eAxis j)=actualFaceBoostScalar a j • eAxis j:=by
 have h:=gnc_actual_four_quadrant_boost_true_derivative_normal_eigenvalues a 0
 rw [(gnc_actual_four_quadrant_boost_has_true_fderiv a 0).fderiv] at h
 fin_cases j
 · simpa [actualFaceBoostScalar,actualFaceBoostExponent] using h.1
 · simpa [actualFaceBoostScalar,actualFaceBoostExponent] using h.2.1
 · simpa [actualFaceBoostScalar,actualFaceBoostExponent] using h.2.2.1
 · simpa [actualFaceBoostScalar,actualFaceBoostExponent] using h.2.2.2

theorem the_same_true_stationary_Ernst_metric_has_its_actual_discrete_normal_weights_on_all_closed_quadrant_points_of_its_signed_material_room
 (H:ClassificationInput (M:=M) (S:=S))(Q:ActualNormalizedErnstPotentials H)(s t a:ℝ)(gt:1<a)
 (X:E→M)(O:Opens E)(g:Cov2)
 (smooth:∀k l:Ix4,ContDiffOn ℝ ∞ (fun z=>g z k l) O)
 (regular:∀z∈O,0<z 0→0<z 1→ContMDiffAt STModel STModel ∞ X z ∧ X z∈H.outside)
 (real:∀z∈O,0<z 0→0<z 1→g z=restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Q s) z)
 (motion:∀z∈O,gncActualFourQuadrantBoostCL a z∈O→0<z 0→0<z 1→X (gncActualFourQuadrantBoostCL a z)=H.flow.eval t (X z))
 (x:E)(hx:x∈O)(fx:gncActualFourQuadrantBoostCL a x∈O)(hx₀:0≤x 0)(hx₁:0≤x 1)(k l:Ix4):
 g x k l=actualFaceBoostScalar a k*actualFaceBoostScalar a l*g (gncActualFourQuadrantBoostCL a x) k l:=by
 let B:=gncActualFourQuadrantBoostCL a
 let U:Set E:=(O:Set E)∩B ⁻¹'(O:Set E)
 let V:Set E:=U∩{z:E|0<z 0 ∧ 0<z 1}
 have uo:IsOpen U:=O.isOpen.inter (O.isOpen.preimage B.continuous)
 have vo:IsOpen V:=uo.inter ((isOpen_lt continuous_const (axisRead 0).continuous).inter (isOpen_lt continuous_const (axisRead 1).continuous))
 have render(z:E)(hz:z∈V):g z k l=actualFaceBoostScalar a k*actualFaceBoostScalar a l*g (B z) k l:=by
   have eq:(X∘B)=ᶠ[𝓝 z](H.flow.eval t)∘X:=(vo.eventually_mem hz).mono (fun w hw=>motion w hw.1.1 hw.1.2 hw.2.1 hw.2.2)
   have c:B z=gncActualFourQuadrantBoost a z:=gnc_actual_four_quadrant_boost_is_same_linear_map a z
   have coords:B z 0=a*z 0 ∧ B z 1=z 1/a ∧ B z 2=z 2 ∧ B z 3=z 3:=by
     rw [c];exact gnc_actual_four_quadrant_boost_reads_all_coordinates a z
   obtain ⟨ca,cb,_,_⟩:=coords
   have pa:0<B z 0:=by rw [ca];exact mul_pos (zero_lt_one.trans gt) hz.2.1
   have pb:0<B z 1:=by rw [cb];exact div_pos hz.2.2 (zero_lt_one.trans gt)
   have rz:=regular z hz.1.1 hz.2.1 hz.2.2
   have rb:=regular _ hz.1.2 pa pb
   have tr:=the_positive_half_of_the_same_signed_deformed_material_tensor_is_equivariant_under_its_actual_original_stationary_germ_on_every_tangent_pair Q s t X B z rb.1 rz.1 B.contDiff.contDiffAt rz.2 eq (eAxis k) (eAxis l)
   rw [B.fderiv,sharpBoostAxes,sharpBoostAxes] at tr
   simp only [map_smul,_root_.smul_apply,smul_eq_mul,chartB_axes] at tr
   rw [real z hz.1.1 hz.2.1 hz.2.2,real (B z) hz.1.2 pa pb]
   rw [←tr];ring
 have xv:x∈closure V:=the_two_positive_normal_coordinates_are_dense_in_the_genuine_closed_quadrant_of_each_open_room U uo x ⟨hx,fx⟩ hx₀ hx₁
 letI:(𝓝[V] x).NeBot:=mem_closure_iff_nhdsWithin_neBot.mp xv
 let f:=fun z:E=>g z k l
 let c:=actualFaceBoostScalar a k*actualFaceBoostScalar a l
 have q0:ContinuousAt f x:=(smooth k l).continuousOn.continuousAt (O.isOpen.mem_nhds hx)
 have q1:ContinuousAt f (B x):=(smooth k l).continuousOn.continuousAt (O.isOpen.mem_nhds fx)
 have mem:∀ᶠ z in 𝓝[V] x,z∈V:=self_mem_nhdsWithin
 exact tendsto_nhds_unique_of_eventuallyEq q0.continuousWithinAt (((q1.comp B.continuous.continuousAt).const_mul c).continuousWithinAt) (mem.mono render)

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_true_stationary_Ernst_metric_has_its_actual_discrete_normal_weights_on_all_closed_quadrant_points_of_its_signed_material_room
