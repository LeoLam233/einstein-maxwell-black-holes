import C30RSeatEndsTheSameClosedParameterFamilyOfActualPositiveWedgeBoostsPaysOneAllOrderQuadraticAndLinearCoframeBudgetOnEachCompactMaterialCorner
import C30RSeatEndsTheSameCanonicalErnstMetricAndBothOfItsStationaryCovectorSlotsArePreservedByEveryOriginalFlowTimeOnTheActualExteriorBeforeAnyEndOrClockIsChosen
import C30RSeatEndsTheSameSignedStationaryGeneratorOnEachPhysicalDoubleNormalPatchRetainsBothExplicitOldBoostLegsAndItsOwnOriginalSmoothAngularVelocityR2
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

theorem the_same_actual_original_stationary_return_and_true_signed_deformed_tensor_pay_the_even_quadratic_and_odd_linear_prices_at_every_order_uniformly_in_the_whole_original_sharp_parameter
 (H:ClassificationInput (M:=M) (S:=S))(Qe:ActualNormalizedErnstPotentials H)
 (Y:Ω×C→M)(κ η T a:ℝ)(ep:0<η)(gt:1<a)
 (ret:∀p∈truePositiveNormalSquare η,(a*p.1,p.2/a)∈truePositiveNormalSquare η→∀m,
    H.flow.eval T (Y (p,m))=Y ((a*p.1,p.2/a),m))
 (i:C)(A:OriginalCountedPhysicalRindlerPatch H Y κ i)
 (O:Opens E)(oa:(O:Set E)⊆A.O)(g:ℝ→Cov2)
 (smooth:∀s∈Icc (0:ℝ) 1,∀x∈O,∀k l:Ix4,ContDiffAt ℝ ∞ (fun p:ℝ×E=>g p.1 p.2 k l) (s,x))
 (physical:∀s∈Icc (0:ℝ) 1,∀x∈O,0<x 0→0<x 1→g s x=restMassActualNativeSpacetimeTensorPull A.X (c30rGlobalSharpTensor Qe s) x)
 (K:Set E)(kc:IsCompact K)(sub:K⊆O)(axis:∀x∈K,x 0=0 ∧ x 1=0):
 ∃w>0,(∀x∈K,∀r∈Icc (0:ℝ) w,x+r • (eAxis 0+eAxis 1)∈O) ∧
 ∀I:List Ix4,∀k l:Ix4,
 let m:ℝ:=((actualFaceBoostExponent k+actualFaceBoostExponent l:ℤ):ℝ)
 let u:=fun (s:ℝ)=>originalMixedPhysicalCoframeWord κ m I (fun z=>g s z k l)
 ∃B≥0,∀s∈Icc (0:ℝ) 1,∀y∈K,∀r∈Icc (0:ℝ) w,let z:=y+r • (eAxis 0+eAxis 1)
 (actualGraphFaceMetricSign k*actualGraphFaceMetricSign l=1→|u s z-u s y|≤B*r^2) ∧
 (actualGraphFaceMetricSign k*actualGraphFaceMetricSign l≠1→|u s z|≤B*r):=by
 let B:=gncActualFourQuadrantBoostCL a
 let α:E→L[ℝ]Ω:=(axisRead 0).prod (axisRead 1)
 let angle:=fun z:E=>A.θ.symm (z 2,z 3)
 have coords(z:E):B z 0=a*z 0 ∧ B z 1=z 1/a ∧ B z 2=z 2 ∧ B z 3=z 3:=by
   rw [show B z=gncActualFourQuadrantBoost a z from gnc_actual_four_quadrant_boost_is_same_linear_map a z]
   exact gnc_actual_four_quadrant_boost_reads_all_coordinates a z
 have ap:0<a:=lt_trans zero_lt_one gt
 let V:Set E:=(O:Set E)∩B ⁻¹'(O:Set E) ∩ ((α ⁻¹'(Iio η ×ˢ Iio η))∩((α∘B) ⁻¹'(Iio η×ˢIio η)))
 have vo:IsOpen V:=(O.isOpen.inter (O.isOpen.preimage B.continuous)).inter (((isOpen_Iio.prod isOpen_Iio).preimage α.continuous).inter
    ((isOpen_Iio.prod isOpen_Iio).preimage (α.continuous.comp B.continuous)))
 have ax(y:E)(hy:y∈K):0≤y 0 ∧ 0≤y 1 ∧ B y=y:=by
   obtain ⟨a0,a1⟩:=axis y hy
   exact ⟨ge_of_eq a0,ge_of_eq a1,(gnc_actual_four_quadrant_boost_is_same_linear_map a y).trans (gnc_actual_four_quadrant_boost_fixes_whole_label_axis a y a0 a1)⟩
 have vk:K⊆V:=by
   intro y ky
   have en:α y∈Iio η×ˢIio η:=by change y 0<η ∧ y 1<η;rw [(axis y ky).1,(axis y ky).2];exact ⟨ep,ep⟩
   have fix:= (ax y ky).2.2
   exact ⟨⟨sub ky,show B y∈O by rw [fix];exact sub ky⟩,en,show α (B y)∈Iio η×ˢIio η by rw [fix];exact en⟩
 let Vpos:=V∩{z:E|0<z 0 ∧ 0<z 1}
 have po:IsOpen Vpos:=vo.inter ((isOpen_lt continuous_const (axisRead 0).continuous).inter (isOpen_lt continuous_const (axisRead 1).continuous))
 have step(z:E)(hz:z∈Vpos):A.X (B z)=H.flow.eval T (A.X z):=by
   obtain ⟨n0,n1,n2,n3⟩:=coords z
   have b0:0<B z 0:=by rw [n0];exact mul_pos ap hz.2.1
   have b1:0<B z 1:=by rw [n1];exact div_pos hz.2.2 ap
   have zsq:α z∈truePositiveNormalSquare η:=⟨⟨hz.2.1,hz.1.2.1.1⟩,⟨hz.2.2,hz.1.2.1.2⟩⟩
   have bsq:(a*z 0,z 1/a)∈truePositiveNormalSquare η:=⟨⟨mul_pos ap hz.2.1,by rw [←n0];exact hz.1.2.2.1⟩,⟨div_pos hz.2.2 ap,by rw [←n1];exact hz.1.2.2.2⟩⟩
   have r₁: A.X z=Y (α z,angle z):=(A.positive_room z (oa hz.1.1.1) hz.2.1 hz.2.2).2.2.1
   have r₂: A.X (B z)=Y ((B z 0,B z 1),A.θ.symm (B z 2,B z 3)) :=(A.positive_room (B z) (oa hz.1.1.2) b0 b1).2.2.1
   rw [r₁,r₂,n0,n1,n2,n3]
   exact (ret (α z) zsq bsq (angle z)).symm
 have inv(s:ℝ)(st:s∈Icc (0:ℝ) 1)(y:E)(hy:y∈K)(k l:Ix4):∀ᶠ z in 𝓝 y,0<z 0→0<z 1→
    g s z k l=actualFaceBoostScalar a k*actualFaceBoostScalar a l*g s (B z) k l:=by
   filter_upwards [vo.mem_nhds (vk hy)] with z hz
   intro z0 z1
   have h:z∈Vpos:=⟨hz,z0,z1⟩
   have eq:(A.X∘B)=ᶠ[𝓝 z](H.flow.eval T)∘A.X:=(po.eventually_mem h).mono (fun w hw=>step w hw)
   obtain ⟨c0,c1,_,_⟩:=coords z
   have b0:0<B z 0:=by rw [c0];exact mul_pos ap z0
   have b1:0<B z 1:=by rw [c1];exact div_pos z1 ap
   have start:=A.positive_room z (oa hz.1.1) z0 z1
   have finish:=A.positive_room (B z) (oa hz.1.2) b0 b1
   have tr:=the_positive_half_of_the_same_signed_deformed_material_tensor_is_equivariant_under_its_actual_original_stationary_germ_on_every_tangent_pair Qe s T A.X B z finish.1.1 start.1.1 B.contDiff.contDiffAt start.2.1 eq (eAxis k) (eAxis l)
   rw [B.fderiv,sharpBoostAxes,sharpBoostAxes] at tr
   simp only [map_smul,_root_.smul_apply,smul_eq_mul,chartB_axes] at tr
   rw [physical s st z hz.1.1 z0 z1,physical s st (B z) hz.1.2 b0 b1]
   rw [←tr];ring
 obtain ⟨d,dp,dsub⟩:=kc.exists_cthickening_subset_open O.isOpen sub
 let v:=eAxis 0+eAxis 1
 let w:=d/(‖v‖+1)
 have den:0<‖v‖+1:=by positivity
 have wp:0<w:=div_pos dp den
 have stay(y:E)(hy:y∈K)(r:ℝ)(hr:r∈Icc 0 w):y+r • v∈O:=by
   apply dsub
   apply Metric.mem_cthickening_of_dist_le (y+r • v) y d K hy
   rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr.1]
   calc r*‖v‖≤r*(‖v‖+1):=mul_le_mul_of_nonneg_left (by linarith) hr.1
        _≤d:=(le_div_iff₀ den).mp hr.2
 exact ⟨w,wp,stay,one_compact_parameter_interval_of_the_genuine_signed_physical_tensors_with_the_actual_return_has_one_uniform_native_quadratic_even_and_linear_odd_coframe_jet_bound κ a gt O K kc w wp g smooth ax stay inv⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_actual_original_stationary_return_and_true_signed_deformed_tensor_pay_the_even_quadratic_and_odd_linear_prices_at_every_order_uniformly_in_the_whole_original_sharp_parameter
