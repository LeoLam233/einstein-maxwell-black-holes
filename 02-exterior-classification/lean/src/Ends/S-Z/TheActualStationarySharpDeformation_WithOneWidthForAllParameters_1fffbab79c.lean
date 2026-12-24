import C30RSeatEndsAllMaterialRindlerRatiosIncludingTheLiteralOrdinaryTimeZeroShareTheSameUniformQuadraticAndLinearSharpMetricWordEstimatesOnTheActualClosedParameterInterval
import C30RSeatEndsTheActualStationaryErnstMetricOnTheTruePositiveWedgeDeterminesItsDiscreteNormalBoostOnBothClosedHalfAxesWithoutEmbeddingTheAxisInSpacetimeR2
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


theorem the_genuine_positive_stationary_wedge_and_jointly_smooth_deformation_give_one_fixed_normal_ratio_its_own_all_parameter_all_order_rindler_prices
 (H:ClassificationInput (M:=M) (S:=S))(Qe:ActualNormalizedErnstPotentials H)
 (X:E→M)(κ T a μ ν:ℝ)(gt:1<a)(O:Opens E)
 (regular:∀z∈O,0<z 0→0<z 1→ContMDiffAt STModel STModel ∞ X z ∧ X z∈H.outside)
 (ret:∀z∈O,gncActualFourQuadrantBoostCL a z∈O→0<z 0→0<z 1→X (gncActualFourQuadrantBoostCL a z)=H.flow.eval T (X z))
 (g:ℝ→Cov2)
 (smooth:∀s∈Icc (0:ℝ) 1,∀x∈O,∀k l:Ix4,ContDiffAt ℝ ∞ (fun p:ℝ×E=>g p.1 p.2 k l) (s,x))
 (physical:∀s∈Icc (0:ℝ) 1,∀x∈O,0<x 0→0<x 1→g s x=restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s) x)
 (K:Set E)(kc:IsCompact K)(sub:K⊆O)(axis:∀x∈K,x 0=0 ∧ x 1=0):
 ∃w>0,(∀x∈K,∀r∈Icc (0:ℝ) w,x+r • (μ • eAxis 0+ν • eAxis 1)∈O) ∧
 ∀I:List Ix4,∀k l:Ix4,
 let m:ℝ:=((actualFaceBoostExponent k+actualFaceBoostExponent l:ℤ):ℝ)
 let u:=fun (s:ℝ)=>originalMixedPhysicalCoframeWord κ m I (fun z=>g s z k l)
 ∃B≥0,∀s∈Icc (0:ℝ) 1,∀y∈K,∀r∈Icc (0:ℝ) w,let z:=y+r • (μ • eAxis 0+ν • eAxis 1)
 (actualGraphFaceMetricSign k*actualGraphFaceMetricSign l=1→|u s z-u s y|≤B*r^2) ∧
 (actualGraphFaceMetricSign k*actualGraphFaceMetricSign l≠1→|u s z|≤B*r):=by
 let B:=gncActualFourQuadrantBoostCL a
 have ax(y:E)(hy:y∈K):0≤y 0 ∧ 0≤y 1 ∧ B y=y:=by
   obtain ⟨p,q⟩:=axis y hy
   exact ⟨p.ge,q.ge,(gnc_actual_four_quadrant_boost_is_same_linear_map a y).trans (gnc_actual_four_quadrant_boost_fixes_whole_label_axis a y p q)⟩
 have inv(s:ℝ)(hs:s∈Icc (0:ℝ) 1)(y:E)(hy:y∈K)(j k:Ix4):∀ᶠ z in 𝓝 y,0<z 0→0<z 1→
    g s z j k=actualFaceBoostScalar a j*actualFaceBoostScalar a k*g s (B z) j k:=by
   have fy:B y∈O:=(ax y hy).2.2.symm ▸ sub hy
   have live:B ⁻¹' (O:Set E)∈𝓝 y:=(O.isOpen.preimage B.continuous).mem_nhds fy
   filter_upwards [O.isOpen.mem_nhds (sub hy),live] with z hz hz'
   intro zp zq
   exact the_same_true_stationary_Ernst_metric_has_its_actual_discrete_normal_weights_on_all_closed_quadrant_points_of_its_signed_material_room H Qe s T a gt X O (g s)
      (fun k l z hz=>((smooth s hs z hz k l).comp z (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt) regular (physical s hs) ret z hz hz' zp.le zq.le j k
 obtain ⟨d,dp,dsub⟩:=kc.exists_cthickening_subset_open O.isOpen sub
 let v:=μ • eAxis 0+ν • eAxis 1
 let w:=d/(‖v‖+1)
 have den:0<‖v‖+1:=by positivity
 have wp:0<w:=div_pos dp den
 have stay(y:E)(hy:y∈K)(r:ℝ)(hr:r∈Icc 0 w):y+r • v∈O:=by
   apply dsub
   apply Metric.mem_cthickening_of_dist_le (y+r • v) y d K hy
   rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr.1]
   calc r*‖v‖≤r*(‖v‖+1):=mul_le_mul_of_nonneg_left (by linarith) hr.1
        _≤d:=(le_div_iff₀ den).mp hr.2
 exact ⟨w,wp,stay,the_same_genuine_signed_Rindler_metric_controls_all_even_and_odd_coframe_jets_along_any_fixed_material_ratio_of_its_two_original_normal_axes κ a μ ν gt O K kc w wp g smooth ax stay inv⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_genuine_positive_stationary_wedge_and_jointly_smooth_deformation_give_one_fixed_normal_ratio_its_own_all_parameter_all_order_rindler_prices
