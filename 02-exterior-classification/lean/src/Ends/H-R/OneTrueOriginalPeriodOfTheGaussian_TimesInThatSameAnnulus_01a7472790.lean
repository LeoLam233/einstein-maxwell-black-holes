import C30RSeatEndsTheTwelveGenuineGaussianLimitPricesControlEveryOriginalMetricAndFaradayTensorComponentOnCompactRescaledRoomsInEveryDifferentialOrderR6
import TOD2_CORNER_GNC_ACTUAL_PERIODIC_RADIAL_PRICES_ALL_TIMES_R2
open Set Filter Function Topology Matrix
open scoped Topology ContDiff BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification WedgeEdge Tod4 Tod3.StationaryRicci Tod3.StationaryPrimitive Tod3.ChartCovariance
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
theorem an_actual_Gaussian_dilation_turns_one_scaled_time_period_into_the_exact_old_material_period
 (ε T:ℝ)(ep:ε≠0)(z:E):actualNHDilation ε (z+(ε*T) • eAxis 0)=actualNHDilation ε z+T • eAxis 0:=by
 let L:=gncActualFourQuadrantBoostCL ε⁻¹
 have eq(z:E):actualNHDilation ε z=L z:=(gnc_actual_four_quadrant_boost_is_same_linear_map _ z).symm
 have e:L (eAxis 0)=ε⁻¹ • eAxis 0:=by simp [L,gncActualFourQuadrantBoostCL,axisRead,eAxis]
 rw [eq,eq,map_add,map_smul,e,smul_smul,show ε*T*ε⁻¹=T by field_simp]
/-- Every rescaled time-period is εT. Reducing the *actual differentiated*
coefficient on this actual period proves the same O(ε) on the whole old
real clock from the compact slab [0,T], without a uniform high-time
cutoff hypothesis. -/
theorem all_native_jet_errors_of_the_same_periodic_original_material_tensor_are_linear_uniformly_over_all_true_gaussian_times_of_its_actual_spatial_annulus
 (g h:Cov2)(T:ℝ)(tp:0<T)(U S:Set E)(uo:IsOpen U)(su:S⊆U)
 (Tu:∀z∈U,∀s:ℝ,z+s • eAxis 0∈U)(Ts:∀z∈S,∀s:ℝ,z+s • eAxis 0∈S)
 (kc:IsCompact {z∈S|axisRead 0 z∈Icc (0:ℝ) T})
 (per:∀ε∈Ioo (0:ℝ) 1,∀z∈U,g (actualNHDilation ε z+T • eAxis 0)=g (actualNHDilation ε z))
 (fix:∀z∈U,∀s:ℝ,h (z+s • eAxis 0)=h z)
 (price:∀K:Set E,IsCompact K→K⊆U→∀i j:Ix4,GenuineCompactMaterialJetLimit U K (fun ε z=>actualCoordinatePull (actualNHDilation ε) g z i j) (fun z=>h z i j)):
 ∀i j:Ix4,GenuineCompactMaterialJetLimit U S (fun ε z=>actualCoordinatePull (actualNHDilation ε) g z i j) (fun z=>h z i j):=by
 intro i j
 let K:={z∈S|axisRead 0 z∈Icc (0:ℝ) T}
 have pre:=price K kc (fun z hz=>su hz.1) i j
 refine ⟨pre.smooth,pre.limit,?_⟩
 intro I
 obtain ⟨B,b,bd⟩:=pre.rate I
 refine ⟨B,b,?_⟩
 intro ε ep z Z
 let f:=fun y:E=>actualCoordinatePull (actualNHDilation ε) g y i j-h y i j
 have reg:ContDiffOn ℝ ∞ f U:=(pre.smooth ε ep).sub pre.limit
 have fp(q:E)(Q:q∈U):f (q+(ε*T) • eAxis 0)=f q:=by
  dsimp only [f]
  rw [fix q Q,actualNH_same_native_dilation_covariant_two_slots,actualNH_same_native_dilation_covariant_two_slots,
    an_actual_Gaussian_dilation_turns_one_scaled_time_period_into_the_exact_old_material_period ε T ep.1.ne',per ε ep q Q]
 have dp:∀q∈U,gncActualOrdinaryWord I f (q+(ε*T) • eAxis 0)=gncActualOrdinaryWord I f q:=
   (gnc_actual_same_period_carries_all_ordinary_words U uo f reg (ε*T) (fun z h=>Tu z h _) fp I).2
 obtain ⟨q,Q,tm,_,val⟩:=gnc_actual_same_period_fundamental_representative S (gncActualOrdinaryWord I f) (ε*T) (mul_pos ep.1 tp) Ts (fun q Q=>dp q (su Q)) z Z
 have qt:axisRead 0 q≤T:=tm.2.trans ((mul_le_mul_of_nonneg_right ep.2.le tp.le).trans_eq (one_mul _))
 change |gncActualOrdinaryWord I f z|≤_
 rw [←val]
 exact bd ε ep q ⟨Q,tm.1,qt⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.all_native_jet_errors_of_the_same_periodic_original_material_tensor_are_linear_uniformly_over_all_true_gaussian_times_of_its_actual_spatial_annulus
