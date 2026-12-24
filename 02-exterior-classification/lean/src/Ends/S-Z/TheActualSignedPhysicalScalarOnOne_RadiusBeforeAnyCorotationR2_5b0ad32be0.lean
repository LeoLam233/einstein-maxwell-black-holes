import C30RSeatEndsEveryFiniteRatioWindowInTheActualChargedExtremeEndHasItsUniformAllTimeLinearMetricAndFaradayJetLimitWithRespectToThePhysicalSmallRadiusInItsOwnReferenceRoomR2
import C30RSeatEndsTheActualThreeADMPotentialsHaveOneStationarySheetTraceInvariantUnderBothTheTrueStationaryMotionAndItsPhysicalCorotatingChargedDriftOnTheVerySameZeroGravityEnd
open Set Filter Function Topology Matrix
open scoped Topology ContDiff BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod3.RestHarmonic WedgeEdge Tod4 Tod3.StationaryRicci Tod3.StationaryPrimitive Tod3.ChartCovariance
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel

private theorem scalarNHDilate (δ:ℝ): (fun x:E=>gncActualFourQuadrantBoostCL δ⁻¹ x)=actualNHDilation δ:=
 funext (gnc_actual_four_quadrant_boost_is_same_linear_map _)
private theorem scalarNHDilateComp (a b:ℝ)(z:E):
 actualNHDilation (a*b) z=actualNHDilation a (actualNHDilation b z):=by
 obtain ⟨t,r,v,w⟩:=actualNH_same_native_dilation_axis_reads (a*b) z
 obtain ⟨t',r',v',w'⟩:=actualNH_same_native_dilation_axis_reads a (actualNHDilation b z)
 obtain ⟨t₀,r₀,v₀,w₀⟩:=actualNH_same_native_dilation_axis_reads b z
 apply PiLp.ext
 intro i;fin_cases i
 · exact t.trans (show (a*b)⁻¹*axisRead 0 z=axisRead 0 (actualNHDilation a (actualNHDilation b z)) by rw [t',t₀,_root_.mul_inv_rev];ring)
 · exact r.trans (show (a*b)*axisRead 1 z=axisRead 1 (actualNHDilation a (actualNHDilation b z)) by rw [r',r₀];ring)
 · exact v.trans (v'.trans v₀).symm
 · exact w.trans (w'.trans w₀).symm

theorem the_entire_genuine_gaussian_time_line_on_any_finite_radial_ratio_interval_keeps_the_all_order_linear_price_of_the_same_actual_scalar_and_its_zero_time_zero_radius_limit
 (O:Set (ℝ×ℝ))(oo:IsOpen O)(d:ℝ)(dp:0<d)(f:E→ℝ)(fs:ContDiffOn ℝ ∞ f (chargedGaussianAngleProjection ⁻¹' O))
 (raw:ActualTrueNearHorizonWordPrice (originalChargedGaussianWrittenRoom d O) f)(B:ℝ)(bp:0<B):
 ∃η>0,GenuineSmallRadiusNativeJetLimit η (originalChargedGaussianWrittenRoom B O) (originalChargedGaussianWrittenRoom B O)
   (fun ε=>f ∘ actualNHDilation ε) (f ∘ actualNHReferenceRadialScaleCL 0):=by
 let U:=originalChargedGaussianWrittenRoom B O
 let V:=originalChargedGaussianWrittenRoom d O
 let L₀:=actualNHReferenceRadialScaleCL 0
 have vo:IsOpen V:=(isOpen_Ioo.prod (isOpen_univ.prod oo)).preimage actualSingleNullCollarRead.continuous
 have uo:IsOpen U:=(isOpen_Ioo.prod (isOpen_univ.prod oo)).preimage actualSingleNullCollarRead.continuous
 have ang(t:ℝ)(z:E):chargedGaussianAngleProjection (actualNHDilation t z)=chargedGaussianAngleProjection z:=by
   obtain ⟨_,_,u,v⟩:=actualNH_same_native_dilation_axis_reads t z;exact Prod.ext u v
 have compL(z:E):L₀ z=chargedGaussianAngleInjection (chargedGaussianAngleProjection z):=by
   simp [L₀,actualNHReferenceRadialScaleCL,chargedGaussianAngleProjection,chargedGaussianAngleInjection]
 have ang₀(z:E):chargedGaussianAngleProjection (L₀ z)=chargedGaussianAngleProjection z:=by
   rw [compL];ext <;>simp [chargedGaussianAngleProjection,chargedGaussianAngleInjection,axisRead,eAxis]
 have ds(t:ℝ):ContDiff ℝ ∞ (actualNHDilation t):=(scalarNHDilate t) ▸ (gncActualFourQuadrantBoostCL t⁻¹).contDiff
 have dd(t:ℝ)(h:ℝ):ContDiffOn ℝ ∞ (f ∘ actualNHDilation t) (originalChargedGaussianWrittenRoom h O):=by
   apply fs.comp (ds t).contDiffOn;intro z hz;change chargedGaussianAngleProjection _∈O;rw [ang];exact hz.2.2
 have dd₀(h:ℝ):ContDiffOn ℝ ∞ (f ∘ L₀) (originalChargedGaussianWrittenRoom h O):=by
   apply fs.comp L₀.contDiff.contDiffOn;intro z hz;change chargedGaussianAngleProjection _∈O;rw [ang₀];exact hz.2.2
 have old:GenuineCompactMaterialJetLimit V V (fun t=>f ∘ actualNHDilation t) (f ∘ L₀):=
   genuineCompactMaterialJetLimit_of_its_original_normalized_word_price vo (Subset.rfl) _ _ (fun ε _=>dd ε d) (dd₀ d) raw
 let η:=d/(B+1)
 have divP:0<B+1:=by linarith
 have ep:0<η:=div_pos dp divP
 have small:η*B<d:=by calc
   η*B<η*(B+1):=mul_lt_mul_of_pos_left (by linarith) ep
   _=d:=div_mul_cancel₀ _ divP.ne'
 let L:=gncActualFourQuadrantBoostCL η⁻¹
 have eq(z:E):L z=actualNHDilation η z:=congrFun (scalarNHDilate η) z
 have maps:MapsTo L U V:=by
   intro z hz
   obtain ⟨_,rr,aa,bb⟩:=actualNH_same_native_dilation_axis_reads η z
   change axisRead 1 (L z)∈Ioo (-d) d ∧ axisRead 0 (L z)∈(univ:Set ℝ) ∧ chargedGaussianAngleProjection (L z)∈O
   rw [eq,rr,ang]
   refine ⟨abs_lt.mp ?_,mem_univ _,hz.2.2⟩
   rw [abs_mul,abs_of_pos ep]
   exact (mul_lt_mul_of_pos_left (abs_lt.mpr hz.1) ep).trans small
 have leg(i:Ix4):L (eAxis i)=actualNHDilationWeights η i • eAxis i:=by
   fin_cases i <;>simp [L,gncActualFourQuadrantBoostCL,actualNHDilationWeights,axisRead,eAxis]
 refine ⟨η,ep,fun ε _=>dd ε B,dd₀ B,?_⟩
 intro I
 obtain ⟨M,mp,price⟩:=old.rate I
 let c:ℝ:=(I.map (actualNHDilationWeights η)).prod
 refine ⟨|c| * M/η,div_nonneg (mul_nonneg (abs_nonneg _) mp) ep.le,?_⟩
 intro ε hε z hz
 let ξ:=ε/η
 have pos:ξ∈Ioo (0:ℝ) 1:=⟨div_pos hε.1 ep,(div_lt_one ep).mpr hε.2⟩
 let v:=fun w:E=>f (actualNHDilation ξ w)-f (L₀ w)
 have factor:(fun w:E=>f (actualNHDilation ε w)-f (L₀ w))=v ∘ L:=by
   funext w
   change _=f (actualNHDilation ξ (L w))-f (L₀ (L w))
   rw [eq,←scalarNHDilateComp,show ξ*η=ε from div_mul_cancel₀ _ ep.ne']
   rw [compL (actualNHDilation η w),ang,←compL]
 have vs:ContDiffOn ℝ ∞ v V:=(dd ξ d).sub (dd₀ d)
 have chain:=actualNH_genuine_axis_linear_scaling_controls_all_same_ordinary_gaussian_words L (actualNHDilationWeights η) leg v V U vo uo maps vs I hz
 change |gncActualOrdinaryWord I (fun w:E=>f (actualNHDilation ε w)-f (L₀ w)) z|≤_
 rw [factor,chain]
 change |c*gncActualOrdinaryWord I v (L z)|≤_
 rw [abs_mul]
 exact (mul_le_mul_of_nonneg_left (price ξ pos (L z) (maps hz)) (abs_nonneg c)).trans_eq (by dsimp only [ξ];ring)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_entire_genuine_gaussian_time_line_on_any_finite_radial_ratio_interval_keeps_the_all_order_linear_price_of_the_same_actual_scalar_and_its_zero_time_zero_radius_limit
