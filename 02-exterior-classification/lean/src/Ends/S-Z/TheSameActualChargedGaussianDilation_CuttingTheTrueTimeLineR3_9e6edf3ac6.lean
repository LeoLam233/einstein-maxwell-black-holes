import C30RSeatEndsTheTwelveGenuineGaussianLimitPricesControlEveryOriginalMetricAndFaradayTensorComponentOnCompactRescaledRoomsInEveryDifferentialOrderR6
import C30RSeatEndsTheVerySameEightGenuineLimitingGaussianReadingsGiveExactTimeTranslationAndAllPositiveDilationSymmetriesOfTheirFullMetricAndFaradayFormR2
open Set Filter Function Topology Matrix
open scoped Topology ContDiff BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification WedgeEdge Tod4 Tod3.StationaryRicci Tod3.StationaryPrimitive Tod3.ChartCovariance
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
private theorem nativeLinearDilationSmooth (δ:ℝ):ContDiff ℝ ∞ (actualNHDilation δ):=by
 have eq:(fun z=>gncActualFourQuadrantBoostCL δ⁻¹ z)=actualNHDilation δ:=funext (gnc_actual_four_quadrant_boost_is_same_linear_map _)
 rw [←eq];exact (gncActualFourQuadrantBoostCL δ⁻¹).contDiff

private theorem trueScaleOnOneNativeWord (δ:ℝ)(V:Set E)(vo:IsOpen V)(f:E→ℝ)(fs:ContDiffOn ℝ ∞ f V)(c:ℝ)(I:List Ix4):
 EqOn (gncActualOrdinaryWord I (fun z=>c*f (actualNHDilation δ z)))
  (fun z=> (c*(I.map (actualNHDilationWeights δ)).prod)*gncActualOrdinaryWord I f (actualNHDilation δ z)) (actualNHDilation δ ⁻¹' V):=by
 let D:=actualNHDilation δ
 let L:=gncActualFourQuadrantBoostCL δ⁻¹
 have du(z:E):HasFDerivAt D L z:=gnc_actual_four_quadrant_boost_has_true_fderiv δ⁻¹ z
 have os:IsOpen (D ⁻¹' V):=vo.preimage (nativeLinearDilationSmooth δ).continuous
 have leg(i:Ix4):L (eAxis i)=actualNHDilationWeights δ i • eAxis i:=by
   fin_cases i <;> simp [L,gncActualFourQuadrantBoostCL,axisRead,eAxis,actualNHDilationWeights]
 induction I with
 | nil=>intro z Z;simp [gncActualOrdinaryWord]
 | cons i I ih=>
   intro z Z
   let g:=gncActualOrdinaryWord I f
   let l:=c*(I.map (actualNHDilationWeights δ)).prod
   have df:DifferentiableAt ℝ g (D z):=((actualNH_native_word_is_smooth_on_the_same_open_room V vo f fs I).contDiffAt (vo.mem_nhds Z)).differentiableAt (by simp)
   have look:gncActualOrdinaryWord I (fun z=>c*f (D z))=ᶠ[𝓝 z](fun z=>l*g (D z)):= (os.eventually_mem Z).mono (fun w h=>ih h)
   have chain:HasFDerivAt (fun z=>l*g (D z)) (l • ((fderiv ℝ g (D z)).comp L)) z:=(df.hasFDerivAt.comp z (du z)).const_mul l
   change fderiv ℝ _ z (eAxis i)= (c*((i::I).map (actualNHDilationWeights δ)).prod)*fderiv ℝ g (D z) (eAxis i)
   rw [look.fderiv_eq,chain.fderiv];simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,leg,map_smul,smul_eq_mul,List.map_cons,List.prod_cons]
   dsimp only [l];ring

private theorem realDilationsComposeAtTheirOwnMaterialPoint (ε δ:ℝ)(z:E):
 actualNHDilation (ε*δ) z=actualNHDilation ε (actualNHDilation δ z):=by
 obtain ⟨t,r,a,b⟩:=actualNH_same_native_dilation_axis_reads (ε*δ) z
 obtain ⟨t',r',a',b'⟩:=actualNH_same_native_dilation_axis_reads ε (actualNHDilation δ z)
 obtain ⟨t₀,r₀,a₀,b₀⟩:=actualNH_same_native_dilation_axis_reads δ z
 apply PiLp.ext
 intro i
 fin_cases i
 · exact t.trans (show (ε*δ)⁻¹*axisRead 0 z=axisRead 0 (actualNHDilation ε (actualNHDilation δ z)) by rw [t',t₀,_root_.mul_inv_rev];ring)
 · exact r.trans (show (ε*δ)*axisRead 1 z=axisRead 1 (actualNHDilation ε (actualNHDilation δ z)) by rw [r',r₀];ring)
 · exact a.trans (a'.trans a₀).symm
 · exact b.trans (b'.trans b₀).symm

/-- There is no upper bound on the time coordinate and no compactness
of the full four-dimensional cylinder is needed. A fixed true dilation
of the material radius moves all native words with their exact constant
Jacobian factors; the small physical parameter is εδ. -/
theorem the_same_original_charged_material_tube_keeps_all_its_true_dilated_metric_or_Faraday_component_prices_on_a_larger_radial_scale
 (g h:Cov2)(V K:Set E)(vo:IsOpen V)(kv:K⊆V)(δ:ℝ)
 (fix:∀z:E,∀i j:Ix4,actualNHDilationWeights δ i*h (actualNHDilation δ z) i j*actualNHDilationWeights δ j=h z i j)
 (prices:∀i j:Ix4,GenuineCompactMaterialJetLimit V K (fun ε z=>actualCoordinatePull (actualNHDilation ε) g z i j) (fun z=>h z i j)):
 ∀i j:Ix4, GenuineCompactMaterialJetLimit (actualNHDilation δ ⁻¹' V) (actualNHDilation δ ⁻¹' K)
   (fun ε z=>actualCoordinatePull (actualNHDilation (ε*δ)) g z i j) (fun z=>h z i j):=by
 intro i j
 let D:=actualNHDilation δ
 let C:=actualNHDilationWeights δ i*actualNHDilationWeights δ j
 let p:=fun ε:ℝ=>fun z:E=>actualCoordinatePull (actualNHDilation ε) g z i j
 let q:=fun z:E=>h z i j
 have h₀:(fun z=>h z i j)=(fun z=>C*q (D z)):=by funext z;dsimp [C,q,D];rw [←fix z i j];ring
 have pg(ε:ℝ):(fun z=>actualCoordinatePull (actualNHDilation (ε*δ)) g z i j)=(fun z=>C*p ε (D z)):=by
   funext z
   have wt(k:Ix4):actualNHDilationWeights (ε*δ) k=actualNHDilationWeights ε k*actualNHDilationWeights δ k:=by
     fin_cases k <;>simp [actualNHDilationWeights,mul_comm]
   dsimp only [C,p,D]
   rw [actualNH_same_native_dilation_covariant_two_slots,actualNH_same_native_dilation_covariant_two_slots,realDilationsComposeAtTheirOwnMaterialPoint,wt,wt];ring
 have ep:∀ε∈Ioo (0:ℝ) 1,ContDiffOn ℝ ∞ (p ε) V:=(prices i j).smooth
 have eq:ContDiffOn ℝ ∞ q V:=(prices i j).limit
 have ds:ContDiff ℝ ∞ D:=nativeLinearDilationSmooth δ
 have map:MapsTo D (D ⁻¹' V) V:=fun _ h=>h
 constructor
 · intro ε he;rw [pg];exact contDiffOn_const.mul ((ep ε he).comp ds.contDiffOn map)
 · rw [h₀];exact contDiffOn_const.mul (eq.comp ds.contDiffOn map)
 · intro I
   obtain ⟨B,hB,rate⟩:=(prices i j).rate I
   let c:=C*(I.map (actualNHDilationWeights δ)).prod
   refine ⟨|c| * B,mul_nonneg (abs_nonneg _) hB,?_⟩
   intro ε he z Z
   let f:=fun w=>p ε w-q w
   have de:(fun w=>actualCoordinatePull (actualNHDilation (ε*δ)) g w i j-h w i j)=(fun w=>C*f (D w)):=by
     funext w;dsimp only [f];rw [congrFun (pg ε) w,congrFun h₀ w,mul_sub]
   change |gncActualOrdinaryWord I (fun w=>actualCoordinatePull (actualNHDilation (ε*δ)) g w i j-h w i j) z|≤_
   rw [de,trueScaleOnOneNativeWord δ V vo f ((ep ε he).sub eq) C I (kv Z),abs_mul]
   exact (mul_le_mul_of_nonneg_left (rate ε he (D z) Z) (abs_nonneg c)).trans_eq (mul_assoc |c| B ε).symm
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_original_charged_material_tube_keeps_all_its_true_dilated_metric_or_Faraday_component_prices_on_a_larger_radial_scale
