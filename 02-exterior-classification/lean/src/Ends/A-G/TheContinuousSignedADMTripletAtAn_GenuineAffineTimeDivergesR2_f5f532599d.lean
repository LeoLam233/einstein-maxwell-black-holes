import C30RSeatEndsTheActualPositiveOrdinaryClosedSwitchHasItsTrueGaussianSpacetimeReadingOnAnOpenFourGermAtBothEndpointsInTheTwoUnequalRatiosAndBothPhysicalTimeOrientationsR2
import C30RSeatEndsThePositiveRatioBlowupInTheSameActualSignedMixedSwitchReadsItsOriginalPhysicalFourEventWithTheMovingAngleAndEveryGlobalStationaryTranslateR2
import C30RSeatEndsBothKindsOfTheOriginalMixedRindlerEndPayTheUniformFirstDerivativeErrorOfTheirActualNonlinearADMSwitchAgainstTheParameterizedCapAtItsMovingPhysicalAngleBeforeAnyGlobalCoreBoundR6
import C30RSeatEndsTheOneActualInstalledRawSwitchFieldReadsItsTrueTerminalMetricAndFirstJetUnderAnyGenuineSpacetimeReparametrizationOnItsWholePositiveOverlap
import C30RSeatEndsEveryNonsingularPhysicalTerminalPullbackReadsTheTrueClockAndTheSameCanonicalErnstMetricOnAllRealStationaryTranslatesR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ContinuousLinearMap Tod4 Tod3.RestHarmonic
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "V₃" => (ℝ×ℝ×ℝ)

theorem the_true_signed_potentials_on_the_real_positive_wedge_have_the_unique_original_angular_trace_at_the_axis_using_uniformity_in_the_original_affine_time
 {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C][ChartedSpace Ω C]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)
 (J:ℝ→ℝ×C→M)(κ:ℝ)(kp:0<κ)(i:C)(tr:C→V₃)(near:∀a>0,∃δ>0,∀r∈Ioo (0:ℝ) δ,∀v y,
    dist (adm.electric (J r (v,y)),adm.magnetic (J r (v,y)),adm.twist (J r (v,y))) (tr y)<a)
 (O:Set E)(op:IsOpen O)(xO:nativeArmOriginalCenter i∈O)(f:E→V₃)(fc:ContinuousAt f (nativeArmOriginalCenter i))
 (pos:∀z∈O,0<z 0→0<z 1→let x:=actualArmSpacetimeRead J κ i z;f z=(adm.electric x,adm.magnetic x,adm.twist x)):
 f (nativeArmOriginalCenter i)=tr i:=by
 let θ:=chartAt Ω i
 let q:=fun r:ℝ=>c30rTod5CanonicalTravelSlots.symm (r,r,θ i)
 have qc:Continuous q:=c30rTod5CanonicalTravelSlots.symm.continuous.comp (continuous_id.prodMk (continuous_id.prodMk continuous_const))
 have q0:q 0=nativeArmOriginalCenter i:=by
    apply c30rTod5CanonicalTravelSlots.injective
    change c30rTod5CanonicalTravelSlots (c30rTod5CanonicalTravelSlots.symm _) = _
    rw [c30rTod5CanonicalTravelSlots.apply_symm_apply]
    change ((0:ℝ),0,θ i) = ((nativeArmOriginalCenter i) 0,(nativeArmOriginalCenter i) 1,(nativeArmOriginalCenter i) 2,(nativeArmOriginalCenter i) 3)
    ext <;>simp [θ,nativeArmOriginalCenter,eAxis]
 have pt:Tendsto q (𝓝[>] (0:ℝ)) (𝓝 (nativeArmOriginalCenter i)):=by
    rw [←q0];exact qc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
 have fs:Tendsto (fun r=>f (q r)) (𝓝[>] (0:ℝ)) (𝓝 (f (nativeArmOriginalCenter i))):=fc.tendsto.comp pt
 have other:Tendsto (fun r=>f (q r)) (𝓝[>] (0:ℝ)) (𝓝 (tr i)):=by
   apply Metric.tendsto_nhds.mpr
   intro α ha
   obtain ⟨δ,dp,est⟩:=near α ha
   have rs:Continuous (fun r:ℝ=>κ*r*r/2):=by fun_prop
   have at0:κ*(0:ℝ)*0/2<δ:=by simpa only [mul_zero,zero_div] using dp
   have small:∀ᶠ r in 𝓝[>] (0:ℝ),κ*r*r/2<δ:=mem_nhdsWithin_of_mem_nhds (rs.continuousAt (gt_mem_nhds at0))
   filter_upwards [pt (op.mem_nhds xO),small,self_mem_nhdsWithin] with r ro sm rp
   have plus:0<r:=rp
   have val:c30rTod5CanonicalTravelSlots (q r)=(r,r,θ i):=c30rTod5CanonicalTravelSlots.apply_symm_apply _
   have a:(q r) 0=r:=congrArg Prod.fst val
   have b:(q r) 1=r:=congrArg (fun z:ℝ×ℝ×Ω=>z.2.1) val
   have c:((q r) 2,(q r) 3)=θ i:=congrArg (fun z:ℝ×ℝ×Ω=>z.2.2) val
   have ev:actualArmSpacetimeRead J κ i (q r)=J (κ*r*r/2) (Real.log r/κ,i):=by
     change J (κ*(q r) 0*(q r) 1/2) (Real.log ((q r) 0)/κ,θ.symm ((q r) 2,(q r) 3))=_
     rw [a,b,c,θ.left_inv (mem_chart_source Ω i)]
   have v:=pos (q r) ro (a.symm ▸ plus) (b.symm ▸ plus)
   dsimp only at v
   rw [v,ev]
   exact est (κ*r*r/2) ⟨by positivity,sm⟩ _ i
 exact tendsto_nhds_unique fs other
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_signed_potentials_on_the_real_positive_wedge_have_the_unique_original_angular_trace_at_the_axis_using_uniformity_in_the_original_affine_time
