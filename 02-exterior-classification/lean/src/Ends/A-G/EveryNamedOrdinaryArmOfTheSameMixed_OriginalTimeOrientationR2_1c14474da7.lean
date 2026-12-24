import C30RSeatEndsEveryPhysicalWriterInAnActuallyRegisteredOrdinaryArmRetainsItsOwnMeasuredCutAndBothSmoothSpacetimeDirectionsOnItsEntirePositiveMaterialGerm
import C30RSeatEndsTheTruePositiveQuadrantOfACompletedOrdinaryMissingArmHasASmoothPhysicallyTimelikeLogarithmUniformOnAnActualFiniteStripOfItsOriginalAngularLabelsR4
import TOD6_HORIZON_GENERATOR_ORIGINAL_NORMALIZED_ACTUAL_ORBIT_R3
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge
noncomputable section
local notation "Ω" => RealAnglePlane
local notation "I₂" => 𝓘(ℝ,Ω)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

theorem each_true_corrected_original_arm_has_a_physically_timelike_logarithmic_column_for_its_actual_writer_at_every_original_angle_and_both_time_signs
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)(P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
 (k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel))(U:Set (edgeOf R.sectionSet))(b:U→H.originalPhysicalSeparatedDoubleSurface)
 (up:Bool)(V:Set (edgeOf R.sectionSet))(inv:∀t y,y∈V→P t y∈V)(T a:ℝ)
 (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)(h:H.originalPhysicalSeparatedDoubleSurface→ℝ)
 (seam:Set ↥V)(Ur:↥V→Set ↥V)(write:↥V→Ω×↥V→M)
 (reg:ActualNamedRegisteredOriginalArmWithAllPhysicalFlights R P k U b up V inv T a B h seam Ur write):
 ∀i:↥V,∀b:ℝ,∀ᶠ z:ℝ×↥V in 𝓝 (0,i),0<z.1→∀s∈Icc (-b) b,
 let c:=fun t:ℝ=>write i ((z.1*Real.exp t,z.1*Real.exp (-t)),z.2)
 ContMDiffAt RModel STModel ∞ c s ∧ H.g (c s) (velocity c s) (velocity c s)<0:=by
 classical
 obtain ⟨ch,man,_,_,J,D,v,vs,vp,_,eq,_⟩:=each_named_registered_physical_arm_carries_the_true_smooth_cut_and_the_positive_four_dimensional_inverse_of_the_identical_corrected_event_writer R P k U b up V inv T a B h seam Ur write reg
 letI:ChartedSpace Ω ↥V:=ch
 letI:IsManifold I₂ ∞ ↥V:=man
 intro i b₀
 let κ:=Real.log a/T
 let F:=actualArmSpacetimeRead J κ i
 let g:↥V→ℝ:=fun x=>(v x)⁻¹
 have vc:ContinuousAt v i:=(vs i).continuousAt
 have gc:ContinuousAt g i:=vc.inv₀ (vp i).ne'
 let K:=Icc (-b₀) b₀
 cases up
 · have test:=the_actual_stationary_missing_arm_writer_has_a_regular_timelike_log_fibre_on_each_finite_time_strip_uniformly_over_a_single_positive_radial_angular_germ H J κ T i (D i) g v gc vc (inv_pos.mpr (vp i)) (vp i) K isCompact_Icc
   filter_upwards [test] with z good
   intro zp s hs c
   let Y:=fun t:ℝ=>F ((D i).e (nativeArmNormalCoord i ((z.1*(g z.2*Real.exp t),z.1*(v z.2*Real.exp (-t))),z.2)))
   have same:c=Y∘(fun t:ℝ=> -t):=by
     funext t
     dsimp only [c,Function.comp_apply,Y]
     rw [eq]
     dsimp only [actualOrientedArmNormalPair,Bool.false_eq_true,if_false,g,neg_neg]
     congr 5 <;> simp [mul_comm,mul_left_comm,mul_assoc]
   have ns:-s∈K:=⟨by linarith [hs.2],by linarith [hs.1]⟩
   obtain ⟨_,sm,tim⟩:=good zp (-s) ns
   have sd:ContMDiffAt RModel STModel ∞ Y (-s):=sm
   have price:H.g (Y (-s)) (velocity Y (-s)) (velocity Y (-s))<0:=tim
   have negs:ContMDiffAt RModel RModel ∞ (fun t:ℝ=> -t) s:=contMDiffAt_id.neg
   rw [same]
   refine ⟨sd.comp s negs,?_⟩
   have deriv:HasDerivAt (fun t:ℝ=> -t) (-1) s:=(hasDerivAt_id s).neg
   have tv:=horizon_actual_velocity_reparametrization Y (fun t:ℝ=> -t) s (-1) (sd.mdifferentiableAt (by simp)) deriv
   rw [tv];simpa only [Function.comp_apply,neg_one_smul,map_neg,ContinuousLinearMap.neg_apply,neg_neg] using price
 · have test:=the_actual_stationary_missing_arm_writer_has_a_regular_timelike_log_fibre_on_each_finite_time_strip_uniformly_over_a_single_positive_radial_angular_germ H J κ T i (D i) v g vc gc (vp i) (inv_pos.mpr (vp i)) K isCompact_Icc
   filter_upwards [test] with z good
   intro zp s hs c
   let Y:=fun t:ℝ=>F ((D i).e (nativeArmNormalCoord i ((z.1*(v z.2*Real.exp t),z.1*(g z.2*Real.exp (-t))),z.2)))
   have same:c=Y:=by
     funext t
     dsimp only [c,Y]
     rw [eq]
     dsimp only [actualOrientedArmNormalPair,if_true,g]
     congr 5 <;> simp [mul_comm,mul_left_comm,mul_assoc]
   obtain ⟨_,sm,tim⟩:=good zp s hs
   rw [same];exact ⟨sm,tim⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.each_true_corrected_original_arm_has_a_physically_timelike_logarithmic_column_for_its_actual_writer_at_every_original_angle_and_both_time_signs
