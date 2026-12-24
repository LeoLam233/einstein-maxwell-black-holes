import C30RSeatEndsTheGenuinePhysicalMixedRindlerRoomMayUseItsExactMeasuredAngularFootWithoutChangingItsWriterOrItsOriginalScreenAndThenItsWholeReceivingAngleIsActuallySmooth
import C30RTod5TheActualMixedCountedEndHasOneIntrinsicAngularGramOnItsEntireOwnNativeSmoothAngularBodyR4
namespace EMClassification.C30RSeatEnds
open Set Filter Function ContinuousLinearMap Tod4 Tod3.RestHarmonic Tod3.StationaryTransform Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
local notation "Bil" => (Ω→L[ℝ]Ω→L[ℝ]ℝ)
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold PC ∞ C]

/-- The measured ordinary screen is pulled from its one intrinsic positive
angular tensor. Therefore its rotating entry is nonnegative for any
speed, even if the coordinate derivative is zero. -/
theorem c30rTod6_the_literal_physical_ordinary_angular_gram_pays_its_nonnegative_stationary_rotation_slot_everywhere_it_is_read
 (X:C30RTod5FixedNativePhysicalTerminalCapAngles C)(a:OpenPartialHomeomorph C Ω)(p v:Ω):
 0≤c30rTod5LiteralAngularGramWrittenIn X.γ a p v v:=by
 let j:Ω:=mfderiv PC PC a.symm p v
 change 0≤X.γ (a.symm p) j j
 by_cases z:j=0
 · simp only [z,map_zero,ContinuousLinearMap.zero_apply,le_refl]
 · exact ((X.positive (a.symm p)).2.2 _ z).le

private theorem sameAngularChartInversePaysEveryScreenColumn6
 (a:OpenPartialHomeomorph C Ω)(p:Ω)(z:p∈a.target)
 (forward:ContMDiffOn PC PC ∞ a a.source)(back:ContMDiffOn PC PC ∞ a.symm a.target)(v:Ω):
 mfderiv PC PC a (a.symm p) (mfderiv PC PC a.symm p v)=v:=by
 have af:ContMDiffAt PC PC ∞ a (a.symm p):=forward.contMDiffAt (a.open_source.mem_nhds (a.map_target z))
 have ab:ContMDiffAt PC PC ∞ a.symm p:=back.contMDiffAt (a.open_target.mem_nhds z)
 have eq:(a∘a.symm:Ω→Ω)=ᶠ[𝓝 p](id:Ω→Ω):=(a.open_target.eventually_mem z).mono fun _ h=>a.right_inv h
 have de:=eq.mfderiv_eq (I:=PC) (I':=PC)
 rw [mfderiv_id] at de
 have c:=mfderiv_comp_apply p (af.mdifferentiableAt (by simp)) (ab.mdifferentiableAt (by simp)) (v:TangentSpace PC p)
 exact c.symm.trans (DFunLike.congr_fun de v)

variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => (OrbitSpace H.flow H.outside)

/-- In both physically realized mixed cases this is a consequence of the
actual positive-axis identification and physical clock registration;
positivity on the entire chosen angular target is not an input. -/
theorem c30rTod6_every_point_in_the_original_receiving_angular_target_of_either_mixed_end_has_its_actual_stationary_screen_quadratic_form_nonnegative_on_all_rotation_columns
 (N:RestActualOriginalPhysicalEndReceipt H τ)(e:OpenPartialHomeomorph Q (ℝ×C))(low l:ℝ)(late:low≤l)
 (target:e.target=Ioi low×ˢ(univ:Set C))
 (smooth:letI:=H.actualOrbitChartedSpace
         ContMDiffOn CutModel (RModel.prod PC) ∞ e e.source ∧ ContMDiffOn (RModel.prod PC) CutModel ∞ e.symm e.target)
 {K:Type*}[TopologicalSpace K](mark:C≃ₜK)(G:Ω×K→M)(κ:ℝ)
 (A:(i:K)→OriginalCountedPhysicalRindlerPatch H G κ i)
 (event:∀t>l,∀y:C,(N.product (0,e.symm (t,y))).val=G ((Real.exp (-t),Real.exp (-t)),mark y)):
 ∀k:C,let B:=originalRindlerRoomOnItsVerySameMeasuredOpenFoot (A (mark k))
 let a:=mark.toOpenPartialHomeomorph.trans B.θ
 ∀p∈a.target,∀v:Ω,0≤c30rTod5GenuineMixedLimitingAngularGram B.g p v v ∧
   (v≠0→0<c30rTod5GenuineMixedLimitingAngularGram B.g p v v):=by
 obtain ⟨γ,positive,reads,_⟩:=c30rTod5_the_same_mixed_counted_rim_owns_its_intrinsic_smooth_positive_angular_metric_in_every_genuine_filling_chart N e low l late target smooth mark G κ A event
 intro k B a p live v
 have along:=the_actual_mixed_clock_makes_both_directions_of_its_true_receiving_angle_smooth_on_the_whole_physical_foot_without_changing_the_normal_writer_or_screen N e low l late target smooth mark (A (mark k)) event
 let y:=a.symm p
 have inSrc:y∈a.source:=a.map_target live
 have own:mark y∈(A (mark k)).near:=by
   have eq:a.source=mark ⁻¹' (A (mark k)).near:=along.1
   change y∈mark ⁻¹' (A (mark k)).near
   rw [←eq]
   exact inSrc
 have m:=reads k y own
 let I₀:Ω→L[ℝ]Ω:=mfderiv PC PC a.symm p
 let J:Ω→L[ℝ]Ω:=mfderiv PC PC a y
 have inv:J (I₀ v)=v:=sameAngularChartInversePaysEveryScreenColumn6 a p live along.2.1 along.2.2.1 v
 have q:a y=p:=a.right_inv live
 have actual:γ y=(c30rTod5GenuineMixedLimitingAngularGram B.g (a y)).bilinearComp J J:=m
 rw [q] at actual
 have eq:=congrArg (fun b:Bil=>b (I₀ v) (I₀ v)) actual
 change γ y (I₀ v) (I₀ v)=c30rTod5GenuineMixedLimitingAngularGram B.g p (J (I₀ v)) (J (I₀ v)) at eq
 rw [inv] at eq
 rw [←eq]
 by_cases z:I₀ v=0
 · have vz:v=0:=by rw [←inv,z,map_zero]
   simp [z,vz]
 · have hp:0<γ y (I₀ v) (I₀ v):=(positive y).2 _ z
   exact ⟨hp.le,fun _=>hp⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_literal_physical_ordinary_angular_gram_pays_its_nonnegative_stationary_rotation_slot_everywhere_it_is_read
#print axioms EMClassification.C30RSeatEnds.c30rTod6_every_point_in_the_original_receiving_angular_target_of_either_mixed_end_has_its_actual_stationary_screen_quadratic_form_nonnegative_on_all_rotation_columns
