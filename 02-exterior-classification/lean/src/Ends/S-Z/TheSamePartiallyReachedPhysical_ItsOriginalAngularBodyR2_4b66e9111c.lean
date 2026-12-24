import C30RSeatEndsAllThreeOriginalSectorWritersOfTheSamePartlyMissingComponentAreBismoothInTheTrueNormalCoordinatesOfTheirCommonPositivePhysicalSideR2
import C30RSeatEndsThePositiveRadiusAndTheTrueSignedLogarithmicTimeOfTheSameMeasuredMaterialExponentialGiveOneSmoothlyInvertiblePairOfOriginalNormalCoordinatesR4
import C30RSeatEndsTheTrueStationaryLogarithmOfTheOriginalMixedCountingReferenceHasTheIdenticalReciprocalPhysicalNormalCoordinatesOnEachPositiveZeroTimeGerm
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge
noncomputable section
local notation "Ω" => RealAnglePlane
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "L" => (ModelWithCorners.prod I₂ I₂)
local notation "L₀" => (RModel.prod (RModel.prod I₂))
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- This is J itself, on the signed-degree section's original choice,
at every transported separated angle, including both omitted-foot sides.
The angular re-cut at fixed sphere radius may have critical points. -/
theorem the_same_partially_missing_material_and_ordinary_counting_reference_has_its_own_genuine_physical_inverse_and_smooth_four_dimensional_writer_near_the_whole_zero_time_angular_body
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 [ChartedSpace Ω (edgeOf R.sectionSet)][IsManifold I₂ ∞ (edgeOf R.sectionSet)]
 (c:edgeComponents R.sectionSet)(P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel))
 (U:Set (edgeOf R.sectionSet))(b:U→H.originalPhysicalSeparatedDoubleSurface)
 (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)(T a:ℝ)(F:StationaryFlow ↥c.val)(G:Ω×↥c.val→M)
 (co:IsOpen c.val)(κ d:ℝ)(kp:0<κ)(dp:0<d)
 (move:∀s:ℝ,∀n∈truePositiveNormalSquare d,clockedOriginalNormalMove κ s n∈truePositiveNormalSquare d→∀y,
        H.flow.eval s (G (n,y))=G (clockedOriginalNormalMove κ s n,F.eval s y))
 (ordinary:∀s:Bool,∀y:edgeOf R.sectionSet,y.val.point∈(if s then H.Hplus else H.Hminus)→witnessedPhysicalAngularReader (fun z:edgeOf R.sectionSet=>z.val.point) y):
 let C:=↥c.val;let room:TopologicalSpace.Opens (edgeOf R.sectionSet):=⟨c.val,co⟩
 letI:ChartedSpace Ω C:=inferInstanceAs (ChartedSpace Ω room)
 OriginalMeasuredPartialSectorReaders R c P k U b B T a F G →
 (∃tag:C→H.originalPhysicalSeparatedDoubleSurface,∀y:C,∀hy:y.val∈U,tag y=b ⟨y.val,hy⟩ ∧ MaterialRoomAt tag y ∧ witnessedPhysicalAngularReader (fun z:C=>(tag z).val.point) y) →
 let J:=fun z:ℝ×ℝ×C=>H.flow.eval z.2.1 (G ((z.1,z.1),F.eval (-z.2.1) z.2.2))
 (∀r:ℝ,∀s (v:ℝ×C),J (r,v.1+s,F.eval s v.2)=H.flow.eval s (J (r,v))) ∧
 ∀y:C,∀ᶠ z:ℝ×C in 𝓝 (0,y),0<z.1→let z₀:ℝ×ℝ×C:=(z.1,0,z.2)
   ∃K:OpenPartialHomeomorph (ℝ×ℝ×C) M,z₀∈K.source ∧ J=ᶠ[𝓝 z₀]K ∧ ContMDiffAt L₀ STModel ∞ J z₀ ∧ ContMDiffAt STModel L₀ ∞ K.symm (J z₀):=by
 classical
 intro C room
 letI:ChartedSpace Ω C:=inferInstanceAs (ChartedSpace Ω room)
 letI:IsManifold I₂ ∞ C:=inferInstanceAs (IsManifold I₂ ∞ room)
 intro pack tag J
 obtain ⟨g,w,ws,idG,smooth⟩:=the_positive_normal_square_of_the_same_glued_mixed_reference_is_locally_written_by_true_two_sided_smooth_spacetime_charts_on_all_three_of_its_actual_regions R c P k U b B T a F G co ordinary pack tag
 let pol:=fun z:ℝ×ℝ×C=>((z.1*Real.exp (κ*z.2.1-w z.2.2),z.1*Real.exp (-(κ*z.2.1-w z.2.2))),z.2.2)
 obtain ⟨cov,identity⟩:=the_actual_clocked_zero_time_reference_and_the_gauged_normal_writer_are_the_identical_spacetime_map_near_each_positive_zero_time_point H F G g w κ d idG move
 obtain ⟨E,es,et,actual,ang,pSm,pBk⟩:=the_actual_positive_material_radius_time_and_smooth_angular_normalization_have_one_smooth_inverse_which_reads_the_identical_angle_on_the_full_positive_quadrant κ kp (fun y:C=> -w y) ws.neg
 have pr(z:ℝ×ℝ×C):E z=pol z:=by simpa only [sub_eq_add_neg,pol] using actual z
 have pS:ContMDiff L₀ L ∞ pol:=by simpa only [sub_eq_add_neg,pol] using pSm
 refine ⟨cov,?_⟩
 intro y
 let key:=fun z:ℝ×C=>(z.1,(0:ℝ),z.2)
 have keyC:Continuous key:=continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
 have zero:pol (key (0,y))=(0,y):=by simp [key,pol]
 have tend:Tendsto (pol∘key) (𝓝 (0,y)) (𝓝 (0,y)):=by
   simpa only [Function.comp_apply,zero] using ((pS.continuous.comp keyC).tendsto (0,y))
 have radius:∀ᶠ z:ℝ×C in 𝓝 (0,y),z.1<d:=continuous_fst.continuousAt.eventually (Iio_mem_nhds dp)
 filter_upwards [tend.eventually (smooth y),radius] with z ok less
 intro pos z₀
 have ke:z₀=key z:=rfl
 have source:z₀∈E.source:=es.symm ▸ pos
 have ppos:0<(pol z₀).1.1 ∧ 0<(pol z₀).1.2:=⟨mul_pos pos (Real.exp_pos _),mul_pos pos (Real.exp_pos _)⟩
 obtain ⟨K,mem,read,fw,bk⟩:=ok ppos.1 ppos.2
 have identify:J=ᶠ[𝓝 z₀]g∘pol:=identity z.1 ⟨pos,less⟩ z.2
 have pE:pol=E:=funext (fun v=>(pr v).symm)
 have germ:(g∘pol)=ᶠ[𝓝 z₀] K∘pol:=(pS z₀).continuousAt.tendsto.eventually read
 have jm:J z₀=g (pol z₀):=identify.self_of_nhds
 have smj:ContMDiffAt L₀ STModel ∞ J z₀:=(fw.comp z₀ (pS z₀)).congr_of_eventuallyEq identify
 have bstate:K.symm (g (pol z₀))=pol z₀:=read.self_of_nhds.symm ▸ K.left_inv mem
 have ob:ContMDiffAt L L₀ ∞ E.symm (K.symm (g (pol z₀))):=by
   rw [bstate,pE];exact pBk (E z₀) (E.map_source source)
 refine ⟨E.trans K,⟨source,show E z₀∈K.source from (pr z₀).symm ▸ mem⟩,?_,smj,?_⟩
 · exact identify.trans (pE ▸ germ)
 · rw [jm];exact ob.comp _ bk
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_partially_missing_material_and_ordinary_counting_reference_has_its_own_genuine_physical_inverse_and_smooth_four_dimensional_writer_near_the_whole_zero_time_angular_body
