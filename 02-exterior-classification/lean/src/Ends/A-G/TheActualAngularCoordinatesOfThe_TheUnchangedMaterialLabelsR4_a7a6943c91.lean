import C30RSeatEndsTheSignedReceivingTestReadsTheSmoothZeroClockProjectionOfTheActualMaterialTubeInEveryOneOfItsRegisteredMovingAngleCharts
import integration_tod3.StationaryActualTimeChartBasis
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 Tod3.RestHarmonic Tod3.ChartCovariance
noncomputable section

/-- The receiving Euclidean four-frame has time as its zero slot.
No sign or angular coordinate is taken from a re-cut of the source. -/
def signedMaterialWrittenSpaceTimeSplit:SpaceTimeModel ≃L[ℝ] SpaceModel×ℝ :=
 actualAxisRepack.trans (ContinuousLinearEquiv.prodComm ℝ ℝ SpaceModel)

theorem signed_material_written_space_time_split_at_true_time (t:ℝ)(x:SpaceModel):
 signedMaterialWrittenSpaceTimeSplit (restTimeWrittenSlice t x)=(x,t):=by
 apply Prod.ext
 · apply PiLp.ext;intro j
   exact (rest_time_written_slice_reads t x j).2
 · exact (rest_time_written_slice_reads t x 0).1

/-- The source coordinates of the actual four-dimensional room, as used
on the geometric branch tile: clock and radius retain their own slots. -/
def signedMaterialTrueNamedCoordinates {C:Type*}[TopologicalSpace C]
 (α:ActualOriginalAngleMetricAtlas C)(l:C):OpenPartialHomeomorph (ℝ×(ℝ×C)) (SpaceModel×ℝ):=
 let sw:(ℝ×(ℝ×C)) ≃ₜ ((ℝ×C)×ℝ):={
  toFun:=fun w=>( (w.1,w.2.2),w.2.1),invFun:=fun z=>(z.1.1,z.2,z.1.2)
  left_inv:=fun _=>rfl,right_inv:=fun _=>rfl,continuous_toFun:=by fun_prop,continuous_invFun:=by fun_prop}
 sw.toOpenPartialHomeomorph.trans ((originalEndTrueAngularProductRoom α l).prod (OpenPartialHomeomorph.refl ℝ))

set_option maxHeartbeats 600000 in
theorem the_original_degree_angular_base_chart_is_smooth_both_ways
 {C:Type*}[TopologicalSpace C][ChartedSpace (ℝ×ℝ) C][IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ C]
 (α:ActualOriginalAngleMetricAtlas C)(l:C)
 (forward:ContMDiffOn 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,LabelPlane) ∞ (α.chart l) (α.chart l).source)
 (reverse:ContMDiffOn 𝓘(ℝ,LabelPlane) 𝓘(ℝ,ℝ×ℝ) ∞ (α.chart l).symm (α.chart l).target)
 (z:ℝ×C)(ang:z.2∈(α.chart l).source):
 let I:=𝓘(ℝ,ℝ×ℝ);let L:=RModel.prod I;let a:=originalEndTrueAngularProductRoom α l
 z∈a.source ∧ (a z)∈a.target ∧ ContMDiffAt L NativeSpaceModel ∞ a z ∧
 ContMDiffAt NativeSpaceModel L ∞ a.symm (a z):=by
 classical
 intro I L a
 let D:=physicalDegreeRadiusAngleLinear
 let x:=a z
 have az:z∈a.source:=⟨⟨trivial,ang⟩,trivial⟩
 have ax:x∈a.target:=a.map_source az
 have axz:a.symm x=z:=a.left_inv az
 have atx:D x=(z.1,α.chart l z.2):=D.apply_symm_apply _
 have ds:ContMDiff 𝓘(ℝ,ℝ×LabelPlane) NativeSpaceModel ∞ D.symm:=D.symm.contDiff.contMDiff
 have ψs:ContMDiffAt I 𝓘(ℝ,LabelPlane) ∞ (α.chart l) z.2:=forward.contMDiffAt ((α.chart l).open_source.mem_nhds ang)
 have zs:ContMDiffAt L 𝓘(ℝ,ℝ×LabelPlane) ∞ (fun v:ℝ×C=>(v.1,α.chart l v.2)) z:=
   contMDiffAt_fst.prodMk_space (ψs.comp z contMDiffAt_snd)
 have fw:ContMDiffAt L NativeSpaceModel ∞ a z:=by
   change ContMDiffAt L NativeSpaceModel ∞ ((D.symm : ℝ×LabelPlane→SpaceModel) ∘ fun v:ℝ×C=>(v.1,α.chart l v.2)) z
   exact (ds _).comp z zs
 have rsm:ContMDiffAt NativeSpaceModel RModel ∞ (fun v:SpaceModel=>(D v).1) x:=
   contMDiffAt_iff_contDiffAt.mpr (contDiff_fst.comp D.contDiff).contDiffAt
 have asm:ContMDiffAt NativeSpaceModel 𝓘(ℝ,LabelPlane) ∞ (fun v:SpaceModel=>(D v).2) x:=
   contMDiffAt_iff_contDiffAt.mpr (contDiff_snd.comp D.contDiff).contDiffAt
 have target:(D x).2∈(α.chart l).target:=by rw [atx];exact (α.chart l).map_source ang
 have bk:ContMDiffAt NativeSpaceModel L ∞ a.symm x:=rsm.prodMk
   ((reverse.contMDiffAt ((α.chart l).open_target.mem_nhds target)).comp x asm)
 exact ⟨az,ax,fw,bk⟩

theorem signed_material_named_coordinates_at_a_true_time {C:Type*}[TopologicalSpace C]
 (α:ActualOriginalAngleMetricAtlas C)(l:C)(z:ℝ×C)(t:ℝ):
 (signedMaterialTrueNamedCoordinates α l) (z.1,t,z.2)=(originalEndTrueAngularProductRoom α l z,t):=rfl

theorem signed_material_named_coordinates_back_at_a_spatial_point {C:Type*}[TopologicalSpace C]
 (α:ActualOriginalAngleMetricAtlas C)(l:C)(x:SpaceModel)(t:ℝ):
 (signedMaterialTrueNamedCoordinates α l).symm (x,t)=
     ((physicalDegreeRadiusAngleLinear x).1,t,(α.chart l).symm (physicalDegreeRadiusAngleLinear x).2):=rfl

set_option maxHeartbeats 600000 in
private theorem named_chart_angle_time_product_facts {C:Type*}[TopologicalSpace C]
 (α:ActualOriginalAngleMetricAtlas C)(l:C)(z:ℝ×C)(t:ℝ)(ang:z.2∈(α.chart l).source):
 let a:=originalEndTrueAngularProductRoom α l;let E:=signedMaterialTrueNamedCoordinates α l
 let w:=(z.1,t,z.2);let x:=a z
 w∈E.source ∧ (x,t)∈E.target ∧ E w=(x,t) ∧ E.symm (x,t)=w ∧
 (∀(v:SpaceModel)(s:ℝ), E.symm (signedMaterialWrittenSpaceTimeSplit (restTimeWrittenSlice s v))=
   ((physicalDegreeRadiusAngleLinear v).1,s,(α.chart l).symm (physicalDegreeRadiusAngleLinear v).2)):=by
 intro a E w x
 have az:z∈a.source:=⟨⟨trivial,ang⟩,trivial⟩
 have here:w∈E.source:=⟨trivial,az,trivial⟩
 have eq:E w=(x,t):=signed_material_named_coordinates_at_a_true_time α l z t
 have target:(x,t)∈E.target:=eq ▸ E.map_source here
 have back:E.symm (x,t)=w:=(congrArg E.symm eq).symm.trans (E.left_inv here)
 refine ⟨here,target,eq,back,?_⟩
 intro v s
 exact (congrArg E.symm (signed_material_written_space_time_split_at_true_time s v)).trans
   (signed_material_named_coordinates_back_at_a_spatial_point α l v s)

set_option maxHeartbeats 1400000 in
theorem each_registered_positive_material_angle_room_is_a_genuine_smooth_four_frame_in_both_directions_with_the_radius_and_the_real_affine_clock_unchanged
 {C:Type*}[TopologicalSpace C][ChartedSpace (ℝ×ℝ) C][IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ C]
 (α:ActualOriginalAngleMetricAtlas C)(l:C)
 (forward:ContMDiffOn 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,LabelPlane) ∞ (α.chart l) (α.chart l).source)
 (reverse:ContMDiffOn 𝓘(ℝ,LabelPlane) 𝓘(ℝ,ℝ×ℝ) ∞ (α.chart l).symm (α.chart l).target)
 (z:ℝ×C)(t:ℝ)(ang:z.2∈(α.chart l).source):
 let I:=𝓘(ℝ,ℝ×ℝ);let L:=RModel.prod I;let L₄:=RModel.prod (RModel.prod I)
 let a:=originalEndTrueAngularProductRoom α l;let E:=signedMaterialTrueNamedCoordinates α l
 let w:=(z.1,t,z.2);let x:=a z;let D:=physicalDegreeRadiusAngleLinear
 z∈a.source ∧ x∈a.target ∧ ContMDiffAt L NativeSpaceModel ∞ a z ∧
 ContMDiffAt NativeSpaceModel L ∞ a.symm x ∧
 w∈E.source ∧ (x,t)∈E.target ∧ E w=(x,t) ∧ E.symm (x,t)=w ∧
 ContMDiffAt L₄ 𝓘(ℝ,SpaceModel×ℝ) ∞ E w ∧
 ContMDiffAt 𝓘(ℝ,SpaceModel×ℝ) L₄ ∞ E.symm (x,t) ∧
 (∀(v:SpaceModel)(s:ℝ), E.symm (signedMaterialWrittenSpaceTimeSplit (restTimeWrittenSlice s v))=
   ((D v).1,s,(α.chart l).symm (D v).2)):=by
 classical
 intro I L L₄ a E w x D
 obtain ⟨az,ax,fw,bk⟩:=the_original_degree_angular_base_chart_is_smooth_both_ways α l forward reverse z ang
 obtain ⟨here,out,wval,eval,row⟩:=named_chart_angle_time_product_facts α l z t ang
 have cut:ContMDiff L₄ L ∞ (fun u:ℝ×(ℝ×C)=>(u.1,u.2.2)):=
   contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd)
 have tm:ContMDiff L₄ RModel ∞ (fun u:ℝ×(ℝ×C)=>u.2.1):=
   contMDiff_fst.comp contMDiff_snd
 have ew:ContMDiffAt L₄ 𝓘(ℝ,SpaceModel×ℝ) ∞ E w:=by
   change ContMDiffAt L₄ 𝓘(ℝ,SpaceModel×ℝ) ∞ (fun u:ℝ×(ℝ×C)=>(a (u.1,u.2.2),u.2.1)) w
   exact (fw.comp w (cut w)).prodMk_space (tm w)
 have coord:ContMDiffAt 𝓘(ℝ,SpaceModel×ℝ) NativeSpaceModel ∞ Prod.fst (x,t):=
   contMDiffAt_iff_contDiffAt.mpr contDiff_fst.contDiffAt
 have time:ContMDiffAt 𝓘(ℝ,SpaceModel×ℝ) RModel ∞ Prod.snd (x,t):=
   contMDiffAt_iff_contDiffAt.mpr contDiff_snd.contDiffAt
 have cxy:ContMDiffAt 𝓘(ℝ,SpaceModel×ℝ) L ∞ (fun u:SpaceModel×ℝ=>a.symm u.1) (x,t):=bk.comp (x,t) coord
 have eb:ContMDiffAt 𝓘(ℝ,SpaceModel×ℝ) L₄ ∞ E.symm (x,t):=by
   change ContMDiffAt 𝓘(ℝ,SpaceModel×ℝ) L₄ ∞ (fun u:SpaceModel×ℝ=>((a.symm u.1).1,u.2,(a.symm u.1).2)) (x,t)
   exact (contMDiffAt_fst.comp (x,t) cxy).prodMk (time.prodMk (contMDiffAt_snd.comp (x,t) cxy))
 exact ⟨az,ax,fw,bk,here,out,wval,eval,ew,eb,row⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.signed_material_written_space_time_split_at_true_time
#print axioms EMClassification.C30RSeatEnds.each_registered_positive_material_angle_room_is_a_genuine_smooth_four_frame_in_both_directions_with_the_radius_and_the_real_affine_clock_unchanged
