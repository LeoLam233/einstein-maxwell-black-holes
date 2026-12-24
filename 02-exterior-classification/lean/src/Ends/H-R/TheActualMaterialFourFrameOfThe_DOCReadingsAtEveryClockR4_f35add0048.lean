import C30RSeatEndsTheActualAngularCoordinatesOfTheSignedDegreeTestGiveOneInvertibleSpacetimeFrameWithTheOriginalAffineTimeAxisAndTheUnchangedMaterialLabelsR4
import C30RSeatEndsTheEnteredRegularMaterialGraphOfTheOneOriginalDegreeSectionGivesItsOwnOpenInverseInItsPositiveBranchCoordinatesWithoutAssumingASectionChartR2
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 Tod3.RestHarmonic
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

def genuineSignedMaterialDocWriter
 (H:ClassificationInput (M:=M) (S:=S)){C:Type*}[TopologicalSpace C]
 (J:ℝ×(ℝ×C)→M)(α:ActualOriginalAngleMetricAtlas C)(l:C)(p:H.outside):
 SpaceTimeModel→H.actualOutsideOpen:=by
 classical
 exact fun w=>let u:=(signedMaterialTrueNamedCoordinates α l).symm (signedMaterialWrittenSpaceTimeSplit w)
              if h:J u∈H.outside then ⟨J u,h⟩ else p

set_option maxHeartbeats 1200000 in
/-- At every real clock of every truly entered positive tube, use its own
four-dimensional open inverse. In particular the same material reader
evaluated at any other angle/time uses the original DOC event whenever the
radius is positive; angular chart membership is used only for its local
Jacobian at the point of the test. -/
theorem the_genuine_positive_material_spacetime_writer_has_its_full_smooth_jacobian_in_the_signed_counting_coordinates_and_retains_the_actual_DOC_event_at_every_true_entered_clock
 (H:ClassificationInput (M:=M) (S:=S)){C:Type*}[TopologicalSpace C]
 [ChartedSpace (ℝ×ℝ) C][IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ C]
 (α:ActualOriginalAngleMetricAtlas C)(l:C)
 (forward:ContMDiffOn 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,LabelPlane) ∞ (α.chart l) (α.chart l).source)
 (reverse:ContMDiffOn 𝓘(ℝ,LabelPlane) 𝓘(ℝ,ℝ×ℝ) ∞ (α.chart l).symm (α.chart l).target)
 (J:ℝ×(ℝ×C)→M)(b:ℝ)(z:ℝ×C)(t:ℝ)(rz:z.1∈Ioo (0:ℝ) b)(ang:z.2∈(α.chart l).source)(p:H.outside)
 (doc:∀r∈Ioo (0:ℝ) b,∀w:ℝ×C,J (r,w)∈H.outside)
 (native:let L₄:=RModel.prod (RModel.prod 𝓘(ℝ,ℝ×ℝ));let w:=(z.1,t,z.2)
    ∃f:OpenPartialHomeomorph (ℝ×(ℝ×C)) M,w∈f.source ∧ J=ᶠ[𝓝 w] f ∧
      ContMDiffAt L₄ STModel ∞ J w ∧ ContMDiffAt STModel L₄ ∞ f.symm (J w)):
 let a:=originalEndTrueAngularProductRoom α l;let E:=signedMaterialTrueNamedCoordinates α l
 let L:=signedMaterialWrittenSpaceTimeSplit;let x:=a z;let v:=restTimeWrittenSlice t x
 let lift:=genuineSignedMaterialDocWriter H J α l p;let j:=fun w=>(lift w).val
 (∀u:SpaceModel,∀s:ℝ,(physicalDegreeRadiusAngleLinear u).1∈Ioo (0:ℝ) b→
    j (restTimeWrittenSlice s u)=J ((a.symm u).1,s,(a.symm u).2)) ∧
 ContMDiffAt NativeSpaceTimeModel STModel ∞ lift v ∧
 Injective (mfderiv NativeSpaceTimeModel STModel j v) ∧
 ∃F:OpenPartialHomeomorph (SpaceModel×ℝ) M,(x,t)∈F.source ∧
   (J∘E.symm)=ᶠ[𝓝 (x,t)] F ∧ ContMDiffAt 𝓘(ℝ,SpaceModel×ℝ) STModel ∞ F (x,t) ∧
   ContMDiffAt STModel 𝓘(ℝ,SpaceModel×ℝ) ∞ F.symm (F (x,t)):=by
 classical
 intro a E L x v lift j
 let I:=𝓘(ℝ,ℝ×ℝ);let L₄:=RModel.prod (RModel.prod I);let ζ:=(z.1,t,z.2)
 obtain ⟨za,xa,_,_,ze,xe,ex,ez,fe,be,row⟩:=
  each_registered_positive_material_angle_room_is_a_genuine_smooth_four_frame_in_both_directions_with_the_radius_and_the_real_affine_clock_unchanged α l forward reverse z t ang
 obtain ⟨f,zf,jf,js,bs⟩:=native
 have actual:J ζ=f ζ:=jf.self_of_nhds
 let F:=E.symm.trans f
 have hzE:E.symm (x,t)∈f.source:=by rw [ez];exact zf
 have here:(x,t)∈F.source:=⟨xe,hzE⟩
 have val:F (x,t)=f ζ:=by change f (E.symm (x,t))=f ζ;rw [ez]
 have fc:ContMDiffAt L₄ STModel ∞ f ζ:=js.congr_of_eventuallyEq jf.symm
 have fs:ContMDiffAt 𝓘(ℝ,SpaceModel×ℝ) STModel ∞ F (x,t):=by
  change ContMDiffAt 𝓘(ℝ,SpaceModel×ℝ) STModel ∞ ((f:ℝ×(ℝ×C)→M)∘E.symm) (x,t)
  exact (show ContMDiffAt L₄ STModel ∞ f (E.symm (x,t)) from ez.symm ▸ fc).comp (x,t) be
 have b₁:ContMDiffAt STModel L₄ ∞ f.symm (f ζ):=actual ▸ bs
 have b₂:ContMDiffAt L₄ 𝓘(ℝ,SpaceModel×ℝ) ∞ E (f.symm (f ζ)):=(f.left_inv zf).symm ▸ fe
 have bk:ContMDiffAt STModel 𝓘(ℝ,SpaceModel×ℝ) ∞ F.symm (F (x,t)):=by
  change ContMDiffAt STModel 𝓘(ℝ,SpaceModel×ℝ) ∞ ((E:ℝ×(ℝ×C)→SpaceModel×ℝ)∘f.symm) (F (x,t))
  rw [val];exact b₂.comp _ b₁
 have econt:Tendsto E.symm (𝓝 (x,t)) (𝓝 ζ):=by
   simpa only [ez] using be.continuousAt.tendsto
 have sourceEq:(J∘E.symm)=ᶠ[𝓝 (x,t)] F:=econt.eventually jf
 let W:=L.toHomeomorph.toOpenPartialHomeomorph.trans F
 have lv:L v=(x,t):=signed_material_written_space_time_split_at_true_time _ _
 have vl:L v∈F.source:=by rw [lv];exact here
 have wsrc:v∈W.source:=⟨trivial,vl⟩
 have we:W v=F (x,t):=congrArg F lv
 have wsm:ContMDiffAt NativeSpaceTimeModel STModel ∞ W v:=by
  change ContMDiffAt NativeSpaceTimeModel STModel ∞ ((F:SpaceModel×ℝ→M) ∘ (L:SpaceTimeModel→SpaceModel×ℝ)) v
  exact (show ContMDiffAt 𝓘(ℝ,SpaceModel×ℝ) STModel ∞ F (L v) from lv.symm ▸ fs).comp v (contMDiffAt_iff_contDiffAt.mpr L.contDiff.contDiffAt)
 have wbk:ContMDiffAt STModel NativeSpaceTimeModel ∞ W.symm (W v):=by
  change ContMDiffAt STModel NativeSpaceTimeModel ∞ ((L.symm:SpaceModel×ℝ→SpaceTimeModel)∘F.symm) (W v)
  rw [we]
  have core (p:SpaceModel×ℝ):ContMDiffAt 𝓘(ℝ,SpaceModel×ℝ) NativeSpaceTimeModel ∞ L.symm p:=contMDiffAt_iff_contDiffAt.mpr L.symm.contDiff.contDiffAt
  exact (core _).comp _ bk
 have exactDoc(w:SpaceTimeModel)(hp:J (E.symm (L w))∈H.outside):j w=J (E.symm (L w)):=by
  change (if h:J (E.symm (L w))∈H.outside then (⟨J (E.symm (L w)),h⟩:H.outside) else p).val=J (E.symm (L w))
  rw [dif_pos hp]
 have R₀:Continuous (fun w:SpaceTimeModel=>(physicalDegreeRadiusAngleLinear (L w).1).1):=
  continuous_fst.comp (physicalDegreeRadiusAngleLinear.continuous.comp (continuous_fst.comp L.continuous))
 have rv:(physicalDegreeRadiusAngleLinear (L v).1).1=z.1:=by
  rw [lv];exact congrArg Prod.fst (physicalDegreeRadiusAngleLinear.apply_symm_apply (z.1,α.chart l z.2))
 have real:∀ᶠ w in 𝓝 v,J (E.symm (L w))∈H.outside:=by
   filter_upwards [(isOpen_Ioo.preimage R₀).eventually_mem (rv.symm ▸ rz)] with w hw
   exact doc _ hw _
 have tend:Tendsto L (𝓝 v) (𝓝 (x,t)):=by simpa only [lv] using ((L.continuous.continuousAt : ContinuousAt L v).tendsto)
 have agree:j=ᶠ[𝓝 v] W:=by
   filter_upwards [real,tend.eventually sourceEq] with w hw ew
   exact (exactDoc w hw).trans ew
 have jsm:ContMDiffAt NativeSpaceTimeModel STModel ∞ j v:=wsm.congr_of_eventuallyEq agree
 have raw:ContMDiffAt NativeSpaceTimeModel STModel ∞ lift v:=
   (ContMDiffAt.subtypeVal_comp_iff H.actualOutsideOpen lift v).mp jsm
 have idg:W.symm∘W=ᶠ[𝓝 v] id:=(W.open_source.eventually_mem wsrc).mono (fun u hu=>W.left_inv hu)
 have lin(u:SpaceTimeModel):mfderiv STModel NativeSpaceTimeModel W.symm (W v) (mfderiv NativeSpaceTimeModel STModel W v u)=u:=by
   have p₁:=mfderiv_comp_apply (I:=NativeSpaceTimeModel) (I':=STModel) (I'':=NativeSpaceTimeModel)
       (g:=W.symm) (f:=W) v (wbk.mdifferentiableAt (by simp)) (wsm.mdifferentiableAt (by simp)) u
   have p₂:=DFunLike.congr_fun (idg.mfderiv_eq (I:=NativeSpaceTimeModel) (I':=NativeSpaceTimeModel)) u
   rw [mfderiv_id] at p₂
   exact p₁.symm.trans p₂
 refine ⟨?_,raw,?_,F,here,sourceEq,fs,bk⟩
 · intro u s hr
   have hv:=row u s
   have ow:J (E.symm (L (restTimeWrittenSlice s u)))∈H.outside:=by
     rw [hv];exact doc _ hr _
   exact (exactDoc _ ow).trans (congrArg J hv)
 · rw [agree.mfderiv_eq (I:=NativeSpaceTimeModel) (I':=STModel)]
   intro u v h
   exact (lin u).symm.trans ((congrArg _ h).trans (lin v))
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_genuine_positive_material_spacetime_writer_has_its_full_smooth_jacobian_in_the_signed_counting_coordinates_and_retains_the_actual_DOC_event_at_every_true_entered_clock
