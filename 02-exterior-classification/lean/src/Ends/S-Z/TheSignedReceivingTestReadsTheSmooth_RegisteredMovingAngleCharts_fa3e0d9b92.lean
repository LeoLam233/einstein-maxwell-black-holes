import C30RSeatEndsTheSamePurePhysicalReferenceUsesItsOwnTrueAngularAreaAndFourDimensionalSpacetimeForASingleDifferentiableHeightAndItsContinuousStationarySlopeOnOneUniformStrip
import C30RSeatEndsTheActualUnitStokesIntegralOfTheBareOriginalSpacetimeCountsItsOwnFrozenPositiveBranchesUsingOnlyTheirRepresentedLocalFourFramesAndNoGlobalMaterialOwnershipAssumptionsR3
open Set Filter Function MeasureTheory Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 Tod3.RestHarmonic Tod3.SpinClifford
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- Only the material zero-time germ is read. No differential is taken in
the orbit space of a time-dependent angular re-cut, and the normalized
test is allowed to choose its genuine receiving coordinate after the end. -/
theorem the_same_smooth_material_zero_clock_gives_the_true_signed_counting_test_its_frozen_receiving_map_in_every_registered_angular_room
 (H:ClassificationInput (M:=M) (S:=S)){C:Type*}[TopologicalSpace C]
 [ChartedSpace (ℝ×ℝ) C][IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ C]
 (α:ActualOriginalAngleMetricAtlas C)(a:ℝ)(J:ℝ×(ℝ×C)→M)(b:ℝ×C→OrbitSpace H.flow H.outside)
 (back:∀l,ContMDiffOn 𝓘(ℝ,LabelPlane) 𝓘(ℝ,ℝ×ℝ) ∞ (α.chart l).symm (α.chart l).target)
 (js:∀z:ℝ×C,z.1∈Ioo (0:ℝ) a→ContMDiffAt (RModel.prod (RModel.prod 𝓘(ℝ,ℝ×ℝ))) STModel ∞ J (z.1,0,z.2))
 (zero:∀z:ℝ×C,z.1∈Ioo (0:ℝ) a→∃p:H.actualOutsideOpen,p.val=J (z.1,0,z.2) ∧ b z=H.actualOrbitProjection p):
 letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
 ∀(e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel),
   ContMDiffOn CutModel NativeSpaceModel ∞ e e.source→
 ∀(l:C)(z:ℝ×C),z.1∈Ioo 0 a→z.2∈(α.chart l).source→b z∈e.source→
 let c:=originalEndTrueAngularProductRoom α l
 ContDiffAt ℝ ∞ ((e∘b)∘c.symm) (c z):=by
 classical
 letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
 letI:IsManifold CutModel ∞ (OrbitSpace H.flow H.outside):=H.actualOrbitIsManifold
 intro e es l z rz ang be c
 let I:=𝓘(ℝ,ℝ×ℝ);let L:=RModel.prod I;let L₄:=RModel.prod L
 let inject:ℝ×C→ℝ×(ℝ×C):=fun w=>(w.1,0,w.2)
 have ins:ContMDiff L L₄ ∞ inject:=contMDiff_fst.prodMk (contMDiff_const.prodMk contMDiff_snd)
 let O: Set (ℝ×C):={w|w.1∈Ioo (0:ℝ) a}
 have op:IsOpen O:=isOpen_Ioo.preimage continuous_fst
 obtain ⟨p,pz,zeroz⟩:=zero z rz
 let lift:ℝ×C→H.actualOutsideOpen:=fun w=>if h:w∈O then (zero w h).choose else p
 have phys:∀ᶠ w in 𝓝 z,(lift w).val=J (inject w) ∧ b w=H.actualOrbitProjection (lift w):=by
   filter_upwards [op.eventually_mem rz] with w hw
   dsimp only [lift]
   rw [dif_pos hw]
   exact (zero w hw).choose_spec
 have ls:ContMDiffAt L STModel ∞ lift z:=by
   apply (ContMDiffAt.subtypeVal_comp_iff H.actualOutsideOpen lift z).mp
   exact ((js z rz).comp z (ins z)).congr_of_eventuallyEq (phys.mono (fun _ h=>h.1))
 have bs:ContMDiffAt L CutModel ∞ b z:=
   (H.actualOrbitProjection_smooth.contMDiffAt.comp z ls).congr_of_eventuallyEq (phys.mono (fun _ h=>h.2))
 let D:=physicalDegreeRadiusAngleLinear
 have az:z∈c.source:=⟨⟨trivial,ang⟩,trivial⟩
 have ret:c.symm (c z)=z:=c.left_inv az
 have val:D (c z)=(z.1,α.chart l z.2):=D.apply_symm_apply _
 have Dsm:ContDiff ℝ ∞ D:=D.contDiff
 have rsm:ContMDiffAt NativeSpaceModel RModel ∞ (fun w:SpaceModel=>(D w).1) (c z):=
   contMDiffAt_iff_contDiffAt.mpr (contDiff_fst.comp Dsm).contDiffAt
 have asm:ContMDiffAt NativeSpaceModel 𝓘(ℝ,LabelPlane) ∞ (fun w:SpaceModel=>(D w).2) (c z):=
   contMDiffAt_iff_contDiffAt.mpr (contDiff_snd.comp Dsm).contDiffAt
 have target:(D (c z)).2∈(α.chart l).target:=by rw [val];exact (α.chart l).map_source ang
 have inv:ContMDiffAt NativeSpaceModel L ∞ c.symm (c z):=rsm.prodMk
   (((back l).contMDiffAt ((α.chart l).open_target.mem_nhds target)).comp (c z) asm)
 have base:ContMDiffAt L NativeSpaceModel ∞ (e∘b) z:=
   (es.contMDiffAt (e.open_source.mem_nhds be)).comp z bs
 exact contMDiffAt_iff_contDiffAt.mp ((show ContMDiffAt L NativeSpaceModel ∞ (e∘b) (c.symm (c z)) from ret.symm ▸ base).comp (c z) inv)

/-- Actual pure source, universal over the eventual test window, on a
single positive strip; source and orbit coordinates retain the exact marked
zero-time event. This supplies the differentiability input at every candidate
point of every inverse branch, not just at the point being counted. -/
theorem the_original_pure_marked_R20_source_supplies_the_smooth_readings_on_the_entire_positive_branch_windows_of_the_signed_stokes_test
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)(i:edgeComponents R.sectionSet)
 (up:Bool)(ord:∀l∈i.val,l.val.point∈(if up then H.Hplus else H.Hminus))
 (D:PhysicalReferenceForOneOriginalMark R i)(paid:OriginalSameNativeOrdinarySourcePacket R i up D):
 let C:=↥i.val;let Q:=OrbitSpace H.flow H.outside
 letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
 ∃(ch:ChartedSpace (ℝ×ℝ) C)(J:ℝ×(ℝ×C)→M)(a:ℝ),
   letI :ChartedSpace (ℝ×ℝ) C:=ch
   let I:=𝓘(ℝ,ℝ×ℝ)
   0<a ∧ a≤D.use ∧ IsManifold I ∞ C ∧
   NativePureAngleAreaAndItsMovingJacobian H (fun y:C=>y.val.val.point) D.P ∧
   (∀x:↥(Ioo (0:ℝ) D.a)×C,∃hx:J (x.1.val,0,x.2)∈H.outside,D.b x=H.actualOrbitProjection ⟨J (x.1.val,0,x.2),hx⟩) ∧
   ∀(b:ℝ×C→Q),(∀x:↥(Ioo (0:ℝ) D.a)×C,b (x.1.val,x.2)=D.b x)→
   ∀(α:ActualOriginalAngleMetricAtlas C),(∀l,ContMDiffOn 𝓘(ℝ,LabelPlane) I ∞ (α.chart l).symm (α.chart l).target)→
   ∀(e:OpenPartialHomeomorph Q SpaceModel),ContMDiffOn CutModel NativeSpaceModel ∞ e e.source→
   ∀(l:C)(z:ℝ×C),z.1∈Ioo 0 a→z.2∈(α.chart l).source→b z∈e.source→
   let c:=originalEndTrueAngularProductRoom α l
   ContDiffAt ℝ ∞ ((e∘b)∘c.symm) (c z):=by
 classical
 intro C Q
 letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
 obtain ⟨ch,J,a,_,_,_,_,ap,au,man,_,area,_,rb,_,_,_,room,_⟩:=
   the_counted_ordinary_source_has_one_native_strip_with_its_actual_physical_jacobians_and_the_continuous_derivative_of_its_own_height_along_its_own_angular_flow R i up ord D paid
 letI:ChartedSpace (ℝ×ℝ) C:=ch
 letI:IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ C:=man
 refine ⟨ch,J,a,ap,au,man,area,rb,?_⟩
 intro b same α back
 apply the_same_smooth_material_zero_clock_gives_the_true_signed_counting_test_its_frozen_receiving_map_in_every_registered_angular_room H α a J b back
 · intro z hz
   obtain ⟨_,_,_,ds,_,_⟩:=room z.1 hz 0 z.2
   exact ds
 · intro z hz
   let x:↥(Ioo (0:ℝ) D.a)×C:=(⟨z.1,hz.1,hz.2.trans_le (au.trans D.bound)⟩,z.2)
   obtain ⟨hp,eq⟩:=rb x
   exact ⟨⟨J (z.1,0,z.2),hp⟩,rfl,(same x).trans eq⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_smooth_material_zero_clock_gives_the_true_signed_counting_test_its_frozen_receiving_map_in_every_registered_angular_room
#print axioms EMClassification.C30RSeatEnds.the_original_pure_marked_R20_source_supplies_the_smooth_readings_on_the_entire_positive_branch_windows_of_the_signed_stokes_test
