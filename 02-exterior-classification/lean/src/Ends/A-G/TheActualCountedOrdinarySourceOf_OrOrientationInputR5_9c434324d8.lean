import C30RSeatEndsTheTruePositiveSignedMaterialFourFrameAndItsOriginalSectionGraphPayEveryGeometricReadOfTheSameNormalizedStokesTestAtEveryRepresentedSourcePointR5
import C30RSeatEndsTheSignedReceivingTestReadsTheSmoothZeroClockProjectionOfTheActualMaterialTubeInEveryOneOfItsRegisteredMovingAngleCharts
open Set Filter Function MeasureTheory Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic Tod3.SpinClifford
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

set_option maxHeartbeats 1400000 in
/-- The original ordinary source in either horizon orientation supplies all
the local material prices of the actual normalized unit-degree computation.
The arbitrary total extensions below merely name the same old section and
the same angle/time function on the true positive strip. -/
theorem the_actual_ordinary_R20_reference_in_either_direction_pays_its_own_complete_geometric_four_frame_prices_of_the_original_signed_test_at_every_represented_point
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)(i:edgeComponents R.sectionSet)
 (up:Bool)(ord:∀l∈i.val,l.val.point∈(if up then H.Hplus else H.Hminus))
 (D:PhysicalReferenceForOneOriginalMark R i)(paid:OriginalSameNativeOrdinarySourcePacket R i up D):
 let C:=↥i.val;let Q:=OrbitSpace H.flow H.outside
 letI :ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
 ∃(ch:ChartedSpace (ℝ×ℝ) C)(J:ℝ×(ℝ×C)→M)(a:ℝ),letI:ChartedSpace (ℝ×ℝ) C:=ch
   0<a ∧ a≤D.use ∧ IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ C ∧
   NativePureAngleAreaAndItsMovingJacobian H (fun y:C=>y.val.val.point) D.P ∧
   ContMDiff (RModel.prod 𝓘(ℝ,ℝ×ℝ)) 𝓘(ℝ,ℝ×ℝ) ∞ (fun w:ℝ×C=>D.P.eval w.1 w.2) ∧
   (∀z:↥(Ioo (0:ℝ) D.a)×C,(D.g z).val=J (z.1.val,D.h (z.1.val,z.2),z.2)) ∧
   ContinuousOn (fun z:ℝ×C=>J (z.1,D.h z,z.2)) {z|z.1∈Ioo (0:ℝ) a} ∧
   ContinuousOn D.h {z|z.1∈Ioo (0:ℝ) a} ∧
   ContinuousOn (fun z:ℝ×C=>deriv (fun s:ℝ=>D.h (z.1,D.P.eval s z.2)) 0) {z|z.1∈Ioo (0:ℝ) a} ∧
   (∀z:ℝ×C,z.1∈Ioo 0 a→HasDerivAt (fun s:ℝ=>D.h (z.1,D.P.eval s z.2)) (deriv (fun s:ℝ=>D.h (z.1,D.P.eval s z.2)) 0) 0) ∧
   (∀(b:ℝ×C→Q),(∀u:↥(Ioo (0:ℝ) D.a)×C,b (u.1.val,u.2)=D.b u)→
    ∀(α:ActualOriginalAngleMetricAtlas C),(∀l,ContMDiffOn 𝓘(ℝ,LabelPlane) 𝓘(ℝ,ℝ×ℝ) ∞ (α.chart l).symm (α.chart l).target)→
    ∀(e:OpenPartialHomeomorph Q SpaceModel),ContMDiffOn CutModel NativeSpaceModel ∞ e e.source→
    ∀(l:C)(z:ℝ×C),z.1∈Ioo 0 a→z.2∈(α.chart l).source→b z∈e.source→
      let c:=originalEndTrueAngularProductRoom α l;ContDiffAt ℝ ∞ ((e∘b)∘c.symm) (c z)) ∧
   ∀(r:↥(Ioo (0:ℝ) D.a)),r.val<a→∀(q:Q)(B₀ A:ActualSpatialMetricAtlas R.sectionSet)(O:Set R.sectionSet),
   IsOpen O → realSignedStokesAtlasesReadTheirOwnSpacetimeSection R B₀ A→
   ∀(e:OpenPartialHomeomorph Q SpaceModel)(K:Set SpaceModel)
    (α:ActualOriginalAngleMetricAtlas C)(b:ℝ×C→Q)
    (T:∀j:↥{z:ℝ×C|z.1∈Ioo 0 r.val ∧ b z=q},OriginalReferenceInverseRead α b e K 0 r.val)
    (G:ℝ×C→R.sectionSet)(h v:ℝ×C→ℝ),
   (∀l,ContMDiffOn 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,LabelPlane) ∞ (α.chart l) (α.chart l).source)→
   (∀l,ContMDiffOn 𝓘(ℝ,LabelPlane) 𝓘(ℝ,ℝ×ℝ) ∞ (α.chart l).symm (α.chart l).target)→
   (∀z:↥(Ioo (0:ℝ) D.a)×C,b (z.1.val,z.2)=D.b z)→
   (∀x:↥(Ioo (0:ℝ) D.a)×C,x.1.val<r.val→(G (x.1.val,x.2)).val=D.g x ∧ h (x.1.val,x.2)=D.h (x.1.val,x.2) ∧
       v (x.1.val,x.2)=deriv (fun s:ℝ=>D.h (x.1.val,D.P.eval s x.2)) 0)→
   (∀x:↥(Ioo (0:ℝ) D.a)×C,x.1.val<r.val→D.b x∈e.symm '' K→∃j,(x.1.val,x.2)∈(T j).T.source)→
   originalSingleGeometricReadAtRepresentedMaterialPoints R D r q B₀ A O e K α b T G h v:=by
 classical
 intro C Q
 letI :ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
 obtain ⟨ch,J,a,hs,hc,vc,dh,ap,au,man,ps,area,_,rb,rg,doc,act,room,finite⟩:=
   the_counted_ordinary_source_has_one_native_strip_with_its_actual_physical_jacobians_and_the_continuous_derivative_of_its_own_height_along_its_own_angular_flow R i up ord D paid
 letI :ChartedSpace (ℝ×ℝ) C:=ch
 letI :IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ C:=man
 refine ⟨ch,J,a,ap,au,man,area,ps,rg,?_,hc,vc,dh,?_,?_⟩
 · intro z hz
   obtain ⟨_,_,_,jc,_,_⟩:=room z.1 hz (D.h z) z.2
   have outer:Tendsto J (𝓝 (z.1,D.h z,z.2)) (𝓝 (J (z.1,D.h z,z.2))):=jc.continuousAt.tendsto
   have inner:Tendsto (fun w:ℝ×C=>(w.1,D.h w,w.2)) (𝓝[{w:ℝ×C|w.1∈Ioo (0:ℝ) a}] z) (𝓝 (z.1,D.h z,z.2)):=
     continuous_fst.continuousWithinAt.prodMk ((hc z hz).prodMk continuous_snd.continuousWithinAt)
   exact outer.comp inner
 · intro b wr α back
   apply the_same_smooth_material_zero_clock_gives_the_true_signed_counting_test_its_frozen_receiving_map_in_every_registered_angular_room H α a J b back
   · intro z zr
     obtain ⟨_,_,_,ds,_,_⟩:=room z.1 zr 0 z.2;exact ds
   · intro z zr
     let u:↥(Ioo (0:ℝ) D.a)×C:=(⟨z.1,zr.1,zr.2.trans_le (au.trans D.bound)⟩,z.2)
     obtain ⟨p,eq⟩:=rb u
     exact ⟨⟨_,p⟩,rfl,(wr u).trans eq⟩
 intro r ra q B₀ A O oo atlases e K α b T G h v fw bk written same capture
 let ξ:=orientedStationaryTime up 1
 have ξs(s:ℝ):orientedStationaryTime up s=ξ*s:=by cases up <;> simp [ξ,orientedStationaryTime]
 have ξu:ξ*ξ=1:=by cases up <;> norm_num [ξ,orientedStationaryTime]
 let within:={z:ℝ×C|z.1∈Ioo (0:ℝ) r.val}
 have op:IsOpen within:=isOpen_Ioo.preimage continuous_fst
 have wide(z:ℝ×C)(rz:z.1∈Ioo 0 r.val):z.1∈Ioo 0 a:=⟨rz.1,rz.2.trans ra⟩
 let src(z:ℝ×C)(rz:z.1∈Ioo 0 r.val):↥(Ioo (0:ℝ) D.a)×C:=(⟨z.1,rz.1,rz.2.trans r.property.2⟩,z.2)
 have read(z:ℝ×C)(rz:z.1∈Ioo 0 r.val):h z=D.h z:=(same (src z rz) rz.2).2.1
 apply a_real_stationary_material_tube_with_its_actual_old_section_height_and_physical_clock_sign_pays_every_local_four_frame_of_the_same_registered_normalized_R20_test R D r (ra.trans_le au) q B₀ A O oo atlases e K α b T G h v J ξ ξu fw bk written
 · intro z zr;exact ⟨(same z zr).1,(same z zr).2.1⟩
 · intro z rz
   obtain ⟨hp,eq⟩:=rb (src z rz)
   exact ⟨⟨_,hp⟩,rfl,(written (src z rz)).trans eq⟩
 · intro z rz
   rw [read z rz]
   exact (congrArg Subtype.val (same (src z rz) rz.2).1).trans (rg (src z rz))
 · exact fun t ht=>doc t ⟨ht.1,ht.2.trans ra⟩
 · intro t ht s w;rw [←ξs];exact act t ⟨ht.1,ht.2.trans ra⟩ s w
 · exact ps
 · intro z rz
   exact (hs z (wide z rz)).congr_of_eventuallyEq ((op.eventually_mem rz).mono (fun w hw=>read _ hw))
 · intro z rz
   rw [(same (src z rz) rz.2).2.2]
   exact (dh z (wide z rz)).congr_of_eventuallyEq (Eventually.of_forall (fun s:ℝ=>read (z.1,D.P.eval s z.2) rz))
 · intro u hu t y
   obtain ⟨f,inside,eq,ds,bs,_⟩:=room u ⟨hu.1,hu.2.trans ra⟩ t y
   exact ⟨f,inside,eq,ds,bs⟩
 · intro z rz j w ds line
   rw [read z rz] at line ⊢
   exact Or.inl (the_actual_finite_old_conormal_keeps_its_strict_physical_time_column_in_every_written_frame_of_the_same_entered_material_chart R i up J D.h z (finite _ (wide z rz)) j w ds line)
 · exact capture
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_ordinary_R20_reference_in_either_direction_pays_its_own_complete_geometric_four_frame_prices_of_the_original_signed_test_at_every_represented_point
