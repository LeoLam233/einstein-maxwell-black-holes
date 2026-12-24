import C30RSeatEndsTheCountedOrdinaryZeroTimeReferenceOwnsOneWholePositiveSpacetimeChartAtEveryRealClockAndItsOwnSignedGraphConormalInExactlyTheAngularAreaUsedByTheRecut
import C30RSeatEndsTheActualOneSidedHeightOfTheOriginalSectionHasOneUniformDifferentiableCollarAndTheContinuousDerivativeAlongItsOwnStationaryAngularMotionR2
open Set Filter Function Metric Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

theorem the_counted_ordinary_source_has_one_native_strip_with_its_actual_physical_jacobians_and_the_continuous_derivative_of_its_own_height_along_its_own_angular_flow
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)(c:edgeComponents R.sectionSet)
 (up:Bool)(ord:∀l∈c.val,l.val.point∈(if up then H.Hplus else H.Hminus))
 (D:PhysicalReferenceForOneOriginalMark R c)(paid:OriginalSameNativeOrdinarySourcePacket R c up D):
 let C:=↥c.val
 ∃(ch:ChartedSpace (ℝ×ℝ) C)(J:ℝ×(ℝ×C)→M)(a:ℝ),
   letI:ChartedSpace (ℝ×ℝ) C:=ch
   let I:=𝓘(ℝ,ℝ×ℝ);let I₄:=RModel.prod (RModel.prod I)
   let v:=fun z:ℝ×C=>deriv (fun s:ℝ=>D.h (z.1,D.P.eval s z.2)) 0
   let U:Set (ℝ×C):={z|z.1∈Ioo (0:ℝ) a}
   (∀z∈U,ContMDiffAt (RModel.prod I) RModel 1 D.h z) ∧ ContinuousOn D.h U ∧ ContinuousOn v U ∧
   (∀z∈U,HasDerivAt (fun s=>D.h (z.1,D.P.eval s z.2)) (v z) 0) ∧
   0<a ∧ a≤D.use ∧ IsManifold I ∞ C ∧
   ContMDiff (RModel.prod I) I ∞ (fun w:ℝ×C=>D.P.eval w.1 w.2) ∧
   NativePureAngleAreaAndItsMovingJacobian H (fun y:C=>y.val.val.point) D.P ∧
   (∀y:C,let e:=chartAt (ℝ×ℝ) y;∃k:ℝ×(ℝ×ℝ)→ℝ,
       ContDiffAt ℝ ∞ k (0,e y) ∧ ∀ᶠ z:ℝ×C in 𝓝 (0,y),0<z.1→D.h z=k (z.1,e z.2)) ∧
   (∀z:↥(Ioo (0:ℝ) D.a)×C,∃hx:J (z.1.val,0,z.2)∈H.outside,D.b z=H.actualOrbitProjection ⟨J (z.1.val,0,z.2),hx⟩) ∧
   (∀z:↥(Ioo (0:ℝ) D.a)×C,(D.g z).val=J (z.1.val,D.h (z.1.val,z.2),z.2)) ∧
   (∀r∈Ioo (0:ℝ) a,∀w:ℝ×C,J (r,w)∈H.outside) ∧
   (∀r∈Ioo (0:ℝ) a,∀s (w:ℝ×C), J (r,w.1+s,D.P.eval s w.2)=H.flow.eval (orientedStationaryTime up s) (J (r,w))) ∧
   (∀r∈Ioo (0:ℝ) a,∀t:ℝ,∀y:C,let z:=(r,t,y);∃f:OpenPartialHomeomorph (ℝ×(ℝ×C)) M,z∈f.source ∧
      J=ᶠ[𝓝 z] f ∧ ContMDiffAt I₄ STModel ∞ J z ∧ ContMDiffAt STModel I₄ ∞ f.symm (J z) ∧
      Injective (mfderiv I₄ STModel J z)) ∧
   ∀z:ℝ×C,z.1∈Ioo 0 a → originalOrdinaryFourFrameFiniteConormalAtRealHeight R c up J D.h z:=by
 classical
 intro C
 obtain ⟨ch,J,a,ap,as_,man,ps,angle,native,rb,rg,doc,act,room,sign⟩:=the_same_counted_pure_zero_time_material_reference_has_its_native_angular_area_all_real_spacetime_inverses_and_signed_conormal_of_the_original_section_on_one_positive_strip R c up ord D paid
 letI :ChartedSpace (ℝ×ℝ) C:=ch
 letI :IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ C:=man
 letI:T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
 obtain ⟨l,lc⟩:=c.property
 letI:CompactSpace C:=isCompact_iff_compactSpace.mp (lc ▸ ((H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 l).2.1)
 obtain ⟨η,ep,hs,cont,vc,der⟩:=the_positive_ordinary_material_height_has_one_uniform_native_C1_strip_and_its_own_continuous_true_angular_orbit_derivative D.h D.P.eval D.P.zero ps native
 let s:=min a η
 have sa:s≤a:=min_le_left _ _
 have se:s≤η:=min_le_right _ _
 have sub:{z:ℝ×C|z.1∈Ioo 0 s}⊆{z|z.1∈Ioo 0 η}:=fun z hz=>⟨hz.1,hz.2.trans_le se⟩
 refine ⟨ch,J,s,fun z hz=>hs z (sub hz),cont.mono sub,vc.mono sub,fun z hz=>der z (sub hz),
   lt_min ap ep,sa.trans as_,man,ps,angle,native,rb,rg,?_,?_,?_,?_⟩
 · exact fun r hr=>doc r ⟨hr.1,hr.2.trans_le sa⟩
 · exact fun r hr=>act r ⟨hr.1,hr.2.trans_le sa⟩
 · exact fun r hr=>room r ⟨hr.1,hr.2.trans_le sa⟩
 · exact fun z hz=>sign z ⟨hz.1,hz.2.trans_le sa⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_counted_ordinary_source_has_one_native_strip_with_its_actual_physical_jacobians_and_the_continuous_derivative_of_its_own_height_along_its_own_angular_flow
