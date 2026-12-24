import C30RSeatEndsTheActualPositiveAngularPeriodOfAWhollyAttainedCountedReferencePaysItsOwnConstantNonzeroPhysicalNormalRateAndASmoothFiniteTimeGaugeAtEveryOriginalMarkR4
import C30RSeatEndsTheFullyReachedAndOrdinaryComponentsUseTheSameExactOriginAtlasAsThePartlyMissingComponentsToGiveOnePhysicalReferenceRosterAndTheOriginalCompactExcludedCoreR2
open Set Function Filter Topology MeasureTheory
open scoped Topology Manifold ContDiff Interval
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- A return is measured on the original labelled section.  On a wholly
attained genuine component it is a return of the action stored in the
very same counting packet, because both are carried by the identical
injective physical-origin map. No separately normalized action is chosen. -/
theorem the_actual_zero_time_reference_of_a_wholly_attained_counted_component_uses_exactly_the_original_measured_angular_action_at_every_real_time
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}{k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel)}
 {U:Set (edgeOf R.sectionSet)}{b:U→H.originalPhysicalSeparatedDoubleSurface}
 (dyn:NativeMixedLabelDynamics R F k U b)
 (ui:∀s y,F s y∈U↔y∈U)
 (act:∀u:U,∀s,∀z:U,z.val=F s u.val→b z=H.originalDoubleKillingLabel s (b u))
 (c:edgeComponents R.sectionSet)(contained:c.val⊆U)
 (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
 (D:PhysicalReferenceForOneOriginalMark R c)
 (reg:OriginalAttainedMarkedPhysicalCountingSource R c (fun y:↥c.val=>b ⟨y.val,contained y.property⟩) B D):
 let φ:=fun y:↥c.val=>b ⟨y.val,contained y.property⟩
 IsOpenEmbedding φ ∧ IsCompact (range φ) ∧ IsConnected (range φ) ∧
 ∀s y,(D.P.eval s y).val=F s y.val:=by
 classical
 intro φ
 let i:=fun y:↥c.val=>(⟨y.val,contained y.property⟩:U)
 obtain ⟨l,cl⟩:=c.property
 obtain ⟨oc,cc,cn⟩:=(H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 l
 have cO:IsClopen c.val:=cl ▸ oc
 have cK:IsCompact c.val:=cl ▸ cc
 have cC:IsConnected c.val:=cl ▸ cn.1
 letI :CompactSpace ↥c.val:=isCompact_iff_compactSpace.mp cK
 letI :ConnectedSpace ↥c.val:=isConnected_iff_connectedSpace.mp cC
 have io:IsOpenMap i:=by
   intro V vO
   have same:i '' V=(Subtype.val:U→edgeOf R.sectionSet) ⁻¹' ((Subtype.val:↥c.val→edgeOf R.sectionSet) '' V):=by
     ext y;constructor
     · rintro ⟨x,h,rfl⟩;exact ⟨x,h,rfl⟩
     · rintro ⟨x,h,hv⟩;exact ⟨x,h,Subtype.ext hv⟩
   rw [same];exact (cO.isOpen.isOpenMap_subtype_val V vO).preimage continuous_subtype_val
 have ie:IsOpenEmbedding i:=IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_subtype_val.subtype_mk _) (fun _ _ e=>Subtype.ext (congrArg (Subtype.val:U→edgeOf R.sectionSet) e)) io
 have be:IsOpenEmbedding b:=IsOpenEmbedding.of_continuous_injective_isOpenMap dyn.continuousOrigin dyn.originInjective dyn.originOpen
 have emb:IsOpenEmbedding φ:=be.comp ie
 refine ⟨emb,isCompact_range emb.continuous,isConnected_range emb.continuous,?_⟩
 obtain ⟨_,_,_,_,_,_,_,P,_,_,_,_,peq,_,_,_,_,a,_⟩:=reg
 intro s y
 let z:U:=⟨F s y.val,(ui s y.val).mpr (contained y.property)⟩
 have left:b (i (D.P.eval s y))=H.originalDoubleKillingLabel s (b (i y)):=by rw [peq];exact a s y
 have right:b z=H.originalDoubleKillingLabel s (b (i y)):=act (i y) s z rfl
 exact congrArg (Subtype.val:U→edgeOf R.sectionSet) (dyn.originInjective (left.trans right.symm))

/-- The same common measured period determines one positive physical
surface gravity and both reciprocal normal eigenvalues on the whole
component.  This is the zero-time reference of the original count. -/
theorem each_wholly_attained_reference_of_the_one_measured_section_really_has_the_same_positive_angular_return_and_a_unique_leg_independent_normal_multiplier
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 (x:SpaceModel)(xR:H.R<‖x‖)
 {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}{k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel)}
 {U:Set (edgeOf R.sectionSet)}{b:U→H.originalPhysicalSeparatedDoubleSurface}
 (dyn:NativeMixedLabelDynamics R F k U b)(ui:∀s y,F s y∈U↔y∈U)
 (act:∀u:U,∀s,∀z:U,z.val=F s u.val→b z=H.originalDoubleKillingLabel s (b u))
 (c:edgeComponents R.sectionSet)(contained:c.val⊆U)
 (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
 (D:PhysicalReferenceForOneOriginalMark R c)
 (reg:OriginalAttainedMarkedPhysicalCountingSource R c (fun y:↥c.val=>b ⟨y.val,contained y.property⟩) B D)
 (T:ℝ)(tp:0<T)(period:∀y∈c.val,F T y=y):
 let φ:=fun y:↥c.val=>b ⟨y.val,contained y.property⟩
 (∀y,D.P.eval T y=y) ∧
 ∃a:ℝ,1<a ∧ 0<Real.log a/T ∧ ∀y,∀u:ℝ,0<u→
 let m:=φ y;let q:=m.val.point;let L:=H.framePush T q
 L ((B m).gaugedOutgoing u)=a • (B m).gaugedOutgoing u ∧
 L ((B m).gaugedIncoming u)=a⁻¹ • (B m).gaugedIncoming u ∧
 2*H.g q (L ((B m).gaugedOutgoing u)) ((B m).gaugedIncoming u)=a:=by
 intro φ
 obtain ⟨emb,_,kn,eq⟩:=the_actual_zero_time_reference_of_a_wholly_attained_counted_component_uses_exactly_the_original_measured_angular_action_at_every_real_time R dyn ui act c contained B D reg
 have hit(y:↥c.val):D.P.eval T y=y:=Subtype.ext ((eq T y).trans (period y.val y.property))
 obtain ⟨_,a,gt,price⟩:=a_positive_angular_return_of_the_same_wholly_attained_counted_end_has_one_mark_and_gauge_independent_strictly_expanding_normal_multiplier R x xR c φ emb.isOpen_range kn B D reg T tp hit
 exact ⟨hit,a,gt,div_pos (Real.log_pos gt) tp,price⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_zero_time_reference_of_a_wholly_attained_counted_component_uses_exactly_the_original_measured_angular_action_at_every_real_time
#print axioms EMClassification.C30RSeatEnds.each_wholly_attained_reference_of_the_one_measured_section_really_has_the_same_positive_angular_return_and_a_unique_leg_independent_normal_multiplier
