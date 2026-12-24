import C30RSeatEndsOneActualPositiveAngularPeriodAndThePhysicalCentralInversePropagateTheSameSignedFourDimensionalRoomAlongEveryFinitePointOfBothMaterialNullAxesR2
import C30RSeatEndsTheCanonicalSpacetimeExponentialAtEveryTrueSignedMaterialMiddlePointRespectsTheEntireActualStationaryActionAndTheFixedAngularPeriodActsDiagonallyOnBothFiniteAxesR3
import C30RSeatEndsTheEntireBalancedReferenceOfThePartlyMissingOriginalComponentRetainsItsTwoObservedPhysicalMiddleNormalsAndTheSameOldOrdinaryArmGraphs
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- These are the actual old orbit labels, and the compact body is
allowed to contain only a piece of the original bifurcation surface. -/
theorem the_open_reached_middle_of_the_same_marked_component_recognizes_its_true_origins_and_paid_signed_rooms_everywhere_on_both_finite_axes
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)(c:edgeComponents R.sectionSet)
 (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel))
 (U:Set (edgeOf R.sectionSet))(b:U→H.originalPhysicalSeparatedDoubleSurface)(dyn:NativeMixedLabelDynamics R P k U b)
 (origin:∀y:U,∀n:H.originalPhysicalSeparatedDoubleSurface,H.OriginalSignedCutRayOrigin (k y.val).1 (k y.val).2 n.val↔n=b y)
 (W:Set ↥c.val)(wo:IsOpen W)(wu:closure W⊆Subtype.val ⁻¹' U)
 (K:Set H.originalPhysicalSeparatedDoubleSurface)
 (onK:∀m,m∈K↔∃y:↥c.val,y∈closure W ∧ ∃e:y.val∈U,b ⟨y.val,e⟩=m)
 (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)(h:H.originalPhysicalSeparatedDoubleSurface→ℝ)
 (hp:∀m,0<h m)(T a:ℝ)(gt:1<a)
 (fixed:∀z:U,z.val∈c.val→let m:=b z;let p:=m.val.point
     H.originalDoubleKillingLabel T m=m ∧ ∀u:ℝ,0<u→
        H.framePush T p ((B m).gaugedOutgoing u)=a • (B m).gaugedOutgoing u ∧
        H.framePush T p ((B m).gaugedIncoming u)=a⁻¹ • (B m).gaugedIncoming u ∧
        2*H.g p (H.framePush T p ((B m).gaugedOutgoing u)) ((B m).gaugedIncoming u)=a)
 (square:let X:=H.originalPhysicalSeparatedDoubleSurface;let q:=fun m:X=>m.val.point
     let phase:=originalCornerNormalPhase q (fun m=>(B m).gaugedOutgoing (h m)) (fun m=>(B m).gaugedIncoming (h m))
     let J:=fun z:ℝ×ℝ×X=>H.actualExpBase (phase z.2.2 z.1 z.2.1)
     ∃δ>0,∀m∈K,∀u v:ℝ,|u|<δ→|v|<δ→MaterialRoomAt J (u,v,m)):
 let X:=H.originalPhysicalSeparatedDoubleSurface;let q:=fun m:X=>m.val.point
 let i:=fun m:↥W=>b ⟨m.val.val,wu (subset_closure m.property)⟩
 let phase:=originalCornerNormalPhase q (fun m=>(B m).gaugedOutgoing (h m)) (fun m=>(B m).gaugedIncoming (h m))
 IsOpenEmbedding i ∧
 (∀m:↥W,H.OriginalSignedCutRayOrigin (k m.val.val).1 (k m.val.val).2 (i m).val ∧
    (m.val.val.val.point∈H.HplusClosed∩H.HminusClosed→(i m).val=m.val.val.val)) ∧
 (∀m∈K,H.flow.eval T (q m)=q m ∧ H.framePush T (q m) ((B m).gaugedOutgoing (h m))=a • (B m).gaugedOutgoing (h m) ∧
     H.framePush T (q m) ((B m).gaugedIncoming (h m))=a⁻¹ • (B m).gaugedIncoming (h m)) ∧
 (∀u v:ℝ,u*v=0→∀m:↥W,MaterialRoomAt (fun z:ℝ×ℝ×↥W=>H.actualExpBase (phase (i z.2.2) z.1 z.2.1)) (u,v,m)):=by
 classical
 intro X q i phase
 obtain ⟨l,eq⟩:=c.property
 have co:IsOpen c.val:=eq ▸ ((H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 l).1.isOpen
 let E:=edgeOf R.sectionSet
 let j:=fun y:↥W=>y.val.val
 let jU:=fun y:↥W=>(⟨j y,wu (subset_closure y.property)⟩:U)
 have je:IsOpenEmbedding j:=co.isOpenEmbedding_subtypeVal.comp wo.isOpenEmbedding_subtypeVal
 have jopen:IsOpenMap jU:=by
   intro V vo
   have same:jU '' V=(Subtype.val:U→E) ⁻¹' (j '' V):=by
     ext z;constructor
     · rintro ⟨x,h,rfl⟩;exact ⟨x,h,rfl⟩
     · rintro ⟨x,h,H⟩;exact ⟨x,h,Subtype.ext H⟩
   rw [same];exact (je.isOpenMap V vo).preimage continuous_subtype_val
 have jue:IsOpenEmbedding jU:=IsOpenEmbedding.of_continuous_injective_isOpenMap (je.continuous.subtype_mk _) (fun _ _ e=>je.injective (congrArg (Subtype.val:U→E) e)) jopen
 have oe:IsOpenEmbedding i:=(IsOpenEmbedding.of_continuous_injective_isOpenMap dyn.continuousOrigin dyn.originInjective dyn.originOpen).comp jue
 have field(m:X)(hm:m∈K):H.flow.eval T (q m)=q m ∧ H.framePush T (q m) ((B m).gaugedOutgoing (h m))=a • (B m).gaugedOutgoing (h m) ∧ H.framePush T (q m) ((B m).gaugedIncoming (h m))=a⁻¹ • (B m).gaugedIncoming (h m):=by
   obtain ⟨y,_,yu,e⟩:=(onK m).mp hm
   subst m
   let z:U:=⟨y.val,yu⟩
   obtain ⟨p,vec⟩:=fixed z y.property
   have v:=vec (h (b z)) (hp _)
   exact ⟨congrArg q p,v.1,v.2.1⟩
 refine ⟨oe,?_,field,?_⟩
 · intro m
   let z:=jU m
   refine ⟨(origin z (b z)).mpr rfl,?_⟩
   intro db
   obtain ⟨A,atA⟩:=(dyn.mark z.val).2.2.1 db
   let d:X:=⟨z.val.val,db⟩
   have rel:H.OriginalSignedCutRayOrigin (k z.val).1 (k z.val).2 d.val:=by
     rw [(dyn.mark z.val).2.1.mpr db.1,atA]
     exact ⟨db,A,H.original_same_oriented_affine_generator_is_an_equivalence_on_actual_physical_phases.refl _⟩
   exact congrArg Subtype.val ((origin z d).mp rel).symm
 · let JJ:=fun z:ℝ×ℝ×X=>H.actualExpBase (phase z.2.2 z.1 z.2.1)
   have ct(s:ℝ):Continuous (H.flow.eval s):=H.flow_smooth.continuous.comp (continuous_const.prodMk continuous_id)
   let Φ:M≃ₜM:=
     { toFun:=H.flow.eval T
       invFun:=H.flow.eval (-T)
       left_inv:=fun y=>by rw [←H.flow.add,neg_add_cancel,H.flow.zero]
       right_inv:=fun y=>by rw [←H.flow.add,add_neg_cancel,H.flow.zero]
       continuous_toFun:=ct T
       continuous_invFun:=ct (-T) }
   have member(m:↥W):i m∈K:=(onK _).mpr ⟨m.val,subset_closure m.property,wu (subset_closure m.property),rfl⟩
   have law(x y:ℝ)(m:↥W):JJ (a*x,a⁻¹*y,i m)=Φ (JJ (x,y,i m)):=by
     have atMark:=field (i m) (member m)
     exact (the_actual_positive_angular_return_on_one_reached_original_mark_moves_its_entire_signed_normal_exponential_by_the_measured_reciprocal_scale H B h (i m) T a atMark.1 atMark.2 x y).2
   obtain ⟨ε,ep,rooms⟩:=square
   exact a_single_true_reciprocal_return_on_the_original_open_angular_marks_and_their_genuine_central_inverse_give_the_full_signed_room_at_all_finite_amplitudes_of_both_axes i oe JJ Φ a gt law
     (fun m=>rooms _ (member m) 0 0 (by simpa only [abs_zero] using ep) (by simpa only [abs_zero] using ep))
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_open_reached_middle_of_the_same_marked_component_recognizes_its_true_origins_and_paid_signed_rooms_everywhere_on_both_finite_axes
