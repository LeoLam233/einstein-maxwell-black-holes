import C30RSeatEndsEveryEntirelyOrdinaryReturningOrbitInTheActuallyAttainedMiddleHasAGenuineOpenGaussianRoomOnItsOwnMaterialsWithExactlyTheMixedComponentsOriginalMultiplier
import C30RSeatEndsTheTrueStationaryOrbitOfEveryDoubleMarkedSectionPointCarriesItsGenuineSmoothOriginReaderToAllOfItsAttainedOrdinaryAngularLabels
import C30RSeatEndsTheSignedMaterialOverlapOfAnAttainedReturningArmReadsTheVerySameSphereCoordinatesOfItsOwnPhysicalBifurcationOriginsInTheOriginalMeasuredEdgeR2
open Set Function Filter Topology
open scoped Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
local notation "Ω" => RealAnglePlane
local notation "A₂" => 𝓘(ℝ,RealAnglePlane)

/-- The original attained region can contain ordinary cut points outside the
particular two arm neighbourhoods selected for gluing. The orbit dichotomy
supplies this missing region WITHOUT stipulating that the cut angle is already
the material angle. -/
theorem every_attained_original_angular_label_of_the_counted_mixed_component_has_a_smooth_physical_origin_and_its_genuine_inverse_reader_in_the_same_measured_edge
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 {P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}{k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel)}
 {U:Set (edgeOf R.sectionSet)}{b:U→H.originalPhysicalSeparatedDoubleSurface}
 (dyn:NativeMixedLabelDynamics R P k U b)(uo:IsOpen U)(ui:∀s y,P s y∈U↔y∈U)
 (orig:∀z:U,∀m:H.originalPhysicalSeparatedDoubleSurface,H.OriginalSignedCutRayOrigin (k z.val).1 (k z.val).2 m.val↔m=b z)
 (carry:∀v:U,∀s,∀z:U,z.val=P s v.val→b z=H.originalDoubleKillingLabel s (b v))
 (c:edgeComponents R.sectionSet)(T a:ℝ)(tp:0<T)(gt:1<a)(fix:∀x∈c.val,P T x=x)
 (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
 (fields:∀z:U,z.val∈c.val→let m:=b z;let p:=m.val.point
   H.originalDoubleKillingLabel T m=m ∧ 2*H.g p (H.framePush T p ((B m).gaugedOutgoing 1)) ((B m).gaugedIncoming 1)=a)
 [ChartedSpace Ω (edgeOf R.sectionSet)][IsManifold A₂ ∞ (edgeOf R.sectionSet)]
 (smooth:∀t,ContMDiff A₂ A₂ ∞ (P t))
 (q:edgeOf R.sectionSet→M)(read:∀z:U,q z.val=(b z).val.point)
 (doubleReader:∀z∈doubleEdgeOf R,witnessedPhysicalAngularReader q z)
 (ord:∀z:edgeOf R.sectionSet,z∉doubleEdgeOf R→witnessedPhysicalAngularReader (fun l:edgeOf R.sectionSet=>l.val.point) z)
 (y:U)(cy:y.val∈c.val):witnessedPhysicalAngularReader q y.val:=by
 classical
 let E:=edgeOf R.sectionSet
 by_cases touch:∃t,P t y.val∈doubleEdgeOf R
 · obtain ⟨t,tn⟩:=touch
   exact the_real_stationary_angular_orbit_of_an_actual_double_mark_transports_its_native_origin_reader_to_every_angle_of_the_orbit_in_the_same_open_material_registry R dyn uo ui carry smooth q read doubleReader y t tn
 let O:=ordinaryActualMarkRoom R
 let f:=fun t:ℝ=>P t y.val
 have fc:Continuous f:=dyn.motion.comp (continuous_id.prodMk continuous_const)
 have cover:range f⊆O true∪O false:=by
   rintro _ ⟨t,rfl⟩
   by_cases h:(f t).val.point∈H.HminusClosed
   · exact Or.inr (fun hp=>touch ⟨t,hp,h⟩)
   · exact Or.inl h
 have op(s:Bool):IsOpen (O s):=(the_two_open_ordinary_parts_of_the_raw_mixed_finite_edge_have_their_own_genuine_smooth_screens_and_every_native_writer_has_a_positive_physical_gram_on_its_whole_target R s).1
 have dis:Disjoint (O true) (O false):=by
   apply Set.disjoint_left.mpr
   intro z hz no
   have phys: z.val.point∈H.Hplus:=(the_two_open_ordinary_parts_of_the_raw_mixed_finite_edge_have_their_own_genuine_smooth_screens_and_every_native_writer_has_a_positive_physical_gram_on_its_whole_target R true).2.1 ⟨z,hz⟩
   exact no phys.1
 have sig:∃u:Bool,∀t,P t y.val∈O u:=by
   rcases (isPreconnected_range fc).subset_or_subset (op true) (op false) dis cover with s|s
   · exact ⟨true,fun t=>s ⟨t,rfl⟩⟩
   · exact ⟨false,fun t=>s ⟨t,rfl⟩⟩
 obtain ⟨up,whole⟩:=sig
 obtain ⟨C,yC,oc,cu,cc,single,inv,arm⟩:=the_actual_material_middle_of_the_returning_mixed_component_supplies_a_genuine_open_original_gaussian_room_around_each_orbit_that_stays_ordinary R dyn uo ui orig c T a tp gt fix B fields up y cy whole
 let z:C:=⟨y.val,yC⟩
 letI :Nonempty C:=⟨z⟩
 obtain ⟨ch,man,W,B',w,N,sheet,ga,move,pack,overlap,_⟩:=arm
 letI :ChartedSpace Ω C:=ch
 letI :IsManifold A₂ ∞ C:=man
 let Q:=if up then H else H.horizonTimeReverse
 let L:=fun v:C=>(v.val.val.point,horizonObserverNormalize (Q.g v.val.val.point) (k v.val).2.2 (W v.val.val.point))
 let κ:=Real.log a/T
 let A:=fun v:C=>(B' T v).1/(a-1)
 let V:=fun u:ℝ×C=>(H.originalCenteredAffinePhase (L u.2) (Real.exp (κ*u.1-w u.2)-A u.2)).1
 let J:=fun (r:ℝ)(v:ℝ×C)=>Q.actualExpBase (V v, r • N v)
 let ht:=fun v:C=>(Real.log (A v)+w v)/κ
 let cut:=fun v:C=>v.val.val.point
 obtain ⟨rows,_,vs,_,_,_,hs,readCut,_⟩:=pack
 have hxs:ContMDiff A₂ RModel ∞ ht:=hs
 have vc:ContMDiff (RModel.prod A₂) STModel ∞ V:=vs
 have cS:ContMDiff A₂ STModel ∞ cut:=by
   have iden:cut=V ∘ (fun v:C=>(ht v,v)):=funext (fun v=>(readCut v).symm)
   rw [iden]
   exact vc.comp (hxs.prodMk contMDiff_id)
 have pos:∀v:Ω,v≠0→0<H.actualOrdinarySectionForm cut z v v:=rows.2.2.2 z
 let e:=oc.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val:C→E)
 have ec(v:C):e v=v.val:=congrFun (oc.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_apply _) v
 have sx:z∈e.source:=by rw [oc.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_source];exact mem_univ _
 have xeq:e z=y.val:=ec z
 have original:=the_genuine_ordinary_angular_immersion_of_either_original_arm_has_both_native_changes_to_the_same_measured_cut_reader R C oc z (ord z.val (single z.val z.property).2) cS.contMDiffAt pos
 let p:=fun v:C=>q v.val
 have actual(v:C):ActualPhysicalOverlapOfTheSameCompletedWedge J κ v (p v):=by
   let u:U:=⟨v.val,cu v.property⟩
   have same:p v=(b u).val.point:=read u
   have sig:=(single v.val v.property)
   rw [same]
   exact overlap v sig.2 sig.1 (b u) ((orig u (b u)).mpr rfl) (fields u (cc v.property)).1
 have own:witnessedPhysicalAngularReader p z:=a_signed_original_material_overlap_at_each_angle_of_an_actual_open_arm_gives_the_original_smooth_screen_and_an_ambient_inverse_reader_of_its_registered_origin J κ p actual z
 have same:q∘e=ᶠ[𝓝 z] p:=Eventually.of_forall (fun v=>congrArg q (ec v))
 have bw:ContMDiffAt A₂ A₂ ∞ e.symm (e z):=xeq.symm ▸ original.2
 exact xeq ▸ a_witnessed_material_origin_on_an_actual_open_arm_has_its_own_smooth_ambient_inverse_in_the_bismoothed_measured_edge e z sx original.1 bw p q own same
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.every_attained_original_angular_label_of_the_counted_mixed_component_has_a_smooth_physical_origin_and_its_genuine_inverse_reader_in_the_same_measured_edge
