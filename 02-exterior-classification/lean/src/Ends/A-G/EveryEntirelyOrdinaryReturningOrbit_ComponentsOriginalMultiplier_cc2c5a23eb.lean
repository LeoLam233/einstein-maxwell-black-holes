import C30RSeatEndsTheSameCommonPeriodCoversEveryMissingOriginByAnInvariantOpenOrdinaryBandWhoseActualMaximalGeneratorsEachHaveTheirTrueAdvancingAffineModelR3
import C30RSeatEndsTheTruePeriodOnEachGenuineMixedComponentWithMissingOriginsHasOneCommonStrictPhysicalBoostAndItsRealAffineHalfRaysHaveThatSameLogarithmicClockR3
import C30RSeatEndsEveryAttainedPartOfTheOriginalPartlyMissingComponentUsesTheSameSmoothPhysicalCornerChartAsItsActualCompletedGaussianFieldsR5
import C30RSeatEndsEveryMaterialPointFixedByTheCommonOriginalLabelPeriodHasStrictlyExpandingOutgoingAndReciprocallyContractingIncomingPhysicalNormalR3
import C30RSeatEndsActualReturnModels
open Set Function Filter Topology
open scoped Manifold Topology ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

private theorem material_orbit_self_pays_its_actual_ordinary_return_read
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    {P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}{k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel)}
    {U:Set (edgeOf R.sectionSet)}{b:U→H.originalPhysicalSeparatedDoubleSurface}
    (dyn:NativeMixedLabelDynamics R P k U b)(up:Bool)(y:edgeOf R.sectionSet)(T:ℝ)(tp:0<T)
    (ret:P T y=y)(pure:∀s,(P s y).val.point∈(if up then H.Hplus else H.Hminus)):
    OriginalAdvancingPeriodRead H up (k y).2 T:=by
  classical
  let E:=edgeOf R.sectionSet
  let f:=fun s:ℝ=>P s y
  let K:=range f
  have fc:Continuous f:=dyn.motion.comp (continuous_id.prodMk continuous_const)
  have periodic:Function.Periodic f T:=by intro t;change P (t+T) y=P t y;rw [dyn.add,ret]
  have compact:IsCompact K:=by change IsCompact (range f);rw [←periodic.image_Icc tp 0];exact isCompact_Icc.image fc
  have ky:y∈K:=⟨0,dyn.zero y⟩
  have inv(t:ℝ)(z:K):P t z.val∈K:=by
    obtain ⟨s,h⟩:=z.property;exact ⟨t+s,(dyn.add t s y).trans (congrArg (P t) h)⟩
  have sign(z:E)(hz:z∈K):z.val.point∈(if up then H.Hplus else H.Hminus):=by obtain ⟨u,rfl⟩:=hz;exact pure u
  let FF:=fun (s:ℝ)(z:K)=>(⟨P s z.val,inv s z⟩:K)
  let Z:=fun z:K=>(k z.val).2
  let o:K:=⟨y,ky⟩
  obtain ⟨read,_,_,zero,grp,paid,base,A,positive,adv⟩:=
    the_actual_global_mixed_action_on_any_compact_invariant_ordinary_sign_set_has_its_unique_physical_affine_reads_and_uniform_strict_advance R P dyn.motion dyn.zero dyn.add k dyn.mark (fun s z=>(dyn.realizes s z (P s z)).mpr rfl) K compact inv up sign
  have hit:FF T o=o:=Subtype.ext ret
  let s:=orientedStationaryTime up T
  obtain ⟨drift,_,bij,phys,_⟩:=
    even_the_first_angular_return_strictly_advances_the_true_affine_generator_on_a_compact_invariant_ordinary_set H up Z FF read zero grp paid base A positive adv o T tp hit
  have past:P (-T) y=y:=by calc
    _=P (-T) (P T y):=by rw [ret]
    _=y:=by rw [←dyn.add,neg_add_cancel,dyn.zero]
  have back:FF (-s) o=o:=by
    apply Subtype.ext
    change P (-(orientedStationaryTime up T)) y=y
    cases up <;> simp only [orientedStationaryTime,Bool.false_eq_true,ite_false,ite_true,neg_neg] <;> assumption
  have raw:=paid s o
  change ActualAffineRead H (Z o) (H.stationaryPhase s (Z (FF (-s) o))) (read s o) ∧
    (∀u,ActualAffineRead H (Z o) (H.stationaryPhase s (Z (FF (-s) o))) u→u=read s o) at raw
  rw [back] at raw
  exact ⟨read s o,drift,raw.1.2.1,raw.1,raw.2,bij,phys,
    a_genuine_advancing_return_on_an_original_maximal_affine_ray_produces_its_entire_translation_or_dilation_model_and_onto_physical_period_clock H (Z o) (read s o) raw.1.2.1 drift bij T tp⟩

private theorem originalMixedLiveFuture(H:ClassificationInput (M:=M) (S:=S)) : IsOpen (chronoFuture H.g H.timeDirection H.saturatedEnd) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨q,hq,clock⟩
  exact Filter.mem_of_superset ((chronologyActualPoint_futureOpen H.g H.g_smooth H.lorentz H.timeDirection
    H.direction_continuous H.timelike_direction q).mem_nhds clock) (fun x hx=>⟨q,hq,hx⟩)

private theorem originalMixedSignNonDouble {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
    {k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel)} (mk:H.IntrinsicMixedFiniteSectionMark (edgeOf R.sectionSet) k)
    (l:edgeOf R.sectionSet)(up:Bool)(h:l.val.point∈(if up then H.Hplus else H.Hminus)) :
    (k l).1=up ∧ l.val.point∉H.HplusClosed∩H.HminusClosed := by
  cases up
  · have op:IsOpen (chronoPast H.g H.timeDirection H.saturatedEnd):=H.horizonTimeReverse_chronoFuture ▸ originalMixedLiveFuture H.horizonTimeReverse
    have no:l.val.point∉H.HplusClosed:=fun j=>j.2 (op.interior_eq.symm ▸ h.2)
    have sign:(k l).1=false:=by
      cases sh:(k l).1
      · rfl
      · exact (no ((mk l).2.1.mp sh)).elim
    exact ⟨sign,fun j=>no j.1⟩
  · have op:=originalMixedLiveFuture H
    have no:l.val.point∉H.HminusClosed:=fun j=>j.2 (op.interior_eq.symm ▸ h.2)
    exact ⟨(mk l).2.1.mpr h.1,fun j=>no j.2⟩


/-- In the attained middle one can meet an ordinary finite mark whose whole
angular orbit misses the actual double section.  Use its full period to take
an OPEN single-sign tube, not a different generator, nor a postulated smooth
identification between the cut and its bifurcation point. -/
theorem the_actual_material_middle_of_the_returning_mixed_component_supplies_a_genuine_open_original_gaussian_room_around_each_orbit_that_stays_ordinary
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 {P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}{k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel)}
 {U:Set (edgeOf R.sectionSet)}{b:U→H.originalPhysicalSeparatedDoubleSurface}
 (dyn:NativeMixedLabelDynamics R P k U b)(uo:IsOpen U)(ui:∀s y,P s y∈U↔y∈U)
 (orig:∀z:U,∀m:H.originalPhysicalSeparatedDoubleSurface,H.OriginalSignedCutRayOrigin (k z.val).1 (k z.val).2 m.val↔m=b z)
 (c:edgeComponents R.sectionSet)(T a:ℝ)(tp:0<T)(gt:1<a)(fix:∀x∈c.val,P T x=x)
 (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
 (fields:∀z:U,z.val∈c.val→let m:=b z;let p:=m.val.point
   H.originalDoubleKillingLabel T m=m ∧ 2*H.g p (H.framePush T p ((B m).gaugedOutgoing 1)) ((B m).gaugedIncoming 1)=a)
 (up:Bool)(y:U)(cy:y.val∈c.val)(whole:∀s,P s y.val∈ordinaryActualMarkRoom R up):
 ∃C:Set (edgeOf R.sectionSet),y.val∈C ∧ IsOpen C ∧ C⊆U ∧ C⊆c.val ∧
  (∀v∈C,(k v).1=up ∧ v.val.point∉H.HplusClosed∩H.HminusClosed) ∧
  ∃inv:∀s v,v∈C→P s v∈C,ActualMixedArmAndItsOwnMaterialOverlapsOnTheSameAngle R P k up C inv T a:=by
 classical
 let E:=edgeOf R.sectionSet
 obtain ⟨i,ci⟩:=c.property
 obtain ⟨cc,_,_⟩:=(H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 i
 have oc:IsClopen c.val:=ci ▸ cc
 let O:=ordinaryActualMarkRoom R up
 let C:Set E:={v:E|v∈c.val ∧ v∈U ∧ ∀s,P s v∈O}
 have op:IsOpen O:=(the_two_open_ordinary_parts_of_the_raw_mixed_finite_edge_have_their_own_genuine_smooth_screens_and_every_native_writer_has_a_positive_physical_gram_on_its_whole_target R up).1
 have ordinary(v:E)(hv:v∈O):v.val.point∈(if up then H.Hplus else H.Hminus):=
   (the_two_open_ordinary_parts_of_the_raw_mixed_finite_edge_have_their_own_genuine_smooth_screens_and_every_native_writer_has_a_positive_physical_gram_on_its_whole_target R up).2.1 ⟨v,hv⟩
 have pres(s:ℝ)(v:E)(hv:v∈c.val):P s v∈c.val:=by
   let f:=fun t:ℝ=>P t v
   have fc:Continuous f:=dyn.motion.comp (continuous_id.prodMk continuous_const)
   exact oc.connectedComponent_subset hv ((isPreconnected_range fc).subset_connectedComponent ⟨0,dyn.zero v⟩ ⟨s,rfl⟩)
 have openC:IsOpen C:=by
   apply isOpen_iff_mem_nhds.mpr
   intro v hv
   let Strip:=Icc (0:ℝ) (0+T)
   let D:Set (ℝ×E):=(fun w:ℝ×E=>P w.1 w.2) ⁻¹' O
   have all:Strip ×ˢ ({v}:Set E)⊆D:=by rintro ⟨t,z⟩ ⟨_,(rfl:z=v)⟩;exact hv.2.2 t
   obtain ⟨A,Z,_,zo,sa,pt,box⟩:=generalized_tube_lemma (isCompact_Icc (a:=(0:ℝ)) (b:=0+T)) (isCompact_singleton (x:=v)) (op.preimage dyn.motion) all
   filter_upwards [oc.isOpen.mem_nhds hv.1,uo.mem_nhds hv.2.1,zo.mem_nhds (pt (mem_singleton _))] with w cw uw wz
   refine ⟨cw,uw,?_⟩
   intro t
   let f:=fun s:ℝ=>P s w
   have per:Periodic f T:=by intro s;change P (s+T) w=P s w;rw [dyn.add,fix w cw]
   have live:f t∈range f:=⟨t,rfl⟩
   rw [←per.image_Icc tp 0] at live
   obtain ⟨s,hs,equal⟩:=live
   have hsrc:f s∈O:=box (show (s,w)∈A ×ˢ Z from ⟨sa hs,wz⟩)
   change f t∈O
   rwa [←equal]
 have inv(s:ℝ)(v:E)(hv:v∈C):P s v∈C:=by
   refine ⟨pres s v hv.1,(ui s v).mpr hv.2.1,?_⟩
   intro t;rw [←dyn.add];exact hv.2.2 _
 have side(v:E)(hv:v∈C):v.val.point∈(if up then H.Hplus else H.Hminus):=ordinary v (dyn.zero v ▸ hv.2.2 0)
 have choices(v:E)(hv:v∈C):(k v).1=up ∧ v.val.point∉H.HplusClosed∩H.HminusClosed:=originalMixedSignNonDouble R dyn.mark v up (side v hv)
 refine ⟨C,⟨cy,y.property,whole⟩,openC,fun _ h=>h.2.1,fun _ h=>h.1,choices,inv,?_⟩
 apply the_same_R20_partly_missing_arm_owns_a_smooth_metric_and_field_at_every_label_and_a_signed_original_spacetime_inverse_at_every_actually_registered_material_origin tp gt _ dyn.mark
 apply the_original_mixed_periodic_half_supplies_one_open_four_dimensional_source_for_all_real_logarithmic_times_with_the_genuine_original_g_and_F_periodic_and_the_actual_zero_time_reference_unchanged R dyn up C openC inv side T a tp gt (fun v h=>fix v h.1)
 intro v
 let z:U:=⟨v.val,v.property.2.1⟩
 let m:=b z
 obtain ⟨w,ad,vp,paid,unique,_,physical,models⟩:=material_orbit_self_pays_its_actual_ordinary_return_read R dyn up v.val T tp (fix _ v.property.1) (fun s=>side _ (inv s _ v.property))
 obtain ⟨src,notD⟩:=choices _ v.property
 have registered:H.OriginalSignedCutRayOrigin (k v.val).1 (k v.val).2 m.val:=(orig z m).mpr rfl
 obtain ⟨v',read,_,_,measured⟩:=the_inverse_speed_of_every_actual_ordinary_material_cut_return_agrees_with_the_forward_physical_half_pair_measurement_in_every_registered_frame R dyn.mark v.val notD m registered T tp (fields z v.property.1).1
 change ActualAffineRead H (k v.val).2 (H.stationaryPhase (if (k v.val).1 then T else -T) (k v.val).2) v' at read
 rw [src] at read
 have ew:v'=w:=unique v' read
 have eqA:w.2⁻¹=a:=by
   rw [←ew];exact (measured (B m)).symm.trans (fields z v.property.1).2
 have ng:w.2⁻¹≠1:=by rw [eqA];exact gt.ne'
 have model:=models.2 ng
 dsimp only at model
 rw [eqA] at model
 simp only [gt,if_true] at model
 obtain ⟨fixO,_,_,domain,onto,ontoClock,scale,advance⟩:=model
 exact ⟨w,ad,vp,eqA,paid,unique,physical,div_neg_of_pos_of_neg ad (sub_neg.mpr gt),fixO,domain,onto,ontoClock,scale,advance⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_material_middle_of_the_returning_mixed_component_supplies_a_genuine_open_original_gaussian_room_around_each_orbit_that_stays_ordinary
