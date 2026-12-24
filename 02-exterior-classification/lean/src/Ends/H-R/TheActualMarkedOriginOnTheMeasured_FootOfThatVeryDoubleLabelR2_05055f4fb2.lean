import C30RSeatEndsTheActualCompactMarkedBodyOwnsOneObserverWhoseTwoReadingsAreUsedByItsTrueZeroSectionInverse
import C30RSeatEndsEveryActuallyAttainedOriginOfThePartlyMissingMaterialComponentHasItsOriginalSmoothAngularReaderInTheSameMeasuredAtlasEvenOnOrdinaryOrbitsWhichNeverTouchADoubleMarkR3
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
local notation "Ω" => RealAnglePlane
local notation "I₂" => 𝓘(ℝ,Ω)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold I₂ ∞ C]

/-- Change the actual integral atlas into the very original two-dimensional
transverse plane in the given foot, keeping its full angular inverse, not
only an immersion into physical spacetime. -/
theorem the_original_lip_projection_and_its_two_reciprocal_physical_readers_are_an_actual_smooth_change_from_the_measured_end_angle_to_the_given_foot_plane
 (H:ClassificationInput (M:=M) (S:=S))(tag:C→H.originalPhysicalSeparatedDoubleSurface)(x:C)
 (top:MaterialRoomAt tag x)(written:witnessedPhysicalAngularReader (fun y:C=>(tag y).val.point) x)
 (A:H.ActualDoubleAxisMark (tag x).val):
 let m:=tag x;let q:=fun y:C=>(tag y).val.point;let Q:=A.room.actualAngularLipImmersion;let Y:=OriginalCornerTransversePlane A.room.axis;let K:=𝓘(ℝ,Y)
 ∃c:OpenPartialHomeomorph C Y,x∈c.source ∧ c x=0 ∧
   c=ᶠ[𝓝 x] A.room.actualDoubleAngle ∘ q ∧ q∘c.symm=ᶠ[𝓝 (0:Y)] Q ∧
   ContMDiffAt I₂ K ∞ c x ∧ ContMDiffAt K I₂ ∞ c.symm 0:=by
 classical
 intro m q Q Y K
 let X:=H.originalPhysicalSeparatedDoubleSurface
 let p:=q x
 obtain ⟨O,N,oo,_,no,mn,σ,pts,rr⟩:=A.the_selected_corner_angle_is_a_homeomorphism_onto_a_relatively_open_neighborhood_of_the_entire_separated_double_stratum_not_only_an_injective_map_into_its_projected_physical_image m.val m.property
 obtain ⟨e,es,et,em,_,er,eb⟩:=the_original_centered_angle_patch_and_its_existing_reader_have_one_open_partial_homeomorphism_in_the_unchanged_true_ordinary_angle_plane (Homeomorph.refl Y) O N oo no σ ⟨m,mn⟩
 obtain ⟨J₀,η₀,jS,aS⟩:=A.room.the_true_common_lip_and_its_native_physical_angular_projection_are_smooth_reciprocal_readers_of_exactly_the_selected_double_stratum A.side A.sideRead
 have fw(k:X)(hk:k∈e.source):e k=A.room.actualDoubleAngle k.val.point:=(er ⟨k,es ▸ hk⟩).trans (rr ⟨k,es ▸ hk⟩)
 have a0:e m=0:=(fw m em).trans η₀
 have wg(v:Y)(hv:v∈e.target):(e.symm v).val.point=Q v:=by
   have vO:v∈(Homeomorph.refl Y) '' O:=et ▸ hv
   obtain ⟨w,hw,eq⟩:=vO
   have e':w=v:=eq
   subst v
   let k:O:=⟨w,hw⟩
   exact (congrArg (fun z:X=>z.val.point) (eb k)).trans (pts k).1
 obtain ⟨T,tx,actual⟩:=top
 have atx:tag x=T x:=actual.self_of_nhds
 let c:=T.trans e
 have tmem:T x∈e.source:=by rw [←atx];exact em
 have entered:x∈c.source:=⟨tx,tmem⟩
 have cz:c x=0:=by change e (T x)=0;rw [←atx];exact a0
 have tar:0∈c.target:=cz ▸ c.map_source entered
 have c0:c.symm 0=x:=by rw [←cz,c.left_inv entered]
 have bt:Tendsto c.symm (𝓝 (0:Y)) (𝓝 x):=c0 ▸ (c.symm.continuousAt tar).tendsto
 have front:c=ᶠ[𝓝 x] A.room.actualDoubleAngle∘q:=by
   filter_upwards [actual,c.open_source.eventually_mem entered] with u real hu
   change e (T u)=A.room.actualDoubleAngle (tag u).val.point
   rw [real];exact fw (T u) hu.2
 have back:q∘c.symm=ᶠ[𝓝 (0:Y)] Q:=by
   filter_upwards [bt.eventually actual,c.open_target.eventually_mem tar] with v w hv
   change (tag (c.symm v)).val.point=Q v
   have cond:e.symm v∈T.target:=hv.2
   have h₁:T (c.symm v)=e.symm v:=T.right_inv cond
   rw [w,h₁];exact wg v hv.1
 obtain ⟨qs,R,rS,qr⟩:=written
 have cf:ContMDiffAt I₂ K ∞ c x:=(aS.self_of_nhds.1.comp x qs).congr_of_eventuallyEq front
 let ch:=chartAt Ω x
 have chx:x∈ch.source:=mem_chart_source Ω x
 have rc:R (q x)=ch x:=qr.self_of_nhds
 have jq:Q 0=q x:=J₀
 have regR:ContMDiffAt STModel I₂ ∞ R (Q 0):=by rw [jq];exact rS
 have bs:ContMDiffAt K I₂ ∞ (R∘Q) (0:Y):=regR.comp 0 jS.self_of_nhds.1
 have cr:R (Q 0)∈ch.target:=by rw [jq,rc];exact ch.map_source chx
 have cs:ContMDiffAt I₂ I₂ ∞ ch.symm (R (Q 0)):=(contMDiffOn_chart_symm (I:=I₂) (x:=x)).contMDiffAt (ch.open_target.mem_nhds cr)
 refine ⟨c,entered,cz,front,back,cf,(cs.comp (0:Y) bs).congr_of_eventuallyEq ?_⟩
 filter_upwards [bt.eventually qr,back,bt.eventually (ch.open_source.eventually_mem chx)] with v old canon dom
 change c.symm v=ch.symm (R (Q v))
 have pt:q (c.symm v)=Q v:=canon
 rw [←pt,old];exact (ch.left_inv dom).symm
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_lip_projection_and_its_two_reciprocal_physical_readers_are_an_actual_smooth_change_from_the_measured_end_angle_to_the_given_foot_plane
