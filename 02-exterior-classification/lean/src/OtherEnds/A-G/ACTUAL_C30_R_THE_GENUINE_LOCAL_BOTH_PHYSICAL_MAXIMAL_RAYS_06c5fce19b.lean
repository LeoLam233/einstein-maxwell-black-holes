import TOD6_OTHER_END_ACTUAL_C30R_THE_SEPARATED_CORNER_ORIGIN_IS_READ_ON_EVERY_NEARBY_EVENT_OF_EITHER_FULL_PHYSICAL_CLOSED_SHEET_AND_BOTH_RECIPROCAL_READERS_ARE_THE_SAME_AT_THE_ENTIRE_DOUBLE_STRATUM
import TOD6_OTHER_END_ACTUAL_C30R_EVERY_POINT_IN_THE_OPEN_INTRINSIC_ANGLE_CHART_OF_THE_FINITE_CUT_HAS_THE_PHYSICAL_ANGULAR_READBACK_OF_THE_SAME_TRUE_CLOSED_FOOT_FOLIATIONS_IN_THAT_ORIGINAL_CORNER_R2
import TOD6_OTHER_END_ACTUAL_NESTED_OPEN_PHYSICAL_OR_SEPARATED_EDGE_PATCHES_COMPOSE_TO_ONE_OPEN_ANGULAR_CHART_WITH_THE_EXACT_COMPOSITE_READBACK_R6
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput.ActualDoubleAxisMark
theorem sending_a_true_finite_spacelike_section_event_to_its_actual_separated_corner_origin_is_a_homeomorphism_between_open_neighborhoods_and_uses_the_original_maximal_generators_of_both_closed_faces
    [MeasurableSpace M][BorelSpace M]{H:ClassificationInput (M:=M) (S:=S)}(l:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))
    (A:H.ActualDoubleAxisMark l)(double:l.point∈H.HplusClosed∩H.HminusClosed)(K:Set M)(ρ:SpaceTimeModel→ℝ):
    let p:=l.point;let D:=A.room;let X:=OriginalCornerTransversePlane D.axis;let I:=𝓘(ℝ,X×ℝ);let e:=extChartAt STModel p;let z:=e p
    let E:=K∩closure A.side∩(H.HplusClosed∪H.HminusClosed)
    let Z:Set (OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)):=OriginalExteriorSideGerm.point ⁻¹' (H.HplusClosed∩H.HminusClosed)
    ρ z=0→ContDiffAt ℝ ∞ ρ z→0<fderiv ℝ ρ z (D.nativeCornerSheetNullAxis D.upperSpatialContinuation 0)→
      fderiv ℝ ρ z (-D.nativeCornerSheetNullAxis D.lowerSpatialContinuation 0)<0→(∀ᶠ w in 𝓝 z,ρ w=0↔e.symm w∈K)→
    ∃(G:D.ActualPhysicalFootChart true A.side)(N:D.ActualPhysicalFootChart false A.side)(U:Set E)(V:Set Z),
      IsOpen U ∧ IsOpen V ∧ ∃j:U≃ₜV,(∃u:U,u.val.val=p ∧ (j u).val.val=l) ∧
        ∀u:U,let q:=u.val.val
          (q∈H.HplusClosed→H.OriginalSignedCutRayOrigin true (q,mfderiv I STModel G.flow (G.read q) ((0:X),1)) (j u).val.val ∧ D.actualDoubleAngle (j u).val.val.point=(G.read q).1) ∧
          (q∈H.HminusClosed→H.OriginalSignedCutRayOrigin false (q,mfderiv I STModel N.flow (N.read q) ((0:X),1)) (j u).val.val ∧ D.actualDoubleAngle (j u).val.val.point=(N.read q).1) ∧
          (q∈H.HplusClosed∩H.HminusClosed→(j u).val.val.point=q ∧ (j u).val.val.germ=𝓝[A.side] q):=by
  classical
  intro p D X I e z E Z rz sm up dn real
  obtain ⟨G,N,F,C,fo,_,co,⟨w,wp⟩,i,_,_,plusRead,minusRead⟩:=D.the_open_angle_homeomorphism_of_the_actual_spacelike_cut_owns_both_of_its_true_closed_horizon_foot_charts_and_their_reciprocal_angular_readout_at_every_point_of_either_face A.orientation A.side A.sideRead K ρ rz sm up dn real
  obtain ⟨O,T,oo,oz,to',_,σ,marks,ok⟩:=A.the_actual_open_separated_corner_surface_supplies_the_origin_of_every_nearby_event_of_each_closed_horizon_face_from_its_own_original_foot_reader_including_the_full_double_stratum l double
  obtain ⟨j0,_,jr,_⟩:=D.the_true_common_lip_and_its_native_physical_angular_projection_are_smooth_reciprocal_readers_of_exactly_the_selected_double_stratum A.side A.sideRead
  have center:(i.symm w).val=0:=by
    rw [plusRead w (wp.symm ▸ double.1),wp,G.read_zero];rfl
  have share:(i.symm w).val∈O:=center.symm ▸ oz
  obtain ⟨U,V,uo,uc,vo,_,j,rj⟩:=a_chart_of_an_actual_physical_subspace_composes_at_every_shared_point_with_the_true_separated_projection_window_to_give_an_open_chart_in_the_full_labelled_edge C F O T co fo oo to' i.symm σ w share
  let a:U:=⟨w.val,uc⟩
  have bound:Tendsto (fun x:E=>x.val) (𝓝 w.val) (𝓝 p):=by
    have incl:Continuous (fun v:E=>v.val):=continuous_subtype_val
    have physicalPoint:w.val.val=p:=wp
    exact physicalPoint ▸ incl.tendsto w.val
  have jt:∀ᶠ y in 𝓝 (0:X),D.actualDoubleAngle (D.actualAngularLipImmersion y)=y:=jr.mono (fun _ h=>h.2.2.2.2)
  have ga:Tendsto (fun x:M=>(G.read x).1) (𝓝 p) (𝓝 (0:X)):=by
    have t:Tendsto G.read (𝓝 p) (𝓝 (0:X×ℝ)):=by simpa only [G.read_zero] using G.read_smooth.self_of_nhds.continuousAt.tendsto
    exact (continuous_fst.tendsto (0:X×ℝ)).comp t
  have na:Tendsto (fun x:M=>(N.read x).1) (𝓝 p) (𝓝 (0:X)):=by
    have t:Tendsto N.read (𝓝 p) (𝓝 (0:X×ℝ)):=by simpa only [N.read_zero] using N.read_smooth.self_of_nhds.continuousAt.tendsto
    exact (continuous_fst.tendsto (0:X×ℝ)).comp t
  let S:=fun (x:E)(v:Z)=>
    (x.val∈H.HplusClosed→H.OriginalSignedCutRayOrigin true (x.val,mfderiv I STModel G.flow (G.read x.val) ((0:X),1)) v.val ∧ D.actualDoubleAngle v.val.point=(G.read x.val).1) ∧
    (x.val∈H.HminusClosed→H.OriginalSignedCutRayOrigin false (x.val,mfderiv I STModel N.flow (N.read x.val) ((0:X),1)) v.val ∧ D.actualDoubleAngle v.val.point=(N.read x.val).1) ∧
    (x.val∈H.HplusClosed∩H.HminusClosed→v.val.point=x.val ∧ v.val.germ=𝓝[A.side] x.val)
  have pay:∀ᶠ x:E in 𝓝 w.val,∀h:x∈U,S x (j ⟨x,h⟩).val:=by
    filter_upwards [bound.eventually (ok true G),bound.eventually (ok false N),bound.eventually (ga.eventually jt),bound.eventually (na.eventually jt)] with x g n gangle nangle
    intro xu
    obtain ⟨v,localO,base,image⟩:=rj ⟨x,xu⟩
    let y:O:=⟨(i.symm v).val,localO⟩
    change (j ⟨x,xu⟩).val=(σ y).val at image
    rw [image]
    have point:v.val.val=x.val:=congrArg Subtype.val base
    have gh(h:x.val∈H.HplusClosed):y.val=(G.read x.val).1:=by
      have key:=plusRead v (point.symm ▸ h)
      simpa only [point] using key
    have nh(h:x.val∈H.HminusClosed):y.val=(N.read x.val).1:=by
      have key:=minusRead v (point.symm ▸ h)
      simpa only [point] using key
    change _ ∧ _ ∧ _
    refine ⟨?_,?_,?_⟩
    · intro hp
      obtain ⟨v,read,_,_,gp,_⟩:=g x.property.1.2 hp
      have vy:v=y:=Subtype.ext (read.trans (gh hp).symm)
      refine ⟨vy ▸ gp,?_⟩
      rw [(marks y).1,gh hp];exact gangle
    · intro hm
      obtain ⟨v,read,_,_,np,_⟩:=n x.property.1.2 hm
      have vy:v=y:=Subtype.ext (read.trans (nh hm).symm)
      refine ⟨vy ▸ np,?_⟩
      rw [(marks y).1,nh hm];exact nangle
    · intro db
      obtain ⟨v,read,_,_,_,matchC⟩:=g x.property.1.2 db.1
      have vy:v=y:=Subtype.ext (read.trans (gh db.1).symm)
      have same:(σ y).val.val.point=x.val:=vy ▸ (matchC db).2
      exact ⟨same,(marks y).2.trans (congrArg (fun q:M=>𝓝[A.side] q) ((marks y).1.symm.trans same))⟩
  obtain ⟨B,contained,bo,bw⟩:=_root_.mem_nhds_iff.mp pay
  obtain ⟨U',V',uo',cu',vo',_,j',back⟩:=a_chart_of_an_actual_physical_subspace_composes_at_every_shared_point_with_the_true_separated_projection_window_to_give_an_open_chart_in_the_full_labelled_edge B B U V bo bo uo vo (Homeomorph.refl B) j (⟨w.val,bw⟩:B) uc
  have all(q:U'):S q.val (j' q).val:=by
    obtain ⟨v,vu,eq,im⟩:=back q
    have vu':v.val∈U:=vu
    have trans:S v.val (j ⟨v.val,vu'⟩).val:=contained v.property vu'
    change (j' q).val=(j ⟨v.val,vu'⟩).val at im
    rw [im];exact eq ▸ trans
  let q:U':=⟨w.val,cu'⟩
  have db:q.val.val∈H.HplusClosed∩H.HminusClosed:=wp.symm ▸ double
  have pe:=((all q).2.2 db).1.trans wp
  have ge:=((all q).2.2 db).2.trans ((congrArg (fun s:M=>𝓝[A.side] s) wp).trans A.germ.symm)
  have extl(u v:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))(pt:u.point=v.point)(ft:u.germ=v.germ):u=v:=by
    rcases u with ⟨x,k,h⟩;rcases v with ⟨y,h',t⟩
    change x=y at pt;change k=h' at ft;cases pt;cases ft;rfl
  exact ⟨G,N,U',V',uo',vo',j',⟨q,wp,extl _ l pe ge⟩,all⟩
end ClassificationInput.ActualDoubleAxisMark
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualDoubleAxisMark.sending_a_true_finite_spacelike_section_event_to_its_actual_separated_corner_origin_is_a_homeomorphism_between_open_neighborhoods_and_uses_the_original_maximal_generators_of_both_closed_faces
