import C30RSeatEndsTruePhysicalWritersOnTheMixedEdgeGlueTheirIntrinsicPositiveTwoSlotMetricWithoutChoosingOneAmbientCutMapR5
import C30RSeatEndsEveryGenuineOrdinaryChartAtTheSelectedMixedCutPullsTheSameCornerMetricBackWithItsActualTwoSidedSmoothTransitionR3
import C30RSeatEndsBothOpenOrdinaryPartsOfTheActualMixedEdgeHaveNativePhysicalReadersAndPositiveSmoothMetricsOnEveryFullChartTargetR2
open Set Function Filter Metric Topology
open scoped Manifold Topology ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- The action is the one actual global motion of signed generator labels.
A material origin, when present, belongs to that VERY SAME action. -/
structure NativeMixedLabelDynamics {H:ClassificationInput (M:=M) (S:=S)}
    (R:OriginalC30RSignedDegreeSection H)(P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
    (k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel))(U:Set (edgeOf R.sectionSet))
    (b:U→H.originalPhysicalSeparatedDoubleSurface):Prop where
  motion:Continuous (fun a:ℝ×edgeOf R.sectionSet=>P a.1 a.2)
  zero:∀p,P 0 p=p
  add:∀s t p,P (s+t) p=P s (P t p)
  mark:H.IntrinsicMixedFiniteSectionMark (edgeOf R.sectionSet) k
  realizes:∀s x y,Relation.ReflTransGen H.OriginalSignedGeneratorReadStep
    ((k x).1,H.stationaryPhase s (k x).2) (k y) ↔ y=P s x
  continuousOrigin:Continuous b
  originInjective:Injective b
  originOpen:IsOpenMap b

private theorem ordinary_room_comes_from_the_actual_original_cut
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)(up:Bool)
    (p:edgeOf R.sectionSet)(belongs:p∈ordinaryActualMarkRoom R up):
    let E:=edgeOf R.sectionSet;let q:=fun u:E=>u.val.point
    ∃A:NativeMixedMetricRoom H E,p∈A.chart.source ∧ A.anchor=q ∧
      ∀z∈A.chart.source,q z∈(if up then H.Hplus else H.Hminus):=by
  classical
  intro E q
  let C:=ordinaryActualMarkRoom R up;let Y:=ℝ×ℝ;let I:=𝓘(ℝ,Y)
  let c:↥C:=⟨p,belongs⟩
  obtain ⟨opened,ord,L,e,B,man,chosen,_,rd,wr⟩:=
    the_two_open_ordinary_parts_of_the_raw_mixed_finite_edge_have_their_own_genuine_smooth_screens_and_every_native_writer_has_a_positive_physical_gram_on_its_whole_target R up
  letI :ChartedSpace Y ↥C:=B
  letI :Nonempty (↥C):=⟨c⟩
  let incl:=opened.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val:↥C→E)
  have inc(x:↥C):incl x=x.val:=congrFun (opened.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_apply _) _
  have src:incl.source=univ:=opened.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_source _
  have zc:c∈(e c).source:=chosen c ▸ mem_chart_source Y c
  have si:c∈incl.source:=src.symm ▸ mem_univ c
  have i0 : incl c=p := inc c
  have ip:p∈incl.target:=by rw [←i0];exact incl.map_source si
  have back:incl.symm p=c:=by rw [←i0];exact incl.left_inv si
  let d:=incl.symm.trans (e c)
  have signed(z:E)(h:z∈d.source):(incl.symm z).val=z:=(inc _).symm.trans (incl.right_inv h.1)
  let W:=fun v:Y=>q ((e c).symm v).val
  let r:=fun m:M=>((L c).read m).2.1
  let A:NativeMixedMetricRoom H E:={
    chart:=d
    anchor:=q
    read:=r
    write:=W
    readAt:=by
      intro z hz
      have r0:=rd c (incl.symm z) hz.2
      change (e c) (incl.symm z)=r (q z) ∧ _
      have eq:q (incl.symm z).val=q z:=congrArg q (signed z hz)
      refine ⟨r0.1.trans (congrArg r eq),?_⟩
      have zz : ContMDiff 𝓘(ℝ,OriginalGeneratorTubeParameters) I ∞ (fun w:OriginalGeneratorTubeParameters=>w.2.1) := contMDiff_iff_contDiff.mpr (contDiff_fst.comp contDiff_snd)
      rw [←eq]
      exact (zz _).comp _ r0.2
    writeAt:=by
      intro z hz
      change q (((e c).symm ((e c) (incl.symm z))).val)=q z
      have own : (e c).symm ((e c) (incl.symm z))=incl.symm z := (e c).left_inv (x:=incl.symm z) hz.2
      exact (congrArg (fun v:↥C=>q v.val) own).trans (congrArg q (signed z hz))
    smooth:=fun y hy=>(wr c y hy.1).1
    positive:=fun y hy=>(wr c y hy.1).2 }
  exact ⟨A,⟨ip,back.symm ▸ zc⟩,rfl,fun z hz=>(signed z hz) ▸ ord (incl.symm z)⟩

private theorem a_double_chart_uses_the_same_global_material_anchor_and_pays_every_true_ordinary_overlap
    {H:ClassificationInput (M:=M) (S:=S)}{R:OriginalC30RSignedDegreeSection H}
    {k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel)} {l:doubleEdgeOf R}(B:RealMixedCornerPiece R k l)
    (U:Set (edgeOf R.sectionSet))(oU:IsOpen U)(lu:l.val∈U)(b:U→H.originalPhysicalSeparatedDoubleSurface)
    (owner:∀v:U,∀n:H.originalPhysicalSeparatedDoubleSurface,H.OriginalSignedCutRayOrigin (k v.val).1 (k v.val).2 n.val↔n=b v):
    let E:=edgeOf R.sectionSet;let cut:=fun x:E=>x.val.point
    let orig:=fun z:E=>if hz:z∈U then (b ⟨z,hz⟩).val.point else cut z
    ∃D:NativeMixedMetricRoom H E,l.val∈D.chart.source ∧ D.anchor=orig ∧ D.chart.source⊆U ∧
      ∀z∈D.chart.source,∀(N:NativeMixedMetricRoom H E)(up:Bool),z∈N.chart.source→N.anchor=cut→
        (∀u∈N.chart.source,cut u∈(if up then H.Hplus else H.Hminus))→N.MatchesAt D z:=by
  classical
  intro E cut orig
  let X:=H.originalPhysicalSeparatedDoubleSurface;let q:=fun m:X=>m.val.point
  let Y:=ℝ×ℝ;let I:=𝓘(ℝ,Y);let Z:=OriginalCornerTransversePlane B.mark.room.axis
  let o:X:=⟨l.val.val,l.property⟩
  obtain ⟨D,e,c,ec,ez,cc,cz,whole,wr,price⟩:=
    the_true_R20_mixed_edge_has_a_common_physical_corner_chart_in_which_every_overlapping_genuine_ordinary_writer_on_either_original_face_has_the_correct_smooth_change_and_both_physical_metric_slots B
  let W:=q∘e.symm
  let r:=D∘B.mark.room.actualDoubleAngle
  have qc:Continuous q:=OriginalExteriorSideGerm.point_continuous.comp continuous_subtype_val
  have eo:e.symm (c l.val)=o:=by rw [cz,←ez];exact e.left_inv ec
  have source(ez':E)(zc:ez'∈c.source)(u:ez'∈U):
      c ez'∈e.target ∧ W (c ez')=orig ez' ∧ c ez'=r (orig ez'):=by
    obtain ⟨v,vz,act,ve,eq,rd⟩:=whole ez' zc
    let t:U:=⟨ez',u⟩
    have pos:(B.angle v).val=b t:=by
      apply (owner t _).mp
      change H.OriginalSignedCutRayOrigin (k ez').1 (k ez').2 _
      rw [←vz]
      exact B.actual v act
    have oeq:orig ez'=q (B.angle v).val:=by
      change (if h:ez'∈U then q (b ⟨ez',h⟩) else cut ez')=_
      rw [dif_pos u,←pos]
    exact ⟨eq.symm ▸ e.map_source ve,(congrArg q (eq.symm ▸ e.left_inv ve)).trans oeq.symm,oeq.symm ▸ rd⟩
  obtain ⟨_,_,_,smooth⟩:=B.mark.room.the_true_common_lip_and_its_native_physical_angular_projection_are_smooth_reciprocal_readers_of_exactly_the_selected_double_stratum B.mark.side B.mark.sideRead
  have reach:Tendsto (fun v:E=>W (c v)) (𝓝 l.val) (𝓝 (q o)):=by
    have cov:c l.val∈e.target:=cz.symm ▸ ez ▸ e.map_source ec
    have ct:=((e.symm.continuousAt cov).comp (c.continuousAt cc)).tendsto
    exact eo ▸ (qc.continuousAt.tendsto.comp ct)
  have dr:ContMDiff 𝓘(ℝ,Z) I ∞ D:=contMDiff_iff_contDiff.mpr D.contDiff
  obtain ⟨v,vp,positive⟩:=B.mark.room.the_same_native_screen_metric_read_from_the_genuine_corner_immersion_is_positive_definite_in_all_directions_on_one_full_open_ball_of_original_angles
  have ang0:Tendsto (fun x:E=>D.symm (c x)) (𝓝 l.val) (𝓝 0):=by
    have id0:D.symm (c l.val)=(0:Z):=by rw [cz,D.symm.map_zero]
    rw [←id0]
    change Tendsto ((D.symm: Y→Z) ∘ (c:↥E→Y)) (𝓝 l.val) _
    exact D.symm.continuousAt.tendsto.comp (c.continuousAt cc).tendsto
  let safe:Set E:={x | x∈U ∧ x∈c.source ∧ (∀s:Bool,AnyActualOrdinaryChartMatchesThisPhysicalCorner B D c s x) ∧
       ContMDiffAt STModel I ∞ r (W (c x)) ∧ D.symm (c x)∈Metric.ball 0 v}
  have good:safe∈𝓝 l.val:=by
    filter_upwards [oU.eventually_mem lu,price,reach.eventually smooth,ang0.eventually (Metric.ball_mem_nhds (0:Z) vp)] with z uz cz' sm rad
    exact ⟨uz,cz'.1,cz'.2,(dr _).comp _ sm.1,rad⟩
  obtain ⟨M₀,sub,opened,hit⟩:=_root_.mem_nhds_iff.mp good
  let a:=c.restrOpen M₀ opened
  have chk(z:E)(t:z∈a.source):z∈safe:=sub t.2
  have target(y:Y)(hy:y∈a.target):y∈e.target ∧ D.symm y∈Metric.ball 0 v:=by
    let z:=a.symm y
    have h:z∈a.source:=a.map_target hy
    have sy:c z=y:=a.right_inv hy
    exact sy ▸ ⟨(source z h.1 (chk z h).1).1,(chk z h).2.2.2.2⟩
  let chart:NativeMixedMetricRoom H E:={
    chart:=a
    anchor:=orig
    read:=r
    write:=W
    readAt:=by
      intro z hz
      have s:=source z hz.1 (chk z hz).1
      exact ⟨s.2.2,s.2.1 ▸ (chk z hz).2.2.2.1⟩
    writeAt:=fun z hz=>(source z hz.1 (chk z hz).1).2.1
    smooth:=fun y hy=>(wr y (target y hy).1).2.1
    positive:=by
      intro y hy u ne
      rw [(wr y (target y hy).1).2.2 u u]
      exact positive _ (target y hy).2 (D.symm u) (fun eq=>ne (D.symm.injective (eq.trans D.symm.map_zero.symm))) }
  refine ⟨chart,⟨cc,hit⟩,rfl,fun z h=>(chk z h).1,?_⟩
  intro z hz N up hn nq side
  let ξ:=N.chart z;let C:=N.chart.symm.trans a
  have cy:ξ∈N.chart.target:=N.chart.map_source hn
  have pw:(cut∘N.chart.symm)=ᶠ[𝓝 ξ] N.write:=by
    filter_upwards [N.chart.open_target.eventually_mem cy] with u hu
    have eq:=N.writeAt (N.chart.symm u) (N.chart.map_target hu)
    rw [N.chart.right_inv hu,nq] at eq
    exact eq.symm
  have vpos(y:Y)(nz:y≠0):0<H.g ((cut∘N.chart.symm) ξ)
      (mfderiv I STModel (cut∘N.chart.symm) ξ y) (mfderiv I STModel (cut∘N.chart.symm) ξ y):=by
    rw [pw.mfderiv_eq,pw.self_of_nhds]
    exact N.positive ξ cy y nz
  obtain ⟨_,_,forward,backward,metric⟩:=(chk z hz).2.2.1 up N.chart hn side
     ((N.smooth ξ cy).congr_of_eventuallyEq pw) vpos
  refine ⟨forward,backward,?_⟩
  intro u v'
  have eq:=metric u v'
  rw [pw.mfderiv_eq,pw.self_of_nhds] at eq
  have et: c z∈e.target:=(source z hz.1 (chk z hz).1).1
  exact eq.trans ((wr (c z) et).2.2 (fderiv ℝ C ξ u) (fderiv ℝ C ξ v')).symm

/-- The original fully mixed finite edge, not merely one separated piece
of either sign, owns a whole positive two-dimensional physical room at each
point. Every ordered pair of these rooms has a smooth invertible transition
and carries exactly the same physical quadratic form in both slots. On the
corner chart the event is the unique transported affine origin, not the
possibly different cut point; all ordinary charts read the original cut.
This is a geometric atlas before any global period is asserted. -/
theorem all_true_mixed_section_marks_have_one_centered_family_of_positive_physical_screens_and_every_overlap_preserves_the_entire_original_bilinear_form
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H):
    let E:=edgeOf R.sectionSet;let X:=H.originalPhysicalSeparatedDoubleSurface
    let cut:=fun z:E=>z.val.point
    ∃(P:ℝ→E→E)(k:E→Bool×(M×SpaceTimeModel))(U:Set E)(b:U→X),
      IsOpen U ∧ doubleEdgeOf R⊆U ∧ (∀t z,P t z∈U↔z∈U) ∧
      (∀v:U,∀n:X,H.OriginalSignedCutRayOrigin (k v.val).1 (k v.val).2 n.val↔n=b v) ∧
      (∀v:U,∀s,∀w:U,w.val=P s v.val→b w=H.originalDoubleKillingLabel s (b v)) ∧
      NativeMixedLabelDynamics R P k U b ∧
      let orig:=fun v:E=>if h:v∈U then (b ⟨v,h⟩).val.point else cut v
      ∃A:E→NativeMixedMetricRoom H E,
        (∀p,p∈(A p).chart.source ∧ ((A p).anchor=cut ∨ (A p).anchor=orig)) ∧
        (∀p,p∈doubleEdgeOf R→(A p).anchor=orig) ∧
        (∀p,(p∈doubleEdgeOf R→(A p).anchor=orig ∧ (A p).chart.source⊆U) ∧
          (p∉doubleEdgeOf R→(A p).anchor=cut ∧ ∃sg:Bool,∀z∈(A p).chart.source,cut z∈(if sg then H.Hplus else H.Hminus))) ∧
        ∀i j z,z∈(A i).chart.source→z∈(A j).chart.source→(A i).MatchesAt (A j) z:=by
  classical
  intro E X cut
  obtain ⟨P,k,B,_,motion,zero,law,mk,step,O,U,b,_,oU,contains,incl,_,_,pres,cb,ib,ob,owner,eq,rest⟩:=
    the_real_marked_degree_section_owns_a_finite_two_sided_corner_atlas_and_every_label_in_its_original_invariant_open_saturation_is_read_in_a_true_translated_material_room R
  have du:doubleEdgeOf R⊆U:=contains.trans incl
  have dyn:NativeMixedLabelDynamics R P k U b:=by
    refine ⟨motion,zero,law,mk,?_,cb,ib,ob⟩
    intro s x y
    refine ⟨fun hits=>?_,fun c=>c.symm ▸ step s x⟩
    obtain ⟨_,_,equiv,_⟩:=H.the_true_finite_generator_label_relation_has_an_exact_normal_form_even_when_no_bifurcation_origin_exists_and_is_preserved_by_the_original_entire_stationary_group
    exact every_signed_maximal_generator_class_hits_the_full_R20_finite_edge_in_at_most_one_genuine_separated_label R mk mk y (P s x) ((equiv.symm hits).trans (step s x))
  refine ⟨P,k,U,b,oU,du,pres,owner,eq,dyn,?_⟩
  intro orig
  have select(p:E): ∃A:NativeMixedMetricRoom H E,p∈A.chart.source ∧
       (p∈doubleEdgeOf R→A.anchor=orig ∧ A.chart.source⊆U) ∧
       (p∉doubleEdgeOf R→A.anchor=cut ∧ ∃sg:Bool,∀v∈A.chart.source,cut v∈(if sg then H.Hplus else H.Hminus)) ∧
       ((A.anchor=cut ∧ ∃v:Bool,∀u∈A.chart.source,cut u∈(if v then H.Hplus else H.Hminus)) ∨
          (A.anchor=orig ∧ ∀z∈A.chart.source,∀(N:NativeMixedMetricRoom H E)(up:Bool),z∈N.chart.source→N.anchor=cut→
            (∀u∈N.chart.source,cut u∈(if up then H.Hplus else H.Hminus))→N.MatchesAt A z)):=by
    by_cases h:p∈doubleEdgeOf R
    · let l:doubleEdgeOf R:=⟨p,h⟩
      obtain ⟨A,ac,pa,subU,m⟩:=a_double_chart_uses_the_same_global_material_anchor_and_pays_every_true_ordinary_overlap (B l) U oU (du h) b owner
      exact ⟨A,ac,fun _=>⟨pa,subU⟩,fun n=>False.elim (n h),Or.inr ⟨pa,m⟩⟩
    · have single:∃v:Bool,p∈ordinaryActualMarkRoom R v:=by
        by_cases future:p.val.point∈H.HplusClosed
        · refine ⟨true,?_⟩
          exact fun past=>h ⟨future,past⟩
        · exact ⟨false,future⟩
      obtain ⟨v,hv⟩:=single
      obtain ⟨A,cent,raw,side⟩:=ordinary_room_comes_from_the_actual_original_cut R v p hv
      exact ⟨A,cent,fun eq=>False.elim (h eq),fun _=>⟨raw,v,side⟩,Or.inl ⟨raw,v,side⟩⟩
  choose A center onDouble onOrd native using select
  refine ⟨A,fun p=>⟨center p,(native p).elim (fun h=>Or.inl h.1) (fun h=>Or.inr h.1)⟩,fun p h=>(onDouble p h).1,fun p=>⟨onDouble p,onOrd p⟩,?_⟩
  intro i j z iz jz
  rcases native i with ⟨ic,s,si⟩|⟨ic,ip⟩ <;> rcases native j with ⟨jc,t,sj⟩|⟨jc,jp⟩
  · exact (A i).same_anchor_germ_pays_true_metric_transition (A j) z iz jz (Filter.Eventually.of_forall (fun u=>congrFun (ic.trans jc.symm) u))
  · exact jp z jz (A i) s iz ic si
  · exact (A j).matchesAt_symm (A i) z jz iz (ip z iz (A j) t jz jc sj)
  · exact (A i).same_anchor_germ_pays_true_metric_transition (A j) z iz jz (Filter.Eventually.of_forall (fun u=>congrFun (ic.trans jc.symm) u))
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.all_true_mixed_section_marks_have_one_centered_family_of_positive_physical_screens_and_every_overlap_preserves_the_entire_original_bilinear_form
