import C30RSeatEndsTheSameRealCornerOriginAndBothOrdinaryCutFacesAreWrittenInOnePhysicalTwoDimensionalChartOnTheOriginalEdgeR3
import C30RSeatEndsBothOpenOrdinaryPartsOfTheActualMixedEdgeHaveNativePhysicalReadersAndPositiveSmoothMetricsOnEveryFullChartTargetR2
open Set Function Filter Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

private theorem true_open_readers_with_equal_forward_germ_have_equal_inverse_germs
    {X Y:Type*}[TopologicalSpace X][TopologicalSpace Y](f g:OpenPartialHomeomorph X Y){x:X}
    (fx:x∈f.source)(gx:x∈g.source)(eq:(f:X→Y)=ᶠ[𝓝 x] g):
    (f.symm:Y→X)=ᶠ[𝓝 (f x)] g.symm:=by
  have fg:Tendsto f.symm (𝓝 (f x)) (𝓝 x):=by simpa only [f.left_inv fx] using (f.symm.continuousAt (f.map_source fx)).tendsto
  filter_upwards [f.open_target.eventually_mem (f.map_source fx),fg.eventually (g.open_source.eventually_mem gx),fg.eventually eq] with y fy gy same
  exact (g.left_inv gy).symm.trans (congrArg g.symm (same.symm.trans (f.right_inv fy)))

/-- Every native ordinary chart through this point is charged by its actual
g pullback, not just an auxiliary parametrization of one selected ordinary
leaf. Both directions of the overlap and both physical metric slots are kept. -/
def AnyActualOrdinaryChartMatchesThisPhysicalCorner {H:ClassificationInput (M:=M) (S:=S)}
    {R:OriginalC30RSignedDegreeSection H}{k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel)}
    {l:doubleEdgeOf R}(B:RealMixedCornerPiece R k l)
    (D:OriginalCornerTransversePlane B.mark.room.axis≃L[ℝ](ℝ×ℝ))
    (c:OpenPartialHomeomorph (edgeOf R.sectionSet) (ℝ×ℝ))(b:Bool)(u:edgeOf R.sectionSet):Prop:=
  let Y:=ℝ×ℝ;let I:=𝓘(ℝ,Y);let q:=fun a:edgeOf R.sectionSet=>a.val.point
  ∀a:OpenPartialHomeomorph (edgeOf R.sectionSet) Y,u∈a.source→
    (∀x∈a.source,q x∈(if b then H.Hplus else H.Hminus))→
    let ξ:=a u;let w:=q∘a.symm;let C:=a.symm.trans c
    ContMDiffAt I STModel ∞ w ξ→
    (∀v:Y,v≠0→0<H.g (w ξ) (mfderiv I STModel w ξ v) (mfderiv I STModel w ξ v))→
       ξ∈C.source ∧ C ξ=c u ∧ ContDiffAt ℝ ∞ C ξ ∧ ContDiffAt ℝ ∞ C.symm (c u) ∧
       ∀v z:Y,H.g (w ξ) (mfderiv I STModel w ξ v) (mfderiv I STModel w ξ z)=
         B.mark.room.actualAngularLipMetric (D.symm (c u)) (D.symm (fderiv ℝ C ξ v)) (D.symm (fderiv ℝ C ξ z))

/-- This is the actual mixed-metric overlap, in the direction that matters
for a global atlas: the ordinary source chart is arbitrary. Its inverse
may be any native R20 physical ordinary parametrization, including one
centered elsewhere. The selected receiving material chart is fixed for
both signs. Its zero-time material writer need not equal the cut point. -/
theorem the_true_R20_mixed_edge_has_a_common_physical_corner_chart_in_which_every_overlapping_genuine_ordinary_writer_on_either_original_face_has_the_correct_smooth_change_and_both_physical_metric_slots
    {H:ClassificationInput (M:=M) (S:=S)}{R:OriginalC30RSignedDegreeSection H}
    {k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel)}{l:doubleEdgeOf R}(B:RealMixedCornerPiece R k l):
    let E:=edgeOf R.sectionSet;let X:=H.originalPhysicalSeparatedDoubleSurface;let Y:=ℝ×ℝ;let I:=𝓘(ℝ,Y)
    let q:=fun t:X=>t.val.point;let o:X:=⟨l.val.val,l.property⟩
    ∃(D:OriginalCornerTransversePlane B.mark.room.axis≃L[ℝ]Y)(e:OpenPartialHomeomorph X Y)(c:OpenPartialHomeomorph E Y),
      o∈e.source ∧ e o=0 ∧ l.val∈c.source ∧ c l.val=0 ∧
      (∀x∈c.source,∃u:B.chartDomain,u.val=x ∧ u∈B.active ∧ (B.angle u).val∈e.source ∧ c x=e (B.angle u).val ∧ c x=D (B.mark.room.actualDoubleAngle (q (B.angle u).val))) ∧
      (∀y∈e.target,let W:=q∘e.symm
        W y=B.mark.room.actualAngularLipImmersion (D.symm y) ∧ ContMDiffAt I STModel ∞ W y ∧ ∀v z:Y,H.g (W y) (mfderiv I STModel W y v) (mfderiv I STModel W y z)=
          B.mark.room.actualAngularLipMetric (D.symm y) (D.symm v) (D.symm z)) ∧
      ∀ᶠ u:E in 𝓝 l.val,u∈c.source ∧ (∀b:Bool,AnyActualOrdinaryChartMatchesThisPhysicalCorner B D c b u):=by
  classical
  intro E X Y I q o
  obtain ⟨D,e,c,oe,ez,lc,cz,whole,writes,_⟩:=each_controlled_true_mixed_corner_room_and_its_two_ordinary_sides_have_one_centered_native_chart_and_the_same_original_spacetime_material_metric B
  let qE:=fun x:E=>x.val.point
  have pc:Continuous qE:=OriginalExteriorSideGerm.point_continuous.comp continuous_subtype_val
  have pay(x:E)(cx:x∈c.source)(b:Bool)(F:B.mark.room.ActualPhysicalFootChart b B.mark.side)
      (chg:∀v:B.chartDomain,v.val=x→v∈B.active→ChangesToTheSamePhysicalCornerOrigin R l.val B.mark B.chartDomain B.materialDomain B.angle b F v):
      c x=D ((F.read (qE x)).1):=by
    obtain ⟨v,vx,act,_,_,cv⟩:=whole x cx
    obtain ⟨W,O,i,z,w,T,_,_,zz,iz,wz,_,_,_,_,_,_,_,raw,_,clock⟩:=chg v vx act
    have actual:=clock.self_of_nhds
    have r:=actual.2 v iz.symm
    rw [zz,raw,wz] at r
    exact cv.trans (congrArg D (r.symm.trans (congrArg (fun a:E=>(F.read (qE a)).1) vx)))
  have area(b:Bool)(F:B.mark.room.ActualPhysicalFootChart b B.mark.side)
      (use:∀x:B.chartDomain,x∈B.active→qE x.val∈(if b then H.Hplus else H.Hminus)→
           ChangesToTheSamePhysicalCornerOrigin R l.val B.mark B.chartDomain B.materialDomain B.angle b F x):
      ∀ᶠ u:E in 𝓝 l.val,u∈c.source→AnyActualOrdinaryChartMatchesThisPhysicalCorner B D c b u:=by
    let J:=B.mark.room
    have side:=B.mark.the_physical_side_of_any_registered_double_room_gives_every_nearby_actual_separated_label_its_own_germ_and_identifies_any_same_event_origin_with_that_label l.property
    have near:∀ᶠ x:E in 𝓝 l.val,qE x∈closure B.mark.side:=(continuous_subtype_val.tendsto l.val).eventually (side.mono fun _ v=>v.1)
    have geom:=the_genuine_positive_screen_of_an_ordinary_two_parameter_piece_of_the_cut_gives_an_invertible_smooth_angle_change_and_preserves_the_full_physical_metric_in_either_actual_corner_foot F
    filter_upwards [eventually_eventually_nhds.mpr near,(pc.tendsto l.val).eventually geom] with u room foot
    intro uc
    unfold AnyActualOrdinaryChartMatchesThisPhysicalCorner
    intro Y₁ I₁ q₁ a au sign ξ w C ws pos
    have ab:a.symm ξ=u:=a.left_inv au
    have aa:ξ∈a.target:=a.map_source au
    have zn:Tendsto a.symm (𝓝 ξ) (𝓝 u):=ab ▸ (a.symm.continuousAt aa).tendsto
    have base:w ξ=qE u:=congrArg qE ab
    have adj:∀ᶠ y:Y in 𝓝 ξ,w y∈closure B.mark.side∩(if b then H.HplusClosed else H.HminusClosed):=by
      filter_upwards [zn.eventually room,a.open_target.eventually_mem aa] with y cs ay
      have ord:=sign (a.symm y) (a.map_target ay)
      refine ⟨cs,?_⟩
      cases b <;> exact ord.1
    obtain ⟨smooth,metric,_,T,ts,_,rd,_,inv⟩:=foot w ξ base ws adj pos
    let α:=fun y:Y=>(F.read (w y)).1
    let g:=T.trans D.toHomeomorph.toOpenPartialHomeomorph
    have cg:ξ∈C.source:=by
      refine ⟨aa,?_⟩
      change a.symm ξ ∈ c.source
      rw [ab]
      exact uc
    have gc:ξ∈g.source:=⟨ts,Set.mem_univ _⟩
    have CU:C ξ=c u:=congrArg c ab
    have cf:(C:Y→Y)=ᶠ[𝓝 ξ]D∘α:=by
      filter_upwards [a.open_target.eventually_mem aa,zn.eventually (c.open_source.eventually_mem uc)] with y ay cy
      have sy:=sign (a.symm y) (a.map_target ay)
      exact pay (a.symm y) cy b F (fun v h bv=>use v bv (h.symm ▸ sy))
    have rD:(g:Y→Y)=D∘α:=funext (fun y=>congrArg D (rd y))
    have ident:(C:Y→Y)=ᶠ[𝓝 ξ]g:=rD.symm ▸ cf
    have back:=true_open_readers_with_equal_forward_germ_have_equal_inverse_germs C g cg gc ident
    have invT:ContDiffAt ℝ ∞ T.symm (T ξ):=(rd ξ).symm ▸ inv
    have invg:ContDiffAt ℝ ∞ g.symm (g ξ):=by
      change ContDiffAt ℝ ∞ (T.symm∘D.symm) (D (T ξ))
      exact ((D.symm_apply_apply (T ξ)).symm ▸ invT).comp _ D.symm.contDiff.contDiffAt
    have backS:ContDiffAt ℝ ∞ C.symm (C ξ):=(show ContDiffAt ℝ ∞ g.symm (C ξ) from ident.self_of_nhds.symm ▸ invg).congr_of_eventuallyEq back
    have d(v:Y):D.symm (fderiv ℝ C ξ v)=fderiv ℝ α ξ v:=by
      have eq:=cf.fderiv_eq (𝕜:=ℝ)
      rw [eq,fderiv_comp ξ D.hasFDerivAt.differentiableAt (smooth.differentiableAt (by simp)),D.hasFDerivAt.fderiv]
      exact D.symm_apply_apply _
    refine ⟨cg,CU,(D.contDiff.contDiffAt.comp _ smooth).congr_of_eventuallyEq cf,CU ▸ backS,?_⟩
    intro v w'
    have zero:D.symm (c u)=α ξ:=by
      rw [←CU,cf.self_of_nhds];exact D.symm_apply_apply _
    rw [zero,d,d]
    exact metric v w'
  have plus:=area true B.future B.futureChange
  have minus:=area false B.past B.pastChange
  refine ⟨D,e,c,oe,ez,lc,cz,whole,writes,?_⟩
  filter_upwards [c.open_source.eventually_mem lc,plus,minus] with u hu up down
  exact ⟨hu,fun b=>by cases b <;> first | exact down hu | exact up hu⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_R20_mixed_edge_has_a_common_physical_corner_chart_in_which_every_overlapping_genuine_ordinary_writer_on_either_original_face_has_the_correct_smooth_change_and_both_physical_metric_slots
