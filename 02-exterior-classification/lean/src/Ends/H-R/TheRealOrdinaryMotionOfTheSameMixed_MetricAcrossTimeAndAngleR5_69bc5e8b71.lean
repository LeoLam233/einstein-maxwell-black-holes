import C30RSeatEndsTheActualAngularDynamicsAtEveryMaterialCornerOfTheMixedEdgePreservesItsGluedPhysicalMetricOnAWholeTimeAndAngleNeighborhoodR3
import C30RSeatEndsTheUniqueRealTranslationAtAnOrdinaryPointOfAMixedComponentIsReadInTheSamePhysicalRoomEvenWhenItsNativeTimeChangesR4
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- At every nearby point of the ordinary sheet the true two-dimensional
screen reader is invertible on any actual smooth spacelike slice through
that point.  Cancellation of clock legs is a fact about this SAME sheet's
metric, not a transversality postulate on an abstract quotient. -/
private theorem faithful_ordinary_target_inverse
    {Q:ClassificationInput (M:=M) (S:=S)}{p:M}(B:OriginalNormalizedSmoothNullLeafRoom Q p)(ordinary:p∈Q.Hplus):
    let Y:=RealAnglePlane;let I:=𝓘(ℝ,Y);let r:=fun z:M=>(B.read z).2.1
    ∀ᶠ m:M in 𝓝 p,∀(j:Y→M)(y:Y),j y=m→ContMDiffAt I STModel ∞ j y→
      (∀ᶠ x in 𝓝 y,j x∈Q.HplusClosed)→
      (∀v:Y,v≠0→0<Q.g (j y) (mfderiv I STModel j y v) (mfderiv I STModel j y v))→
      ∃D:OpenPartialHomeomorph Y Y,y∈D.source ∧ (∀u,D u=r (j u)) ∧ ContDiffAt ℝ ∞ D.symm (r m):=by
  intro Y I r
  filter_upwards [B.smooth_read,B.the_original_physical_metric_of_any_smooth_map_tangent_to_the_true_ordinary_sheet_is_exactly_the_pullback_of_its_actual_angular_metric_through_the_same_native_reader (X:=Y) ordinary] with m rr pr
  intro j y atj js sheet positive
  let θ:=r∘j
  have angles:ContDiffAt ℝ ∞ θ y:=(contMDiffAt_iff_contDiffAt.mp ((atj.symm ▸ rr).comp y js)).snd.fst
  have cost:=pr j y atj (js.mdifferentiableAt (by simp)) sheet
  let L:=fderiv ℝ θ y
  have triv(v:Y)(hv:L v=0):v=0:=by
    by_contra ne
    have lie:=positive v ne
    have row:=cost v v
    change Q.g (j y) _ _=B.actualNativeAngleMetric (r (j y)) (mfderiv I I θ y v) (mfderiv I I θ y v) at row
    rw [mfderiv_eq_fderiv (f:=θ)] at row
    change Q.g (j y) _ _=B.actualNativeAngleMetric (r (j y)) (L v) (L v) at row
    rw [hv] at row
    have z:B.actualNativeAngleMetric (r (j y)) 0 0=0:=by
      change Q.g _ (mfderiv _ _ _ _ (0,0)) (mfderiv _ _ _ _ (0,0))=0
      change Q.g _ (mfderiv _ _ _ _ (0:ℝ×Y)) (mfderiv _ _ _ _ (0:ℝ×Y))=0
      have zero𝒟 (A : (ℝ×Y) →L[ℝ] SpaceTimeModel) : A 0=0 := map_zero A
      erw [zero𝒟]
      exact map_zero _
    exact (lt_irrefl (0:ℝ)) (lie.trans_eq (row.trans z))
  have inj:Injective L:=by
    intro a b h
    apply sub_eq_zero.mp
    apply triv
    rw [map_sub,h,sub_self]
  have sur:Surjective L:=(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=L.toLinearMap) rfl).mp inj
  let J:Y≃L[ℝ]Y:=(LinearEquiv.ofBijective L.toLinearMap ⟨inj,sur⟩).toContinuousLinearEquiv
  have eq:J.toContinuousLinearMap=L:=ContinuousLinearMap.ext (fun _=>rfl)
  have fd:HasFDerivAt θ J.toContinuousLinearMap y:=eq.symm ▸ (angles.differentiableAt (by simp)).hasFDerivAt
  let D:=angles.toOpenPartialHomeomorph θ fd (by simp)
  refine ⟨D,angles.mem_toOpenPartialHomeomorph_source fd (by simp),fun _=>rfl,?_⟩
  rw [←atj]
  exact angles.to_localInverse fd (by simp)

theorem in_an_ordinary_room_of_the_same_actual_mixed_finite_edge_the_stationary_label_action_is_jointly_smooth_and_isometric_for_its_actual_glued_angular_metric_on_a_whole_time_and_space_germ
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    {P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}{k U b}(dyn:NativeMixedLabelDynamics R P k U b)
    [ChartedSpace RealAnglePlane (edgeOf R.sectionSet)][IsManifold 𝓘(ℝ,RealAnglePlane) ∞ (edgeOf R.sectionSet)]
    (A:NativeMixedMetricRoom H (edgeOf R.sectionSet))(p:edgeOf R.sectionSet)(atp:p∈A.chart.source)
    (chosen:A.chart=chartAt RealAnglePlane p)(real:A.anchor=fun z:edgeOf R.sectionSet=>z.val.point)
    (sg:Bool)(side:∀z∈A.chart.source,z.val.point∈(if sg then H.Hplus else H.Hminus))
    (γ:(x:edgeOf R.sectionSet)→RealAnglePlane→L[ℝ]RealAnglePlane→L[ℝ]ℝ)
    (price:∀x∈A.chart.source,∀u v,γ x u v=A.gram (A.chart x)
      (mfderiv 𝓘(ℝ,RealAnglePlane) 𝓘(ℝ,RealAnglePlane) A.chart x u)
      (mfderiv 𝓘(ℝ,RealAnglePlane) 𝓘(ℝ,RealAnglePlane) A.chart x v)):
    let I:=𝓘(ℝ,RealAnglePlane);let L:=fun a:ℝ×edgeOf R.sectionSet=>P a.1 a.2
    ∀ᶠ a in 𝓝 ((0:ℝ),p),ContMDiffAt (RModel.prod I) I ∞ L a ∧ ∀u v:TangentSpace I a.2,
      γ (L a) (mfderiv I I (P a.1) a.2 u) (mfderiv I I (P a.1) a.2 v)=γ a.2 u v:=by
  classical
  intro I L
  let E:=edgeOf R.sectionSet;let Y:=RealAnglePlane;let q:=fun z:E=>z.val.point
  let Q:=if sg then H else H.horizonTimeReverse
  let time:=fun s:ℝ=>if sg then s else -s
  have flow(s:ℝ)(m:M):Q.flow.eval (time s) m=H.flow.eval s m:=by
    cases sg
    · change H.flow.eval (-(-s)) m=H.flow.eval s m
      rw [neg_neg]
    · rfl
  have gm:Q.g=H.g:=by cases sg <;> rfl
  have ord(z:E)(h:z∈A.chart.source):q z∈Q.Hplus:=by
    have h0:=side z h
    cases sg
    · exact ⟨H.horizonTimeReverse_future_horizon.symm ▸ h0.1,H.horizonTimeReverse_chronoFuture.symm ▸ h0.2⟩
    · exact h0
  obtain ⟨B,_,ang,_⟩:=at_every_true_ordinary_mark_of_the_mixed_original_edge_the_unique_full_signed_action_reads_the_actual_four_dimensional_stationary_motion_in_its_own_receiving_screen R k dyn.mark P dyn.realizes p sg (side p atp)
  let r:=fun z:M=>(B.read z).2.1
  let c:=A.chart
  have cs(z:E)(h:z∈c.source):ContMDiffAt I I ∞ c z:=by
    have eq : c = chartAt RealAnglePlane p := chosen
    have co : ContMDiffOn I I ∞ c c.source := by rw [eq];exact contMDiffOn_chart (I:=I) (x:=p)
    exact co.contMDiffAt (c.open_source.mem_nhds h)
  have bs(y:Y)(h:y∈c.target):ContMDiffAt I I ∞ c.symm y:=by
    have eq : c = chartAt RealAnglePlane p := chosen
    have co : ContMDiffOn I I ∞ c.symm c.target := by rw [eq];exact contMDiffOn_chart_symm (I:=I) (x:=p)
    exact co.contMDiffAt (c.open_target.mem_nhds h)
  have j0(z:E)(h:z∈c.source):A.write (c z)=q z:=(A.writeAt z h).trans (congrFun real z)
  have germ(z:E)(h:z∈c.source):q=ᶠ[𝓝 z] A.write∘c:=(c.open_source.eventually_mem h).mono (fun _ w=>(j0 _ w).symm)
  have qs(z:E)(h:z∈c.source):ContMDiffAt I STModel ∞ q z:=
    ((A.smooth _ (c.map_source h)).comp z (cs z h)).congr_of_eventuallyEq (germ z h)
  have μ(z:E)(h:z∈c.source)(v w:Y):γ z v w=H.g (q z) (mfderiv I STModel q z v) (mfderiv I STModel q z w):=by
    have m:=(germ z h).mfderiv_eq (I:=I) (I':=STModel)
    rw [price z h,m,mfderiv_comp z ((A.smooth _ (c.map_source h)).mdifferentiableAt (by simp)) ((cs _ h).mdifferentiableAt (by simp)),←j0 z h]
    rfl
  let G:=fun a:ℝ×E=>H.flow.eval a.1 (q a.2)
  let base:=((0:ℝ),p)
  have qcont:Continuous q:=OriginalExteriorSideGerm.point_continuous.comp continuous_subtype_val
  have gc:Continuous G:=H.flow_smooth.continuous.comp (continuous_fst.prodMk (qcont.comp continuous_snd))
  have gz:G base=q p:=H.flow.zero _
  have zz:L base=p:=dyn.zero p
  have nearP:Tendsto L (𝓝 base) (𝓝 p):=zz ▸ dyn.motion.tendsto base
  have nearQ:Tendsto (q ∘ L) (𝓝 base) (𝓝 (q p)):=(qcont.tendsto p).comp nearP
  have nearG:Tendsto G (𝓝 base) (𝓝 (q p)):=gz ▸ gc.tendsto base
  have ats:∀ᶠ a:ℝ×E in 𝓝 base,a.2∈c.source ∧ L a∈c.source:=
    ((continuous_snd.tendsto base).eventually (c.open_source.mem_nhds atp)).and (nearP.eventually (c.open_source.mem_nhds atp))
  have joint:∀ᶠ a:ℝ×E in 𝓝 base,ContMDiffAt (RModel.prod I) I ∞ L a:=by
    filter_upwards [ats,nearQ.eventually (faithful_ordinary_target_inverse B (ord p atp)),
      nearG.eventually B.smooth_read,eventually_eventually_nhds.mpr ang] with a aOpen inv rd angle
    let x:=L a;let y:=c x
    have yt:y∈c.target:=c.map_source aOpen.2
    have orig:A.write y=q x:=j0 _ aOpen.2
    have wr(z:Y)(hz:z∈c.target):A.write z=q (c.symm z):=(congrArg A.write (c.right_inv hz)).symm.trans (j0 (c.symm z) (c.map_target hz))
    have good:∀ᶠ z:Y in 𝓝 y,A.write z∈Q.HplusClosed:=(c.open_target.eventually_mem yt).mono (fun z hz=>(wr z hz).symm ▸ (ord _ (c.map_target hz)).1)
    obtain ⟨D,dy,what,reg⟩:=inv A.write y orig (A.smooth _ yt) good (by intro v hv;rw [gm];exact A.positive y yt v hv)
    have ct:ContinuousAt (fun u:ℝ×E=>c (L u)) a:=(c.continuousAt aOpen.2).comp dyn.motion.continuousAt
    have nb:∀ᶠ z:ℝ×E in 𝓝 a,L z∈c.source ∧ c (L z)∈D.source∧ r (q (L z))=r (G z):=
      (dyn.motion.continuousAt.eventually (c.open_source.mem_nhds aOpen.2)).and ((ct.eventually (D.open_source.mem_nhds dy)).and angle)
    have tcur:r (q x)=r (G a):=angle.self_of_nhds
    have yup : D y = r (G a) := (what y).trans ((congrArg r orig).trans tcur)
    have vcur : D.symm (r (G a))=y := (congrArg D.symm yup).symm.trans (D.left_inv dy)
    have g:L=ᶠ[𝓝 a] c.symm∘(D.symm∘(r∘G)):=by
      filter_upwards [nb] with z goodz
      have cval:D (c (L z))=r (G z):=(what _).trans ((congrArg r (j0 _ goodz.1)).trans goodz.2.2)
      change L z=c.symm (D.symm (r (G z)))
      rw [←cval,D.left_inv goodz.2.1,c.left_inv goodz.1]
    have Gs:ContMDiffAt (RModel.prod I) STModel ∞ G a:=H.flow_smooth.contMDiffAt.comp a
      (contMDiffAt_fst.prodMk ((qs _ aOpen.1).comp a contMDiffAt_snd))
    have rs:ContMDiffAt STModel I ∞ r (G a):=(show ContMDiffAt 𝓘(ℝ,OriginalGeneratorTubeParameters) I ∞ (fun v:OriginalGeneratorTubeParameters=>v.2.1) (B.read (G a)) from contMDiffAt_iff_contDiffAt.mpr ((contDiff_fst.comp contDiff_snd).contDiffAt)).comp _ rd
    have Dg:ContMDiffAt I I ∞ D.symm (r (G a)):=tcur ▸ contMDiffAt_iff_contDiffAt.mpr reg
    exact ((show ContMDiffAt I I ∞ c.symm (D.symm (r (G a))) from vcur.symm ▸ bs y yt).comp a (Dg.comp a (rs.comp a Gs))).congr_of_eventuallyEq g
  obtain ⟨O,op,po,compare⟩:=B.two_actual_maps_into_the_same_true_ordinary_horizon_with_the_same_angular_germ_have_identical_physical_pullback_forms_even_when_their_original_spacetime_events_differ (X:=E) (ord p atp)
  filter_upwards [joint,ats,eventually_eventually_nhds.mpr ats,eventually_eventually_nhds.mpr ang,
    nearQ.eventually (op.mem_nhds po),nearG.eventually (op.mem_nhds po)] with a move h around same fx gx
  refine ⟨move,?_⟩
  let t:=a.1;let x:=a.2
  have ic:ContMDiffAt I (RModel.prod I) ∞ (fun z:E=>(t,z)) x:=contMDiffAt_const.prodMk contMDiffAt_id
  have move' : ContMDiffAt (RModel.prod I) I ∞ L (t,x) := move
  have ps:MDifferentiableAt I I (P t) x:=
    (ContMDiffAt.comp (f:=fun z:E=>(t,z)) (g:=L) x move' ic).mdifferentiableAt (by simp)
  have df:MDifferentiableAt I STModel (q∘P t) x:=((qs _ h.2).mdifferentiableAt (by simp)).comp x ps
  have fs:MDifferentiableAt STModel STModel (H.flow.eval t) (q x):=(H.metric_stationary t).1.contMDiffAt.mdifferentiableAt (by simp)
  have dq:MDifferentiableAt I STModel q x:=(qs _ h.1).mdifferentiableAt (by simp)
  have ss:∀ᶠ z:E in 𝓝 x,(q∘P t) z∈Q.HplusClosed ∧ (H.flow.eval t∘q) z∈Q.HplusClosed:=
    (ic.continuousAt.tendsto.eventually around).mono (fun z hz=>⟨(ord _ hz.2).1,Eq.mp (congrArg (fun b => b∈Q.HplusClosed) (flow t (q z))) (Q.actual_Hplus_closed_stationary (time t) (ord _ hz.1).1)⟩)
  have eq:r∘(q∘P t)=ᶠ[𝓝 x] r∘(H.flow.eval t∘q):=ic.continuousAt.tendsto.eventually same
  intro u v
  have metric:=compare (q∘P t) (H.flow.eval t∘q) x fx gx df (fs.comp x dq) ss eq u v
  rw [gm,mfderiv_comp x ((qs _ h.2).mdifferentiableAt (by simp)) ps,mfderiv_comp x fs dq] at metric
  let J : Y →L[ℝ] Y := mfderiv I I (P t) x
  have left := μ (P t x) h.2 (J u) (J v)
  have right := μ x h.1 u v
  exact left.trans (metric.trans (((H.metric_stationary t).2 (q x) _ _).symm.trans right.symm))
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.in_an_ordinary_room_of_the_same_actual_mixed_finite_edge_the_stationary_label_action_is_jointly_smooth_and_isometric_for_its_actual_glued_angular_metric_on_a_whole_time_and_space_germ
