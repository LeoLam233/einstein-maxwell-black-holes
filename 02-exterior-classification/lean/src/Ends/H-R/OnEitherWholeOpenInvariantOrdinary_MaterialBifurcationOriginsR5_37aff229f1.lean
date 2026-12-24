import C30RSeatEndsTheUniqueObserverNormalizedAffineClockOfTheRealMixedSectionOnAnEntireInvariantPeriodicOrdinaryBandIsRecoveredFromItsIndividualCompactPhysicalOrbitsR3
import C30RSeatEndsOneRealObserverAndTheMarkedOldSpacelikeCutPayTheLocalCovariantLawForTheActualStationaryAffineRecipientThroughoutEachTrueOrdinaryAngularChartR3
import C30RSeatEndsLocalGenuineWritersOfOneMarkedOrdinaryAngularPhaseGiveASingleIntrinsicConnectionCovectorEverywhereOnTheOriginalLabelManifoldR4
import C30RSeatEndsTheTrueOrdinaryAngularConnectionReciprocityInEachNativeScreenGivesTheSameAngularLogGainAtEveryReturnOfTheActualStationaryFlowR8
import C30RSeatEndsBothOpenOrdinaryPartsOfTheActualMixedEdgeHaveNativePhysicalReadersAndPositiveSmoothMetricsOnEveryFullChartTargetR2
import C30RSeatEndsSectionFromGivenRoom
import C30RSeatEndsChosenClockGerm

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- The ordinary part of C30R §5's mixed-origin argument, for the true
open, not generally compact, invariant sign band. The scalar is that
of the actual unnormalized marked ray at the original point; the open
stratum need not admit a previously supplied smooth tangent frame.
All local screen covectors, overlap rules, sign-adjusted angular derivatives
and all-time reads are built from R, not supplied as hypotheses. -/
theorem the_same_true_period_on_an_open_invariant_ordinary_sign_band_of_the_original_mixed_finite_section_has_a_locally_constant_affine_return_multiplier_in_every_actual_intrinsic_normalization
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}{k U b}(dyn:NativeMixedLabelDynamics R F k U b)
    (up:Bool)(C:Set (edgeOf R.sectionSet))(oc:IsOpen C)(inv:∀s x,x∈C→F s x∈C)
    (side:∀x∈C,x.val.point∈(if up then H.Hplus else H.Hminus))
    (T:ℝ)(tp:0<T)(fix:∀x∈C,F T x=x):
    ∃gain:C→ℝ,IsLocallyConstant gain ∧ (∀y,0<gain y) ∧ ∀y:C,∀a:ℝ×ℝ,
        ActualAffineRead H (k y.val).2 (H.stationaryPhase (orientedStationaryTime up T) (k y.val).2) a → gain y=a.2⁻¹:=by
  classical
  let Ed:=edgeOf R.sectionSet;let Y:=ℝ×ℝ;let E:=OriginalOneSheetWidePlane;let I:=𝓘(ℝ,Y)
  let J:=if up then H else H.horizonTimeReverse
  let q:=fun x:C=>x.val.val.point
  let P:=fun (s:ℝ)(x:C)=>(⟨F s x.val,inv s _ x.property⟩:C)
  let time:=orientedStationaryTime up
  have flip(s:ℝ):time (time s)=s:=by cases up <;> simp [time,orientedStationaryTime]
  have zeroTime:time 0=0:=by cases up <;> simp [time,orientedStationaryTime]
  have grp(s t:ℝ)(x:C):P (s+t) x=P s (P t x):=Subtype.ext (dyn.add s t x.val)
  have zero(x:C):P 0 x=x:=Subtype.ext (dyn.zero x.val)
  have pc:Continuous (fun z:ℝ×C=>P z.1 z.2):=(dyn.motion.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  have ord(x:C):q x∈(if up then H.Hplus else H.Hminus):=side _ x.property
  have real(x:C):q x∈J.Hplus:=by
    have v:=ord x
    cases up
    · exact ⟨H.horizonTimeReverse_future_horizon.symm ▸ v.1,H.horizonTimeReverse_chronoFuture.symm ▸ v.2⟩
    · exact v
  obtain ⟨W,wf,wreg,Bn,pay,claw,interpret,periodGain⟩:=
    one_true_original_smooth_observer_yields_the_unique_actual_all_time_affine_gain_on_the_entire_invariant_ordinary_band_of_the_selected_mixed_component R dyn up C inv side T tp fix
  let L:=fun x:C=>(q x,horizonObserverNormalize (J.g (q x)) (k x.val).2.2 (W (q x)))
  let Fv:=fun s x=>Real.log ((Bn s (P s x)).2)⁻¹
  let C₀:=OriginalExteriorSideGerm.point '' Ed
  have compact:IsCompact C₀:=R.mixed.1.image OriginalExteriorSideGerm.point_continuous
  have ft(m:M)(hm:m∈C₀):FutureTimelike J.g J.timeDirection m (W m):=by obtain ⟨v,h,rfl⟩:=hm;exact wf ⟨v,h⟩
  have edge:=the_actual_finite_horizon_edge_lies_on_the_two_original_closed_horizons R
  obtain ⟨A,e,cent,src,base,once⟩ := H.the_actual_ordinary_R20_component_has_its_own_physical_centered_screens
    R.sectionSet R.closed R.connected R.nonempty R.mixed C oc up ord
  let r:=fun i:C=>fun p:M=>((A i).read p).2.1
  have tgt:=the_native_writers_of_one_physical_label_surface_are_smooth_throughout_every_centered_screen_when_the_true_writers_are_smooth_at_their_own_centres_and_once_differentiable_on_their_own_full_targets
    q e r cent (fun i x h=>⟨(src i x h).1.symm,
      (show ContMDiffAt 𝓘(ℝ,OriginalGeneratorTubeParameters) 𝓘(ℝ,ℝ×ℝ) ∞
        (fun z:OriginalGeneratorTubeParameters=>z.2.1) ((A i).read (q x)) from
        contMDiffAt_iff_contDiffAt.mpr ((contDiff_fst.comp contDiff_snd).contDiffAt)).comp _ (src i x h).2⟩) base once
  have overlap_read (i j:C)(y:ℝ×ℝ)(hy:y∈((e i).symm.trans (e j)).source):
      ∃f:(ℝ×ℝ)→ℝ×ℝ,(fun u=>(e j) ((e i).symm u))=ᶠ[𝓝 y]f ∧ ContDiffAt ℝ ∞ f y := by
    have hi:y∈(e i).target:=hy.1
    have hj:(e i).symm y∈(e j).source:=hy.2
    let Q:=q∘(e i).symm
    let f:=fun v:ℝ×ℝ=>((A j).read (Q v)).2.1
    have ct:ContinuousAt (e i).symm y:=(e i).symm.continuousOn.continuousAt ((e i).open_target.mem_nhds hi)
    have around:∀ᶠ z in 𝓝 y,(e i).symm z∈(e j).source:=ct.preimage_mem_nhds ((e j).open_source.mem_nhds hj)
    have ss:ContDiffAt ℝ ∞ (((A j).read)∘Q) y:=contMDiffAt_iff_contDiffAt.mp ((src j _ hj).2.comp y (tgt i _ hi))
    exact ⟨f,around.mono (fun z h=>(src j _ h).1.symm),ss.snd.fst⟩
  obtain ⟨B,man,_,chart⟩:=the_actual_centered_angle_atlas_can_install_exactly_its_own_native_chart_at_each_original_label e cent overlap_read
  letI :ChartedSpace (ℝ×ℝ) ↥C:=B
  letI :IsManifold I ∞ ↥C:=man
  have ch(i:C):chartAt (ℝ×ℝ) i=e i:=(chart i).2

  -- This is used only for the physical identification of the ANGULAR
  -- RECIPIENT. The Gaussian clock and all derivatives below use W.
  obtain ⟨Wroute,_,_,routing⟩:=one_global_physical_observer_gives_the_true_smooth_stationary_affine_germ_for_every_intrinsic_mark_in_every_native_ordinary_chart J C₀ compact
  let Rcv:=fun (i:C)(s:ℝ)=>e i∘(P s∘(e i).symm)
  have loc(i:C):∃(j kk:Y→SpaceTimeModel)(η:Y→Y→L[ℝ]ℝ),
      (∀ᶠ y:Y in 𝓝 (e i i),j y∈(extChartAt STModel (q i)).target ∧ phaseOut (q i) (j y,kk y)=L ((e i).symm y) ∧
        DifferentiableAt ℝ j y ∧ DifferentiableAt ℝ kk y ∧ kk y≠0 ∧
        ∀v:Y,normCutPullNabla (coordTensor J.g (q i)) j kk y v=η y v • kk y) ∧
      ∀ᶠ z:ℝ×Y in 𝓝 ((0:ℝ),e i i),DifferentiableAt ℝ (Rcv i z.1) z.2 ∧
        HasFDerivAt ((Fv z.1)∘(e i).symm) (η z.2-(η (Rcv i z.1 z.2)).comp (fderiv ℝ (Rcv i z.1) z.2)) z.2:=by
    let p:=q i;let c:=e i;let N:=A i
    obtain ⟨cz,f,fz,fs,actual⟩:=any_centered_true_ordinary_screen_of_the_actual_marked_cut_recovers_its_own_smooth_height_and_its_genuine_physical_section_germ_from_the_original_reader
       q i real N c (cent i) (fun x hx=>(src i x hx).1) (tgt i (c i) (c.map_source (cent i)))
    have c0:c i=0:=cz
    have et:(0:Y)∈c.target:=cz ▸ c.map_source (cent i)
    have ix:c.symm (0:Y)=i:=by rw [←c0];exact c.left_inv (cent i)
    have ct:Tendsto c.symm (𝓝 (0:Y)) (𝓝 i):=ix ▸ (c.symm.continuousAt et).tendsto
    let G:=fun y:Y=>(c.symm y).val
    have gt:Tendsto G (𝓝 (0:Y)) (𝓝 i.val):=continuous_subtype_val.continuousAt.tendsto.comp ct
    let before:=fun y:Y=>N.actualTimeAngleSweep (f y,y)
    let v:=fun y:Y=>(k (G y)).2.2
    let after:=fun z:E=>(N.read (J.flow.eval z.1 (N.actualTimeAngleSweep (0,z.2)))).2.1
    have rep:∀ᶠ y:Y in 𝓝 0,(G y).val.point=before y:=actual
    have marks:=gt.eventually
      (dyn.mark.an_ordinary_point_has_a_whole_relative_neighborhood_with_one_physical_sign_and_the_correct_intrinsic_future_generator_for_that_orientation edge i.val up (ord i))
    have init:∀ᶠ y:Y in 𝓝 0,before y∈C₀ ∧ before y∈J.Hplus ∧ J.trueOrientedOrdinaryHorizonVelocity (before y) (v y):=by
      filter_upwards [rep,marks] with y eq good
      exact eq ▸ (show (G y).val.point∈C₀ ∧ (G y).val.point∈J.Hplus ∧ J.trueOrientedOrdinaryHorizonVelocity (G y).val.point (v y) from ⟨⟨(G y).val,(G y).property,rfl⟩,good.2⟩)
    have pin:p∈C₀:=⟨i.val.val,i.val.property,rfl⟩
    let Lloc:=fun y:Y=>(before y,horizonObserverNormalize (J.g (before y)) (v y) (W (before y)))
    have same:∀ᶠ y:Y in 𝓝 0,Lloc y=L (c.symm y):=by
      filter_upwards [rep] with y eq
      change (before y,horizonObserverNormalize (J.g (before y)) (v y) (W (before y)))=
        ((G y).val.point,horizonObserverNormalize (J.g (G y).val.point) (v y) (W (G y).val.point))
      rw [eq]
    obtain ⟨js,ks,η,τ,a,obs,reg⟩:=
      the_same_original_observer_on_a_genuine_ordinary_screen_pays_the_written_physical_section_and_radical_and_the_covariant_logarithmic_differential_of_the_exact_stationary_recut J C₀ p pin (real i) W ft wreg N f fz fs v init
    obtain ⟨sread,_,angles⟩:=
      the_original_observer_and_the_physical_stationary_generator_recipient_are_smooth_in_the_chosen_section_reconstruction_not_just_in_some_other_chart
        R F k dyn.mark dyn.realizes up Wroute i.val (ord i) routing N f G fz fs gt rep
    obtain ⟨regular,identity,_,_⟩:=N.the_jointly_smooth_native_ordinary_screen_motion_satisfies_the_original_Killing_group_law_as_a_single_germ_in_two_times_and_the_angle_even_though_its_section_may_move
    have a0:after (0:E)=0:=identity.self_of_nhds
    have pa:Tendsto after (𝓝 (0:E)) (𝓝 (0:Y)):=a0 ▸ regular.self_of_nhds.continuousAt.tendsto
    have sa:Tendsto (Prod.snd:E→Y) (𝓝 0) (𝓝 0):=continuous_snd.tendsto 0
    let tick:=fun z:E=>(time z.1,z.2)
    have clockC:Continuous time:=by
       by_cases hu:up=true
       · have ht:time=id:=funext (fun x=>by simp [time,orientedStationaryTime,hu])
         rw [ht];exact continuous_id
       · have ht:time=(fun x:ℝ=> -x):=funext (fun x=>by simp [time,orientedStationaryTime,hu])
         rw [ht];exact continuous_id.neg
    have tc:Continuous tick:=(clockC.comp continuous_fst).prodMk continuous_snd
    have tick0:tick (0:E)=0:=Prod.ext zeroTime rfl
    have tt:Tendsto tick (𝓝 (0:E)) (𝓝 0):=by simpa only [tick0] using tc.tendsto (0:E)
    have gt₂:∀ᶠ z:E in 𝓝 0,Rcv i (time z.1) z.2=after z ∧
        Fv (time z.1) (c.symm z.2)=Real.log (a z):=by
      filter_upwards [reg,angles,sa.eventually same,pa.eventually same,pa.eventually (c.open_target.mem_nhds et)] with z gain ang h₁ h₂ nearby
      have actualP:P (time z.1) (c.symm z.2)=c.symm (after z):=Subtype.ext ang.1
      have hh:ActualAffineRead J (J.stationaryPhase z.1 (L (c.symm z.2))) (L (P (time z.1) (c.symm z.2))) (τ z,a z):=by rw [actualP,←h₁,←h₂];exact gain.2.1
      have raw:=interpret z.1 (c.symm z.2) (τ z,a z) hh
      have scalar:(a z)⁻¹=(Bn (time z.1) (P (time z.1) (c.symm z.2))).2:=congrArg Prod.snd raw
      refine ⟨?_,?_⟩
      · change c (P (time z.1) (c.symm z.2))=after z;rw [actualP,c.right_inv nearby]
      · change Real.log ((Bn (time z.1) (P (time z.1) (c.symm z.2))).2)⁻¹=Real.log (a z);rw [←scalar,inv_inv]
    have exactRate:∀ᶠ z:E in 𝓝 0,Rcv i z.1 z.2=after (tick z) ∧ Fv z.1 (c.symm z.2)=Real.log (a (tick z)):=by
      filter_upwards [tt.eventually gt₂] with z t
      simpa only [tick,flip] using t
    rw [show e i i=0 from cz]
    refine ⟨js,ks,η,?_,?_⟩
    · filter_upwards [obs,same] with y pay eq
      exact ⟨pay.1,pay.2.1.trans eq,pay.2.2⟩
    · filter_upwards [eventually_eventually_nhds.mpr exactRate,tt.eventually reg,tt.eventually regular] with z near gain pr
      let s:=time z.1;let x:=z.2
      have sh:Tendsto (fun y:Y=>(z.1,y)) (𝓝 x) (𝓝 z):=(continuous_const.prodMk continuous_id).tendsto _
      have fixedTime:=sh.eventually near
      have angleEq:Rcv i z.1=ᶠ[𝓝 x](fun y:Y=>after (s,y)):=fixedTime.mono (fun y h=>h.1)
      have gainEq:(Fv z.1)∘c.symm=ᶠ[𝓝 x](fun y:Y=>Real.log (a (s,y))):=fixedTime.mono (fun y h=>h.2)
      change ContDiffAt ℝ ∞ after (tick z) at pr
      have slice:ContDiff ℝ ∞ (fun y:Y=>(s,y)):=contDiff_const.prodMk contDiff_id
      have dsp:DifferentiableAt ℝ (fun y:Y=>after (s,y)) x:=(pr.differentiableAt (by simp)).comp x (slice.differentiable (by simp) x)
      refine ⟨dsp.congr_of_eventuallyEq angleEq,?_⟩
      rw [angleEq.self_of_nhds,angleEq.fderiv_eq]
      exact gain.2.2.congr_of_eventuallyEq gainEq
  choose j K η own localLaw using loc
  obtain ⟨w,geometry⟩:=
    @genuine_normal_connection_in_the_physical_writers_of_one_observer_normalized_ordinary_section_has_a_single_intrinsic_angular_covector M S _ _ _ _ _ _ (ℝ×ℝ) ↥C _ _ _ B man J L q e ch j K η own
  have clocks:=@the_original_local_angular_connection_law_on_the_actual_screen_cover_makes_the_oriented_scalar_affine_gain_locally_constant_on_the_whole_pointwise_returning_band (ℝ×ℝ) ↥C _ _ _ B man
    P Bn w e ch η pc zero grp (fun s x=>(pay s x).1.2.1) claw geometry localLaw
  have full(x:C):P T x=x:=Subtype.ext (fix _ x.property)
  have back(x:C):P (-T) x=x:=by calc
    _=P (-T) (P T x):=by rw [full]
    _=x:=by rw [←grp,neg_add_cancel,zero]
  have sameT(x:C):P (time T) x=x:=by
     by_cases hu:up=true
     · simpa only [time,orientedStationaryTime,hu,ite_true] using full x
     · simpa [time,orientedStationaryTime,hu] using back x
  refine ⟨fun x=>(Bn (time T) x).2⁻¹,clocks.2 _ sameT,fun x=>inv_pos.mpr (pay (time T) x).1.2.1,?_⟩
  intro y a ha;exact congrArg (fun v:ℝ=>v⁻¹) (periodGain y a ha)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_true_period_on_an_open_invariant_ordinary_sign_band_of_the_original_mixed_finite_section_has_a_locally_constant_affine_return_multiplier_in_every_actual_intrinsic_normalization
