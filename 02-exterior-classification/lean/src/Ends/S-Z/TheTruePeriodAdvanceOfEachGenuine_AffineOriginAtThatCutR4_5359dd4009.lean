import C30RSeatEndsTheTruePeriodOnEachGenuineMixedComponentWithMissingOriginsHasOneCommonStrictPhysicalBoostAndItsRealAffineHalfRaysHaveThatSameLogarithmicClockR3
import C30RSeatEndsRealCenteredAngularAndAffineReadingsAtZeroTimeDetermineTheJointlySmoothStationaryReceiptAtAllRealTimesInTheirActualNoncompactOrdinaryRoom
import C30RSeatEndsWrittenPhysicalLaunch
import C30RSeatEndsObserverClock
import C30RSeatEndsTheSameCommonPeriodCoversEveryMissingOriginByAnInvariantOpenOrdinaryBandWhoseActualMaximalGeneratorsEachHaveTheirTrueAdvancingAffineModelR3

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open ClassificationInput
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

private theorem normalizedBandReadFromGivenPhysicalObserver
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}{k U b}(dyn:NativeMixedLabelDynamics R F k U b)
    (sg:Bool)(V:Set (edgeOf R.sectionSet))(inv:∀s x,x∈V→F s x∈V)
    (ord:∀x∈V,x.val.point∈(if sg then H.Hplus else H.Hminus))
    (T:ℝ)(tp:0<T)(period:∀x∈V,F T x=x):
    let Ed:=edgeOf R.sectionSet;let Q:=if sg then H else H.horizonTimeReverse
    let P:=fun (s:ℝ)(x:V)=>(⟨F s x.val,inv s _ x.property⟩:V)
    ∀W:(p:M)→TVec p,(∀x:Ed,FutureTimelike Q.g Q.timeDirection x.val.point (W x.val.point))→
     let L:=fun x:V=>(x.val.val.point,horizonObserverNormalize (Q.g x.val.val.point) (k x.val).2.2 (W x.val.val.point))
     ∃B:ℝ→V→ℝ×ℝ,(∀s y,let z:=H.stationaryPhase s (L (P (-s) y))
        ActualAffineRead H (L y) z (B s y) ∧ ∀e,ActualAffineRead H (L y) z e→e=B s y) ∧
      (∀s t y,B (s+t) (P s y)=(readLift (B s (P s y)) (B t y).1,(B s (P s y)).2*(B t y).2)) ∧
      (∀s y e,ActualAffineRead Q (Q.stationaryPhase s (L y)) (L (P (orientedStationaryTime sg s) y)) e →
        reverseRead e=B (orientedStationaryTime sg s) (P (orientedStationaryTime sg s) y)) ∧
      ∀y:V,∀e:ℝ×ℝ,ActualAffineRead H (k y.val).2 (H.stationaryPhase (orientedStationaryTime sg T) (k y.val).2) e→
        ∃c:ℝ,0<c ∧ L y=phaseScale c (k y.val).2 ∧ B (orientedStationaryTime sg T) y=originalAffineGaugeRead c c e:=by
  classical
  intro Ed Q P W future L
  have zero(x:V):P 0 x=x:=Subtype.ext (dyn.zero x.val)
  have add(s t:ℝ)(x:V):P (s+t) x=P s (P t x):=Subtype.ext (dyn.add s t x.val)
  have iffRead(s:ℝ)(y:V):∃!a:ℝ×ℝ,ActualAffineRead H (L y) (H.stationaryPhase s (L (P (-s) y))) a:=by
    let f:=fun t:ℝ=>F t y.val
    let C:=Set.range f
    have per:Periodic f T:=by intro t;change F (t+T) y.val=F t y.val;rw [dyn.add,period _ y.property]
    have fc:Continuous f:=dyn.motion.comp (continuous_id.prodMk continuous_const)
    have compact:IsCompact C:=by change IsCompact (range f);rw [←per.image_Icc tp 0];exact isCompact_Icc.image fc
    have inside:C⊆V:=by rintro _ ⟨u,rfl⟩;exact inv u _ y.property
    have invariant(t:ℝ)(a:C):F t a.val∈C:=by obtain ⟨u,e⟩:=a.property;exact ⟨t+u,(dyn.add t u y.val).trans (congrArg (F t) e)⟩
    let o:C:=⟨y.val,⟨0,dyn.zero y.val⟩⟩
    obtain ⟨read,paid,_⟩:=
      the_normalized_physical_drifts_on_every_original_compact_invariant_ordinary_region_give_one_measured_cocycle
        R F dyn.motion dyn.zero dyn.add k dyn.mark (fun t x=>(dyn.realizes t x (F t x)).mpr rfl) C compact invariant sg
        (fun z hz=>ord z (inside hz)) W future
    exact ⟨read s o,(paid s o).1,(paid s o).2⟩
  let B:=fun s y=>(iffRead s y).choose
  have actual(s:ℝ)(y:V):ActualAffineRead H (L y) (H.stationaryPhase s (L (P (-s) y))) (B s y) ∧
      ∀e,ActualAffineRead H (L y) (H.stationaryPhase s (L (P (-s) y))) e→e=B s y:=(iffRead s y).choose_spec
  refine ⟨B,actual,genuine_stationary_read_cocycle H L P B zero add actual,?_,?_⟩
  · intro s y e he
    let t:=orientedStationaryTime sg s
    have back:P (-t) (P t y)=y:=by rw [←add,neg_add_cancel,zero]
    apply (actual t (P t y)).2
    rw [back];exact actual_read_reverses (revert_local_stationary_read_without_reversing_its_physical_affine_parameter H sg s _ _ e he)
  · intro y e he
    let z:=(k y.val).2;let t:=orientedStationaryTime sg T
    have plus:P T y=y:=Subtype.ext (period _ y.property)
    have minus:P (-T) y=y:=by calc
      _=P (-T) (P T y):=by rw [plus]
      _=y:=by rw [←add,neg_add_cancel,zero]
    have back:P (-t) y=y:=by cases sg <;> simp only [t,orientedStationaryTime,Bool.false_eq_true,ite_false,ite_true,neg_neg] <;> assumption
    have edge:=the_actual_finite_horizon_edge_lies_on_the_two_original_closed_horizons R
    have data:=(dyn.mark.an_ordinary_point_has_a_whole_relative_neighborhood_with_one_physical_sign_and_the_correct_intrinsic_future_generator_for_that_orientation edge y.val sg (ord _ y.property)).self_of_nhds
    obtain ⟨c,cp,sc⟩:=
      (Q.normalizing_either_native_clock_direction_of_a_genuine_ordinary_ray_by_any_future_observer_gives_a_positive_multiple_of_every_intrinsic_future_mark_and_the_same_original_affine_relation
        y.val.val.point data.2.1 z.2 z.2 (W y.val.val.point) data.2.2 (Or.inl data.2.2) (future y.val)).1
    have scale:L y=phaseScale c z:=Prod.ext (dyn.mark y.val).1.symm sc
    obtain ⟨_,lin,_⟩:=H.the_true_stationary_action_on_original_physical_phases_composes_with_the_original_time_sum_and_commutes_with_rescaling_the_physical_velocity
    have charge:=independently_positive_scaling_both_original_phases_transports_the_exact_physical_affine_reading H he cp cp
    have sameRead:originalAffineGaugeRead c c e=B t y:=by
      apply (actual t y).2;rw [back,scale,lin];exact charge
    exact ⟨c,cp,scale,sameRead.symm⟩


/-- Return displacement of the ORIGINAL mark has a positive smooth
representative in the observer-affine gauge. The time and radial shift
are functions on the true label band, not a componentwise arbitrary
choice of additive constants. -/
theorem the_physical_affine_cut_level_above_its_fixed_point_and_its_logarithmic_time_are_smooth_positive_native_angular_data_of_the_same_original_period_return
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}{k U b}(dyn:NativeMixedLabelDynamics R F k U b)
    (up:Bool)(C:Set (edgeOf R.sectionSet))(oc:IsOpen C)(inv:∀s x,x∈C→F s x∈C)
    (side:∀x∈C,x.val.point∈(if up then H.Hplus else H.Hminus))
    (T a:ℝ)(tp:0<T)(gt:1<a)(fix:∀x∈C,F T x=x)
    (orig:∀x:C,ActualCommonPeriodPhysicalHalfRay H up (k x.val).2 T a (Real.log a/T)):
    let Ed:=edgeOf R.sectionSet;let I:=𝓘(ℝ,ℝ×ℝ);let J:=if up then H else H.horizonTimeReverse
    let time:=orientedStationaryTime up
    let P:=fun (s:ℝ)(y:C)=>(⟨F (time s) y.val,inv _ _ y.property⟩:C)
    ∃ch:ChartedSpace (ℝ×ℝ) C,letI:=ch
    ∃man:IsManifold I ∞ C,letI:=man
    ∃(W:(p:M)→TVec p),(∀x:Ed,FutureTimelike J.g J.timeDirection x.val.point (W x.val.point)) ∧
      (∀m:M,∀z∈(extChartAt STModel m).target,ContDiffAt ℝ ∞ (writtenTime W m) z) ∧
      let L:=fun y:C=>(y.val.val.point,horizonObserverNormalize (J.g y.val.val.point) (k y.val).2.2 (W y.val.val.point))
      ∃B:ℝ→C→ℝ×ℝ,(∀i:C,∃N:OriginalNormalizedSmoothNullLeafRoom J i.val.val.point,
          (chartAt (ℝ×ℝ) i) i=0 ∧ ∀y∈(chartAt (ℝ×ℝ) i).source,
          (chartAt (ℝ×ℝ) i) y=(N.read y.val.val.point).2.1) ∧
        ContMDiff I STModel ∞ (fun y:C=>(L y).1) ∧
        (∀y:C,∀v:ℝ×ℝ,v≠0→let D:=mfderiv I STModel (fun u:C=>(L u).1) y v;0<H.g (L y).1 D D) ∧
        (∀i:C,let c:=chartAt (ℝ×ℝ) i;c i=0 ∧ ContDiffAt ℝ ∞ (fun y:ℝ×ℝ=>phaseIn (L i).1 (L (c.symm y))) 0 ∧
          ∀ᶠ y:ℝ×ℝ in 𝓝 0,(L (c.symm y)).1∈(extChartAt STModel (L i).1).source) ∧ ContMDiff (RModel.prod I) I ∞ (fun z:ℝ×C=>P z.1 z.2) ∧
        ContMDiff (RModel.prod I) (RModel.prod RModel) ∞ (fun z:ℝ×C=>B z.1 z.2) ∧
        (∀s y,ActualAffineRead H (L (P s y)) (H.stationaryPhase (time s) (L y)) (B s y)) ∧
        (∀s t y,B (s+t) y=affinePairComposition (B s (P t y)) (B t y)) ∧
        let A₀:=fun y:C=>(B T y).1/(a-1);let κ:=Real.log a/T
        ContMDiff I RModel ∞ A₀ ∧ (∀y,0<A₀ y) ∧
          ContMDiff I RModel ∞ (fun y=>Real.log (A₀ y)/κ) ∧
          ∀y:C,P T y=y ∧ (B T y).2=a⁻¹ ∧ ∀r:ℝ,readLift (B T y) r+A₀ y=a*(r+A₀ y):=by
  classical
  intro Ed I J time P 
  let Y:=ℝ×ℝ;let E:=OriginalOneSheetWidePlane
  let q:=fun y:C=>y.val.val.point
  let Q:=fun (t:ℝ)(y:C)=>(⟨F t y.val,inv _ _ y.property⟩:C)
  have addTime(s t:ℝ):time (s+t)=time s+time t:=by cases up <;> simp [time,orientedStationaryTime,add_comm]
  have zeroTime:time 0=0:=by cases up <;> simp [time,orientedStationaryTime]
  have addQ(s t:ℝ)(y:C):Q (s+t) y=Q s (Q t y):=Subtype.ext (dyn.add s t y.val)
  have zero(y:C):Q 0 y=y:=Subtype.ext (dyn.zero y.val)
  have fold(s t:ℝ)(y:C):P (s+t) y=P s (P t y):=by change Q (time (s+t)) y=Q (time s) (Q (time t) y);rw [addTime,addQ]
  have pcQ:Continuous (fun z:ℝ×C=>Q z.1 z.2):=(dyn.motion.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  have tc:Continuous time:=by
    cases up
    · exact continuous_neg
    · exact continuous_id
  have pc:Continuous (fun z:ℝ×C=>P z.1 z.2):=pcQ.comp ((tc.comp continuous_fst).prodMk continuous_snd)
  have ord(y:C):q y∈(if up then H.Hplus else H.Hminus):=side _ y.property
  have real(y:C):q y∈J.Hplus:=by
    have h:=ord y
    cases up
    · exact ⟨H.horizonTimeReverse_future_horizon.symm ▸ h.1,H.horizonTimeReverse_chronoFuture.symm ▸ h.2⟩
    · exact h
  let C₀:=OriginalExteriorSideGerm.point '' Ed
  have compact:IsCompact C₀:=R.mixed.1.image OriginalExteriorSideGerm.point_continuous
  obtain ⟨W,wf,ws,seedW⟩:=one_global_physical_observer_gives_the_true_smooth_stationary_affine_germ_for_every_intrinsic_mark_in_every_native_ordinary_chart J C₀ compact
  have future(y:Ed):FutureTimelike J.g J.timeDirection y.val.point (W y.val.point):=wf _ ⟨y.val,y.property,rfl⟩
  let L:=fun y:C=>(q y,horizonObserverNormalize (J.g (q y)) (k y.val).2.2 (W (q y)))
  obtain ⟨B₀,pay,claw,interpret,measure⟩:=normalizedBandReadFromGivenPhysicalObserver R dyn up C inv side T tp fix W future
  let G:=fun (s:ℝ)(y:C)=>B₀ (time s) (P s y)
  have measured (s:ℝ)(y:C):ActualAffineRead H (L (P s y)) (H.stationaryPhase (time s) (L y)) (G s y):=by
    have h:Q (-(time s)) (P s y)=y:=by change Q (-(time s)) (Q (time s) y)=y;rw [←addQ,neg_add_cancel,zero]
    have src:ActualAffineRead H (L (P s y)) (H.stationaryPhase (time s) (L (Q (-(time s)) (P s y)))) (G s y):=(pay (time s) (P s y)).1
    rwa [h] at src
  have law(s t:ℝ)(y:C):G (s+t) y=affinePairComposition (G s (P t y)) (G t y):=by
    change B₀ (time (s+t)) (P (s+t) y)=affinePairComposition (B₀ (time s) (P s (P t y))) (B₀ (time t) (P t y))
    rw [addTime,fold]
    exact claw (time s) (time t) (P t y)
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

  have forward(i x:C)(hx:x∈(e i).source):ContMDiffAt I I ∞ (e i) x:=by
    rw [←ch i] at hx ⊢
    exact (contMDiffOn_chart (I:=I) (x:=i)).contMDiffAt ((chartAt _ i).open_source.mem_nhds hx)
  have backward(i:C)(y:ℝ×ℝ)(hy:y∈(e i).target):ContMDiffAt I I ∞ (e i).symm y:=by
    rw [←ch i] at hy ⊢
    exact (contMDiffOn_chart_symm (I:=I) (x:=i)).contMDiffAt ((chartAt _ i).open_target.mem_nhds hy)
  have phys:ContMDiff I STModel ∞ q:=by
    intro i
    have g:q=ᶠ[𝓝 i] (q∘(e i).symm)∘(e i):=((e i).open_source.eventually_mem (cent i)).mono (fun z hz=>congrArg q ((e i).left_inv hz).symm)
    have z₀ : ContMDiffAt I STModel ∞ (q ∘ (e i).symm) ((e i) i) := tgt i _ ((e i).map_source (cent i))
    have z₁ : ContMDiffAt I I ∞ ((e i) : C → ℝ × ℝ) i := forward i i (cent i)
    have z₂ : ContMDiffAt I STModel ∞ ((q∘(e i).symm)∘(e i)) i := z₀.comp i z₁
    exact z₂.congr_of_eventuallyEq g
  have pos:=@ClassificationInput.the_true_section_form_of_the_centered_ordinary_finite_edge_is_positive_definite_because_its_native_angle_derivative_is_the_invertible_actual_chart_row
    M S _ _ _ _ _ _ J ↥C _ B man q real A e ch (fun i x h=>(src i x h).1) phys

  have posH(y:C)(v:ℝ×ℝ)(nv:v≠0):let D:=mfderiv I STModel q y v;0<H.g (q y) D D:=by
    have original:=pos y v nv
    change 0<J.g (q y) (mfderiv I STModel q y v) (mfderiv I STModel q y v) at original
    have same:J.g=H.g:=by cases up <;> rfl
    exact same ▸ original
  have source(i:C):(e i) i=0 ∧ ∃f:Y→ℝ,f 0=0 ∧ ContDiffAt ℝ ∞ f 0 ∧
      ∀ᶠ y:Y in 𝓝 0,q ((e i).symm y)=(A i).actualTimeAngleSweep (f y,y):=
    any_centered_true_ordinary_screen_of_the_actual_marked_cut_recovers_its_own_smooth_height_and_its_genuine_physical_section_germ_from_the_original_reader
      q i real (A i) (e i) (cent i) (fun y h=>(src i y h).1) (tgt i (e i i) ((e i).map_source (cent i)))
  have nativeSeeds(i:C):let c:=e i;c i=0 ∧ ContDiffAt ℝ ∞ (fun y:ℝ×ℝ=>phaseIn (q i) (L (c.symm y))) 0 ∧
        ∀ᶠ y:ℝ×ℝ in 𝓝 0,(L (c.symm y)).1∈(extChartAt STModel (q i)).source:=by
    let p:=q i;let D0:=e i;let RR:=fun y:ℝ×ℝ=>(D0.symm y).val
    obtain ⟨ez,f,fz,fs,rep⟩:=any_centered_true_ordinary_screen_of_the_actual_marked_cut_recovers_its_own_smooth_height_and_its_genuine_physical_section_germ_from_the_original_reader q i real (A i) D0 (cent i) (fun u h=>(src i u h).1) (tgt i (D0 i) (D0.map_source (cent i)))
    have center:D0.symm (0:ℝ×ℝ)=i:=by rw [←ez];exact D0.left_inv (cent i)
    have target:(0:ℝ×ℝ)∈D0.target:=ez ▸ D0.map_source (cent i)
    have cont:ContinuousAt D0.symm (0:ℝ×ℝ):=D0.symm.continuousOn.continuousAt (D0.open_target.mem_nhds target)
    have rt:Tendsto RR (𝓝 0) (𝓝 i.val):=(congrArg Subtype.val center) ▸ (continuous_subtype_val.continuousAt.comp cont).tendsto
    have mark:=rt.eventually (dyn.mark.an_ordinary_point_has_a_whole_relative_neighborhood_with_one_physical_sign_and_the_correct_intrinsic_future_generator_for_that_orientation (the_actual_finite_horizon_edge_lies_on_the_two_original_closed_horizons R) i.val up (ord i))
    let j:=fun y:ℝ×ℝ=>(A i).actualTimeAngleSweep (f y,y)
    let v:=fun y:ℝ×ℝ=>(k (RR y)).2.2
    let ps:=fun y:ℝ×ℝ=>(j y,horizonObserverNormalize (J.g (j y)) (v y) (W (j y)))
    have src:∀ᶠ y in 𝓝 (0:ℝ×ℝ),j y∈J.Hplus ∧ FutureTimelike J.g J.timeDirection (j y) (W (j y)) ∧ J.trueOrientedOrdinaryHorizonVelocity (j y) (v y):=by
      filter_upwards [rep,mark] with y eq h
      have eq':(RR y).val.point=j y:=eq
      rw [←eq']; exact ⟨h.2.1,future (RR y),h.2.2⟩
    have seeded:=the_same_native_section_graph_and_smooth_future_observer_give_the_joint_true_written_position_and_normalized_physical_velocity_of_every_intrinsic_one_sheet_launch J p (real i) (A i) W (future i.val) ws f fz fs v src
    have eqs:∀ᶠ y in 𝓝 (0:ℝ×ℝ),L (D0.symm y)=ps y:=by
      filter_upwards [rep] with y h
      have eq':(RR y).val.point=j y:=h
      exact congrArg (fun m:M=>(m,horizonObserverNormalize (J.g m) (v y) (W m))) eq'
    refine ⟨ez,seeded.1.congr_of_eventuallyEq (eqs.mono (fun y v=>congrArg (phaseIn p) v)),?_⟩
    filter_upwards [eqs,seeded.2] with y eq hy
    change (L (D0.symm y)).1∈(extChartAt STModel p).source
    rwa [eq]
  have stage(i:C):∃(Z:ℝ×Y→Y)(b:ℝ×Y→ℝ×ℝ),Z 0=0 ∧ ContDiffAt ℝ ∞ Z 0 ∧ ContDiffAt ℝ ∞ b 0 ∧
      ∀ᶠ w:ℝ×Y in 𝓝 0,0<(b w).2 ∧ P w.1 ((e i).symm w.2)=(e i).symm (Z w) ∧ G w.1 ((e i).symm w.2)=reverseRead (b w):=by
    let c:=e i;let N:=A i;let Rcv:=fun y:Y=>(c.symm y).val
    obtain ⟨zc,f,f0,fs,hit⟩:=source i
    have xt:(0:Y)∈c.target:=zc ▸ c.map_source (cent i)
    have ix:c.symm (0:Y)=i:=by rw [←zc];exact c.left_inv (cent i)
    have ct:Tendsto c.symm (𝓝 (0:Y)) (𝓝 i):=ix ▸ (c.symm.continuousAt xt).tendsto
    have rt:Tendsto Rcv (𝓝 (0:Y)) (𝓝 i.val):=continuous_subtype_val.continuousAt.tendsto.comp ct
    let Z:=fun a:E=>(N.read (J.flow.eval a.1 (N.actualTimeAngleSweep (0,a.2)))).2.1
    obtain ⟨returns,bs,re⟩:=
      the_original_observer_and_the_physical_stationary_generator_recipient_are_smooth_in_the_chosen_section_reconstruction_not_just_in_some_other_chart
        R F k dyn.mark dyn.realizes up W i.val (ord i) seedW N f Rcv f0 fs rt hit
    obtain ⟨angular,zeroZ,_,_⟩:=N.the_jointly_smooth_native_ordinary_screen_motion_satisfies_the_original_Killing_group_law_as_a_single_germ_in_two_times_and_the_angle_even_though_its_section_may_move
    refine ⟨Z,returns,zeroZ.self_of_nhds,angular.self_of_nhds,bs,?_⟩
    filter_upwards [re] with w h
    have eq:P w.1 (c.symm w.2)=c.symm (Z w):=Subtype.ext h.1
    have phased:ActualAffineRead J (J.stationaryPhase w.1 (L (c.symm w.2))) (L (P w.1 (c.symm w.2))) (returns w):=h.2
    exact ⟨phased.2.1,eq,(interpret _ _ _ phased).symm⟩
  have reg:=actual_receiving_angular_and_affine_screen_germs_propagate_both_displacement_and_speed_jointly_to_every_real_time_on_the_original_open_band
    P G pc fold (fun s y=>(measured s y).2.1) law e (fun i=>⟨ch i,(source i).1⟩) stage
  have posQ(y:C):Q T y=y:=Subtype.ext (fix _ y.property)
  have negQ(y:C):Q (-T) y=y:=by calc
    _=Q (-T) (Q T y):=by rw [posQ]
    _=y:=by rw [←addQ,neg_add_cancel,zero]
  have around(y:C):P T y=y:=by cases up <;> simp only [P,time,orientedStationaryTime,Bool.false_eq_true,ite_false,ite_true] <;> first | exact negQ y | exact posQ y
  have ret(y:C):0<(G T y).1 ∧ (G T y).2=a⁻¹:=by
    obtain ⟨v,vd,_,gain,reading,_⟩:=orig y
    obtain ⟨c,cp,_,prices⟩:=measure y v reading
    change 0<(B₀ (time T) (P T y)).1 ∧ (B₀ (time T) (P T y)).2=a⁻¹
    rw [around,prices]
    refine ⟨div_pos vd cp,?_⟩
    change c*v.2/c=a⁻¹
    rw [show c*v.2/c=v.2 by field_simp [cp.ne'],←gain,inv_inv]
  let A₀:=fun y:C=>(G T y).1/(a-1)
  let κ:=Real.log a/T
  have ap:0<a:=zero_lt_one.trans gt
  have kp:0<κ:=div_pos (Real.log_pos gt) tp
  have Apos(y:C):0<A₀ y:=div_pos (ret y).1 (sub_pos.mpr gt)
  have GR:ContMDiff I (RModel.prod RModel) ∞ (G T):=reg.2.comp (contMDiff_const.prodMk contMDiff_id)
  have aR:ContMDiff I RModel ∞ A₀:=GR.fst.div₀ contMDiff_const (fun _=>(sub_pos.mpr gt).ne')
  refine ⟨B,man,W,future,ws,G,?_,phys,posH,(fun i=>by rw [ch i];exact nativeSeeds i),reg.1,reg.2,measured,law,aR,Apos,?_,?_⟩
  · intro i;rw [ch i];exact ⟨A i,(source i).1,fun y h=>(src i y h).1.symm⟩
  · apply ContMDiff.div₀ _ contMDiff_const (fun _=>kp.ne')
    intro y
    exact (contMDiffAt_iff_contDiffAt.mpr (Real.contDiffAt_log.mpr (Apos y).ne')).comp y (aR y)
  · intro y
    refine ⟨around y,(ret y).2,?_⟩
    intro r
    change r/(G T y).2+(G T y).1+(G T y).1/(a-1)=a*(r+(G T y).1/(a-1))
    rw [(ret y).2,div_inv_eq_mul]
    field_simp [(sub_pos.mpr gt).ne'] <;> ring
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_physical_affine_cut_level_above_its_fixed_point_and_its_logarithmic_time_are_smooth_positive_native_angular_data_of_the_same_original_period_return
