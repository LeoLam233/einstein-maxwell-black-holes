import C30RSeatEndsAnActualCountedOrdinaryComponentOwnsOneAllTimeNormalizedPhysicalNullClockOnItsFullUnreplacedGeneratorSheetWithExactlyConstantGravityAndTheOriginalStationaryScaleR3
import C30RSeatEndsAnActualPositiveStationaryClockRecutKeepsEveryUnchangedAngularMetricColumnAndDefinesTheUniqueTrueTransverseNullAcrossTheWholeReparametrizedSheetR3
import C30RSeatEndsTheTrueNormalizedClockOnAnOriginalAffineGeneratorIsASmoothPositiveReparametrizationOfExactlyTheSameWholeMaterialSheetIncludingAllNativeAngles
import C30RSeatEndsEveryNormalizedOrdinaryPhysicalClockHasTheExactNondegenerateOrDoubleZeroRadialLongitudinalPriceOnItsOwnOriginalSmoothGaussianTube
import C30RSeatEndsGenuineOrientedTimeSheet
import C30RSeatEndsTrueMaterialExterior
import C30RSeatEndsLocalPhysicalCollarCut
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- Time-normalize on the actual material generators before launching the
transverse exponential.  Original g, F, the stationary action and original
finite labels are retained. The signed chart and its positive DOC tube are
built for that new exponential, not borrowed from a different foliation. -/
theorem the_original_counted_ordinary_component_has_one_normalized_signed_Gaussian_tube_at_its_own_constant_surface_gravity_with_the_true_DOC_side_and_both_original_fields_at_every_time
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}{k U b}(dyn:NativeMixedLabelDynamics R F k U b)
    (c:edgeComponents R.sectionSet)(up:Bool)
    (ord:∀l∈c.val,l.val.point∈(if up then H.Hplus else H.Hminus)) (period:ℝ)(pp:0<period)(fix:∀x∈c.val,F period x=x):
    let C:=c.val;let Q:=if up then H else H.horizonTimeReverse;let q:=fun y:C=>y.val.val.point
    ∃(chart:ChartedSpace (ℝ×ℝ) C)(P:StationaryFlow C)(κ:ℝ)(T₀:C→ℝ)(V:ℝ×C→M)(N:(w:ℝ×C)→TVec (V w)),
      letI :ChartedSpace (ℝ×ℝ) C:=chart
      let I:=𝓘(ℝ,ℝ×ℝ);let A:=RModel.prod I;let D:=fun w=>mfderiv A STModel V w
      let Λ:=fun (r:ℝ)(w:ℝ×C)=>(V w,r • N w)
      let J:=fun (r:ℝ)(w:ℝ×C)=>Q.actualExpBase (Λ r w)
      IsManifold I ∞ C ∧ (∀s (y:C),(P.eval s y).val=F (orientedStationaryTime up s) y.val) ∧
      (∀t y,ActualRegularLogGaussianPrice H V J κ t y) ∧ (∀w,V w∈Q.Hplus) ∧ ContMDiff I RModel ∞ T₀ ∧ (∃B:ℝ,∀y,|T₀ y|≤B) ∧
      (∀y,V (T₀ y,y)=q y) ∧ ContMDiff A I ∞ (fun z:ℝ×C=>P.eval z.1 z.2) ∧
      ContMDiff A STModel ∞ V ∧ (∀w,Injective (D w)) ∧
      (∀w a b,Q.g (V w) (D w a) (D w b)=H.actualOrdinarySectionForm q w.2 a.2 b.2) ∧
      (∀y a,a≠0→0<H.actualOrdinarySectionForm q y a a) ∧
      (∀w,Q.g (V w) (D w (1,0)) (Q.timeDirection (V w))<0) ∧
      (∀w,Q.g (V w) (D w (1,0)) (N w)=1 ∧ (∀a:ℝ×ℝ,Q.g (V w) (D w (0,a)) (N w)=0) ∧ Q.g (V w) (N w) (N w)=0) ∧
      (∀s w,H.stationaryPhase (orientedStationaryTime up s) (V w,N w)=(V (w.1+s,P.eval s w.2),N (w.1+s,P.eval s w.2))) ∧
      (∀t y,∀ᶠ z:ℝ×(ℝ×C) in 𝓝 (0,(t,y)),J z.1 z.2∈H.outside ↔ 0<z.1) ∧
      (∃ε>0,∃j:↥(Ioo (0:ℝ) ε)→ℝ×C→H.actualOutsideOpen,
        (∀r w,(j r w).val=J r.val w) ∧
        (∀r t w,(j r (w.1+t,P.eval t w.2)).val=H.flow.eval (orientedStationaryTime up t) (j r w).val) ∧
        let b:=fun z:↥(Ioo (0:ℝ) ε)×C=>H.actualOrbitProjection (j z.1 (0,z.2))
        ∀h:↥(Ioo (0:ℝ) ε)×C→ℝ,∀z,H.actualOrbitProjection (j z.1 (h z,z.2))=b (z.1,P.eval (-(h z)) z.2)) ∧
      ∃δ>0,∀r∈Ioo (-δ) δ,∀w:ℝ×C,Q.Flight 1 (Λ r w) (Q.actualExpPhase (Λ r w)) ∧
        (∀s,J r (w.1+s,P.eval s w.2)=H.flow.eval (orientedStationaryTime up s) (J r w)) ∧
        velocity (fun s:ℝ=>J r (w.1+s,P.eval s w.2)) 0=Q.T (J r w) ∧
        ∀s,∀a b:TVec (J r w),
          let L:=mfderiv STModel STModel (Q.flow.eval s) (J r w)
          Q.g (J r (w.1+s,P.eval s w.2)) (L a) (L b)=H.g (J r w) a b ∧
          Q.F (J r (w.1+s,P.eval s w.2)) (L a) (L b)=H.F (J r w) a b:=by
  classical
  intro C Q q
  obtain ⟨mark,observer,mv,wt,ch,P,B,h,K,κ,data,account,gain,oldShift,newShift,cs,price⟩:=
    every_actual_ordinary_component_has_one_normalized_clock_on_the_whole_original_material_sheet_with_constant_physical_nonaffinity_and_the_same_spacetime_translation_at_every_real_stationary_time R dyn c up ord period pp fix
  letI :ChartedSpace (ℝ×ℝ) ↥C:=ch
  let I:=𝓘(ℝ,ℝ×ℝ)
  let A:=RModel.prod I
  let L:=fun x:C=>(q x,horizonObserverNormalize (Q.g (q x)) (mark x.val).2.2 (observer (q x)))
  let θ:=fun w:ℝ×C=>nativeWeightedAffineClock (fun t y=>K (t,y)) period κ w.1 w.2
  let Vold:=fun w:ℝ×C=>(H.originalCenteredAffinePhase (L w.2) (K w)).1
  let V:=fun w:ℝ×C=>(H.originalCenteredAffinePhase (L w.2) (θ w)).1
  let γ:=H.actualOrdinarySectionForm q
  obtain ⟨man,zp,gp,ps,reads,pos,isom,qs,ks,kr,rk,vs,ir,gr,vact,vel,old,_⟩:=data
  letI :IsManifold I ∞ ↥C:=man
  obtain ⟨rangeEq,dom,stat,jets⟩:=price
  have kt(t:ℝ)(y:C):∃a>0,HasDerivAt (fun u:ℝ=>K (u,y)) a t:=by
    obtain ⟨a,ap,d,_⟩:=vel (t,y);exact ⟨a,ap,d⟩
  have nt(t:ℝ)(y:C):∃a>0,HasDerivAt (fun u:ℝ=>θ (u,y)) a t ∧ HasDerivAt (deriv (fun u:ℝ=>θ (u,y))) (κ*a) t:=by
    obtain ⟨a,ap,d,dd,_⟩:=jets t y;exact ⟨a,ap,d,dd⟩
  obtain ⟨changeTime,ts,krθ,bij,der⟩:=two_positive_smooth_readings_of_the_whole_same_affine_generator_on_every_native_angle_have_a_jointly_smooth_positive_change_of_time_which_preserves_the_original_label K θ ks cs kt (fun t y=>by obtain ⟨a,ap,da,_⟩:=nt t y;exact ⟨a,ap,da⟩) (fun y=>(rangeEq y).2)
  have ki(y:C):StrictMono (fun t:ℝ=>K (t,y)):=by
    apply strictMono_of_deriv_pos
    intro t;obtain ⟨a,ap,da⟩:=kt t y;simpa only [da.deriv] using ap
  have trans(s t:ℝ)(y:C):changeTime (t+s,P s y)=changeTime (t,y)+s:=by
    apply (ki (P s y)).injective
    change K (changeTime (t+s,P s y),P s y)=K (changeTime (t,y)+s,P s y)
    calc
      _=θ (t+s,P s y):=krθ _
      _=readLift (B s y) (θ (t,y)):=newShift s t y
      _=readLift (B s y) (K (changeTime (t,y),y)):=congrArg (readLift (B s y)) (krθ (t,y)).symm
      _=_:=(oldShift s _ y).symm
  have sameFun:(Vold∘(fun w:ℝ×C=>(changeTime w,w.2)))=V:=by
    funext w;change (H.originalCenteredAffinePhase (L w.2) (K (changeTime w,w.2))).1=_
    rw [krθ]
  have gQ:Q.g=H.g:=by cases up <;> rfl
  have fQ:Q.F=H.F:=by cases up <;> rfl
  have ef(s:ℝ):Q.flow.eval s=H.flow.eval (orientedStationaryTime up s):=by cases up <;> rfl
  have es(s:ℝ)(w:ℝ×C):Vold (w.1+s,P s w.2)=Q.flow.eval s (Vold w):=by rw [ef];exact vact s w
  have sign0(w:ℝ×C):Q.g (Vold w) (mfderiv A STModel Vold w (1,0)) (Q.timeDirection (Vold w))<0:=by
    obtain ⟨_,_,_,_,f⟩:=vel w;exact f
  have gg(w:ℝ×C)(a b:ℝ×(ℝ×ℝ)):Q.g (Vold w) (mfderiv A STModel Vold w a) (mfderiv A STModel Vold w b)=γ w.2 a.2 b.2:=by
    rw [gQ];exact gr w a b
  have newGeom:=the_reparametrized_physical_horizon_has_the_same_positive_angular_Gram_and_a_genuine_transverse_null_on_its_own_all_time_levels Q P Vold changeTime γ zp gp ps vs ir gg sign0 es pos ts trans der
  dsimp only at newGeom
  rw [sameFun] at newGeom
  obtain ⟨csV,rank,metric,moveV,sign,N,normal,eq⟩:=newGeom
  let P₀:StationaryFlow ↥C:=⟨P,zp,gp⟩
  let D:=fun w=>mfderiv A STModel V w
  let J:=fun (r:ℝ)(w:ℝ×C)=>Q.actualExpBase (V w,r • N w)
  have one(w:ℝ×C):Q.g (V w) (D w (1,0)) (N w)=1 ∧ (∀a:ℝ×ℝ,Q.g (V w) (D w (0,a)) (N w)=0) ∧ Q.g (V w) (N w) (N w)=0:=
    ⟨(normal w).1,(normal w).2.1,(normal w).2.2.1⟩
  have truePrice(t:ℝ)(y:C):ActualRegularLogGaussianPrice H V J κ t y:=
    every_original_signed_Gaussian_chart_of_the_same_normalized_material_clock_has_its_real_inverse_radial_metric_row_and_longitudinal_derivative_minus_twice_its_true_surface_gravity H Q gQ V γ N L κ θ nt (fun _=>rfl) (fun w=>dom w.1 w.2) csV rank metric pos sign one t y
  have tsur(y:C):range (fun t:ℝ=>(t,y).1)=range (fun t:ℝ=>changeTime (t,y)):=by
    rw [(bij y).surjective.range_eq];exact range_id
  have idreg:ContMDiff A RModel ∞ (fun w:ℝ×C=>w.1):=contMDiff_fst
  obtain ⟨back,bs,backLaw,_,_⟩:=two_positive_smooth_readings_of_the_whole_same_affine_generator_on_every_native_angle_have_a_jointly_smooth_positive_change_of_time_which_preserves_the_original_label changeTime Prod.fst ts idreg der (fun t y=>⟨1,zero_lt_one,hasDerivAt_id t⟩) tsur
  let oldTime:=fun y:C=>regularPhysicalSheetTime P (fun s z=>B s (P (-s) z)) h (0,y)
  let T₀:=fun y:C=>back (oldTime y,y)
  have reg₀:ContMDiff I RModel ∞ T₀:=bs.comp (old.1.prodMk contMDiff_id)
  have initialV(y:C):V (T₀ y,y)=q y:=calc
    _=Vold (changeTime (T₀ y,y),y):=(congrFun sameFun (T₀ y,y)).symm
    _=Vold (oldTime y,y):=congrArg (fun t:ℝ=>Vold (t,y)) (backLaw (oldTime y,y))
    _=q y:=old.2 y
  letI :T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
  obtain ⟨l,lc⟩:=c.property
  have compact:IsCompact C:=by change IsCompact c.val;rw [←lc];exact ((H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 l).2.1
  letI :CompactSpace ↥C:=isCompact_iff_compactSpace.mp compact
  have bnd:∃b:ℝ,∀y:C,|T₀ y|≤b:=by
    obtain ⟨b,hb⟩:=(isCompact_range reg₀.continuous.abs).bddAbove
    exact ⟨b,fun y=>hb (mem_range_self y)⟩
  have initial(y:C):(L y).1∈Q.Hplus:=by
    have hp:=ord y.val y.property
    cases up
    · exact ⟨H.horizonTimeReverse_future_horizon.symm ▸ hp.1,H.horizonTimeReverse_chronoFuture.symm ▸ hp.2⟩
    · exact hp
  have actual0:∀w:ℝ×C,Vold w∈Q.Hplus:=the_attained_affine_parameter_in_the_original_stationary_cocycle_always_gives_an_event_on_the_same_actual_visible_horizon H up P B L K zp gp reads initial (fun w=>(kr w).1)
  have actual(w:ℝ×C):V w∈Q.Hplus:=(congrFun sameFun w) ▸ actual0 (changeTime w,w.2)
  have side:=(the_compact_smooth_native_material_sheet_and_its_actual_stationary_null_normal_pay_the_whole_positive_original_DOC_its_local_opposite_side_and_the_true_reference_factorization Q P₀ V γ N csV rank metric pos sign one (fun w=>(normal w).2.2.2) actual eq).1
  have out:Q.outside=H.outside:=by cases up;exact H.horizonTimeReverse_outside;rfl
  have signed(t:ℝ)(y:C):∀ᶠ z:ℝ×(ℝ×C) in 𝓝 (0,(t,y)),Q.actualExpBase (V z.2,z.1 • N z.2)∈H.outside ↔ 0<z.1:=by
    filter_upwards [side t y] with z hz
    exact ((Set.ext_iff.mp out (Q.actualExpBase (V z.2,z.1 • N z.2))).symm).trans hz
  have trueFields:=the_true_compact_native_clock_and_its_own_time_angle_metric_pay_a_single_uniform_positive_radius_for_every_genuine_physical_stationary_time_and_angle Q P₀ V γ N csV rank metric pos sign one eq
  have equiv(s:ℝ)(w:ℝ×C):H.stationaryPhase (orientedStationaryTime up s) (V w,N w)=(V (w.1+s,P s w.2),N (w.1+s,P s w.2)):=by
    have e:Q.stationaryPhase s (V w,N w)=H.stationaryPhase (orientedStationaryTime up s) (V w,N w):=by cases up <;>rfl
    exact e.symm.trans (eq s w)
  refine ⟨ch,P₀,κ,T₀,V,N,man,account,truePrice,actual,reg₀,bnd,initialV,ps,csV,rank,metric,pos,sign,one,equiv,signed,?_,?_⟩
  · let J:=fun (r:ℝ)(w:ℝ×C)=>Q.actualExpBase (V w,r • N w)
    have outer(y:C):∀ᶠ z:ℝ×C in 𝓝 (0,y),0<z.1→J z.1 (0,z.2)∈H.outside:=by
      let f:=fun w:ℝ×C=>(w.1,((0:ℝ),w.2))
      have cv:Continuous f:=continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
      exact (cv.continuousAt.tendsto.eventually (signed 0 y)).mono (fun _ hz=>hz.mpr)
    obtain ⟨δ,dp,all⟩:=trueFields
    have ef(s:ℝ):Q.flow.eval s=H.flow.eval (orientedStationaryTime up s):=by cases up <;> rfl
    obtain ⟨ε,ep,_,j,ev,move,fac⟩:=the_whole_original_transported_positive_collar_is_in_the_actual_DOC_and_every_height_including_the_actual_recut_factors_through_its_own_genuine_zero_time_reference H P₀ (orientedStationaryTime up) J δ dp outer (fun r hr t w=>((all r ⟨(neg_lt_zero.mpr dp).trans hr.1,hr.2⟩ w).2.2.1 t).trans (congrFun (ef t) _))
    exact ⟨ε,ep,j,ev,move,fac⟩
  · obtain ⟨δ,pos,all⟩:=trueFields
    refine ⟨δ,pos,?_⟩
    intro r hr w
    obtain ⟨flight,phase,flow,time,fields⟩:=all r hr w
    have ef(s:ℝ):Q.flow.eval s=H.flow.eval (orientedStationaryTime up s):=by cases up <;> rfl
    exact ⟨flight,fun s=>(flow s).trans (congrFun (ef s) _),time,fun s a b=>by
      have trueF:=fields s a b
      exact ⟨trueF.1.trans (congrArg (fun g:MetricField M=>g _ a b) gQ),trueF.2.trans (congrArg (fun f:MetricField M=>f _ a b) fQ)⟩⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_counted_ordinary_component_has_one_normalized_signed_Gaussian_tube_at_its_own_constant_surface_gravity_with_the_true_DOC_side_and_both_original_fields_at_every_time
