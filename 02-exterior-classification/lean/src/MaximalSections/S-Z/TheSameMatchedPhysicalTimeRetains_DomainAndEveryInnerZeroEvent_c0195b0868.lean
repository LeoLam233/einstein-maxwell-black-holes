import C30RTod5TheSameHarmonicADMOuterClockAndRoundFillingWriterEnterTheOriginalInnerRosterAtOneActualLateThresholdR2
import C30RTod5TheOneMatchedStationaryProductUsesEveryPrescribedDeepClockZeroEventWithoutChangingAnyPhysicalEndR2

namespace EMClassification.Tod4
open Set Filter Function Topology C30RSeatEnds WedgeEdge ClassificationInput
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {H:ClassificationInput (M:=M) (S:=S)} {τ:ℝ}

/-- These are the spatial domain data of the already chosen Cartesian
and rounded log-polar charts. No chart is chosen when taking the
actual glued-affine clock or its original ADM gauge. -/
def C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains (D:RestActualOriginalPhysicalEndReceipt H τ)
    (k:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel)
    (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×ActualEndUnitSphere))(B:ℝ):Prop :=
    let Q:=OrbitSpace H.flow H.outside
    letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    ∃ R₀:ℝ,R₀<B ∧ D.productRadius≤R₀ ∧ D.cutRadius≤R₀ ∧ k.target={y|R₀<‖y‖} ∧
      e.source={q|q∈k.source∧B<‖k q‖} ∧
      ContMDiffOn CutModel CutModel ∞ k k.source ∧ ContMDiffOn CutModel CutModel ∞ k.symm k.target ∧
      ∀y∈k.target,(D.product (0,k.symm y)).val=
        restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y)

/-- Carry the exact written horizontal domains through true time matching. -/
theorem c30rTod5_all_original_inner_clocks_and_the_true_harmonic_outer_clock_match_with_both_forms_of_their_real_cartesian_domains
    {J:Type*}[Finite J] (adm:RestActualOriginalPhysicalEndReceipt H τ)
    (r:ℝ)(r0:H.R<r)
    (C₀:ActualGraphNativeLogClockCollars (OrbitSpace H.flow H.outside) (Option J))
    (raw:(C₀.room none : Set (OrbitSpace H.flow H.outside))=H.actualTailQuotient '' {u:H.FarLabel|r<‖u.val‖})
    (rad:∀u:H.FarLabel,r<‖u.val‖→C₀.depth none (H.actualTailQuotient u)=Real.log ‖u.val‖)
    (d:J→ℝ)(late:∀i,C₀.start (some i)≤d i)
    (actual:∀i:J,C30RTod5ActualDeepEndClock adm (C₀.above (some i) (d i)) (C₀.depth (some i)))
    (v:SpaceModel) (vR:H.R<‖v‖) :
    let Q:=OrbitSpace H.flow H.outside
    letI : ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    letI : Fact (Module.finrank ℝ SpaceModel=2+1):=⟨finrank_euclideanSpace_fin⟩
    ∃ (B:ℝ) (k:OpenPartialHomeomorph Q SpaceModel) (eAF:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))
      (C:ActualGraphNativeLogClockCollars Q (Option J))
      (N:RestActualOriginalPhysicalEndReceipt H τ) (T:M→ℝ),
      0<B ∧ eAF.target=Ioi (Real.log B)×ˢ(univ:Set ActualEndUnitSphere) ∧
      (C.room none : Set Q)=eAF.source ∧ C.depth none=(fun q=>(eAF q).1) ∧
      ContMDiffOn CutModel (RModel.prod (𝓡 2)) ∞ eAF eAF.source ∧
      ContMDiffOn (RModel.prod (𝓡 2)) CutModel ∞ eAF.symm eAF.target ∧
      (∀ q∈eAF.source,(eAF q).1=Real.log ‖k q‖ ∧ (eAF q).2.val=‖k q‖⁻¹ • k q) ∧
      C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains adm k eAF B ∧
      (∀ i:J,C.room (some i)=C₀.room (some i) ∧ C.start (some i)=C₀.start (some i) ∧ C.depth (some i)=C₀.depth (some i)) ∧
      ContMDiffOn STModel RModel ∞ T H.outside ∧
      (∀ p∈H.outside,∀ w:TVec p,FutureCausal H.g H.timeDirection p w→
        0<actualStationaryRealTangent (mfderiv STModel RModel T p w)) ∧
      (∀p:H.actualOutsideOpen,N.product.symm p=(T p.val,H.actualOrbitProjection p)) ∧
      N.a=adm.a ∧ N.m=adm.m ∧ N.electric=adm.electric ∧ N.magnetic=adm.magnetic ∧
      N.twist=adm.twist ∧ (∀ z,N.A.inverseChart z=adm.A.inverseChart z) ∧
      ∃ (a s:Option J→ℝ) (E:∀ i,C30RTod5ActualDeepEndClock adm (C.above i (a i)) (C.depth i)),
      (∀ i,C.start i≤a i) ∧ ((E none).t=c30rTod5OriginalADMAffineClock adm) ∧
      (∀ i:J,(E (some i)).t=(actual i).t) ∧
      ∀ i p,H.actualOrbitProjection p∈C.above i (max (a i) (s i))→T=ᶠ[𝓝 p.val](E i).t := by
  classical
  intro Q
  letI : ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  letI : Fact (Module.finrank ℝ SpaceModel=2+1):=⟨finrank_euclideanSpace_fin⟩
  obtain ⟨B,k,eAF,C,A,At,far,Bp,tar,_,outRoom,outDepth,_,es,ei,read,_,outerDomains,retain⟩ :=
    c30rTod5_the_original_harmonic_far_writer_and_true_affine_clock_join_the_same_counted_inner_rooms_while_keeping_its_actual_cartesian_chart_domains H τ adm C₀ r r0 raw rad
  have roomEq(i:J):(C₀.above (some i) (d i): Set Q)=(C.above (some i) (d i): Set Q) := by
    change (C₀.room (some i):Set Q) ∩ (C₀.depth (some i)) ⁻¹' Ioi (d i) =
      (C.room (some i):Set Q) ∩ (C.depth (some i)) ⁻¹' Ioi (d i)
    rw [(retain i).1,(retain i).2.2]
  let c : Option J→ℝ | none=>C.start none | some i=>d i
  have ca(i:Option J):C.start i≤c i:=by
    cases i with
    | none=>exact le_rfl
    | some i=>exact (retain i).2.1.trans_le (late i)
  let E : ∀ i,C30RTod5ActualDeepEndClock adm (C.above i (c i)) (C.depth i)
    | none=>A
    | some i=>c30rTod5_retypeTheSameActualEndClock adm (roomEq i) (retain i).2.2.symm (actual i)
  have Etime(i:J):(E (some i)).t=(actual i).t:=
    c30rTod5_retypeTheSameActualEndClock_time adm (roomEq i) (retain i).2.2.symm (actual i)
  let K:=C.retainFromActualDepths c ca
  let data : C30RTod5ActualLogCollarClockInputs adm K :=
    {t:=fun i=>(E i).t,ell:=fun i=>(E i).ell,tS:=fun i=>(E i).tS,ellS:=fun i=>(E i).ellS
     readEll:=fun i=>(E i).readEll,affine:=fun i=>(E i).affine,future:=fun i=>(E i).future
     c:=fun i=>(E i).c,k:=fun i=>(E i).k,cp:=fun i=>(E i).cp,kp:=fun i=>(E i).kp
     physicalFrame:=fun i=>(E i).frame}
  have fair (d:ℝ) : ∃ B:ℝ,∀ y:SpaceModel,B<‖y‖→
      ∃p:H.actualOutsideOpen,
        p.val=restMassActualOriginalHarmonicTailPoint H adm.a adm.a0 adm.m adm.A.inverseChart (restTimeWrittenSlice τ y) ∧
        (adm.product.symm p).2∈K.above none d ∧ data.t none p.val=0 := by
    obtain ⟨B,F⟩:=far (max (c none) d)
    refine ⟨B,fun y Y=>?_⟩
    obtain ⟨p,old,P,z⟩:=F y Y
    let q:Q:=(adm.product.symm p).2
    have h : max (c none) d < C.depth none q := P.2
    have pk : q∈K.above none d := by
      change q∈C.above none (c none) ∧ d<C.depth none q
      exact ⟨⟨P.1,(le_max_left _ _).trans_lt h⟩,(le_max_right _ _).trans_lt h⟩
    exact ⟨p,old,pk,z⟩
  obtain ⟨N,T,s,TS,sign,prod,read',na,nm,ne,nb,nt,inv⟩ :=
    data.rebases_the_same_original_rest_receipt_to_the_matched_temporal_time adm K v vR none fair
  refine ⟨B,k,eAF,C,N,T,Bp,tar,outRoom,outDepth,es,ei,read,outerDomains,retain,TS,sign,prod,na,nm,ne,nb,nt,inv,c,s,E,ca,At,Etime,?_⟩
  intro i p P
  let q:Q:=H.actualOrbitProjection p
  have z : max (c i) (s i)<C.depth i q := P.2
  have pk : q∈K.above i (s i) := by
    change q∈C.above i (c i) ∧ s i<C.depth i q
    exact ⟨⟨P.1,(le_max_left _ _).trans_lt z⟩,(le_max_right _ _).trans_lt z⟩
  exact read' i p pk


set_option backward.isDefEq.respectTransparency false

/-- All true inner products are retimed before the finite atlas is
assembled. The harmonic far collar then replaces only the old raw outer
collar. This is the same actual orbit compact cut, with each true
inner chart, cofinal thresholds and clock germ retained. -/
theorem c30rTod5_the_same_original_inner_rims_make_the_matched_temporal_product_with_the_exact_actual_cartesian_and_logarithmic_outer_domains
    {I:Type*}[Finite I] {Y:I→Type*}[∀ i,TopologicalSpace (Y i)][∀ i,CompactSpace (Y i)]
    (adm:RestActualOriginalPhysicalEndReceipt H τ)
    (C:ActualGraphNativeLogClockCollars (OrbitSpace H.flow H.outside) (Option I))
    (r:ℝ)(r0:H.R<r)
    (outer:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×ActualEndUnitSphere))
    (ot:outer.target=Ioi (Real.log r)×ˢ(univ:Set ActualEndUnitSphere))
    (os:(C.room none:Set (OrbitSpace H.flow H.outside))=outer.source)
    (rsource:outer.source=H.actualTailQuotient '' {u:H.FarLabel|r<‖u.val‖})
    (od:C.depth none=fun q=>(outer q).1)
    (start:Real.log r<C.start none)
    (rad:∀u:H.FarLabel,r<‖u.val‖→(outer (H.actualTailQuotient u)).1=Real.log ‖u.val‖)
    (U:∀ i:I,C30RTod5OneActualNormalizedInnerRimClock adm (Y:=Y i) C (some i))
    (v:SpaceModel)(vR:H.R<‖v‖):
    let Q:=OrbitSpace H.flow H.outside
    letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    letI:Fact (Module.finrank ℝ SpaceModel=2+1):=⟨finrank_euclideanSpace_fin⟩
    ∃ (A:ActualGraphNativeLogClockCollars Q (Option I))
      (eAF:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))
      (k:OpenPartialHomeomorph Q SpaceModel)(B:ℝ)(N:RestActualOriginalPhysicalEndReceipt H τ)(t:M→ℝ),
      0<B ∧ eAF.target=Ioi (Real.log B)×ˢ(univ:Set ActualEndUnitSphere) ∧
      (A.room none:Set Q)=eAF.source ∧ A.depth none=(fun q=>(eAF q).1) ∧
      ContMDiffOn CutModel (RModel.prod (𝓡 2)) ∞ eAF eAF.source ∧
      ContMDiffOn (RModel.prod (𝓡 2)) CutModel ∞ eAF.symm eAF.target ∧
      (∀q∈eAF.source,(eAF q).1=Real.log ‖k q‖ ∧ (eAF q).2.val=‖k q‖⁻¹ • k q) ∧
      C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains adm k eAF B ∧
      (∀i:I,(A.room (some i):Set Q)=(U i).chart.source ∧
        A.start (some i)=(U i).cut ∧ A.depth (some i)=fun q=>((U i).chart q).1) ∧
      ContMDiffOn STModel RModel ∞ t H.outside ∧
      (∀p∈H.outside,∀w:TVec p,FutureCausal H.g H.timeDirection p w→
        0<actualStationaryRealTangent (mfderiv STModel RModel t p w)) ∧
      (∀p:H.actualOutsideOpen,N.product.symm p=(t p.val,H.actualOrbitProjection p)) ∧
      N.a=adm.a ∧ N.m=adm.m ∧ N.electric=adm.electric ∧ N.magnetic=adm.magnetic ∧
      N.twist=adm.twist ∧ (∀z,N.A.inverseChart z=adm.A.inverseChart z) ∧
      ∃a:Option I→ℝ, (∀j,A.start j≤a j) ∧
      (∀p,H.actualOrbitProjection p∈A.above none (a none)→t=ᶠ[𝓝 p.val]c30rTod5OriginalADMAffineClock adm) ∧
      ∀ i p,H.actualOrbitProjection p∈A.above (some i) (a (some i))→t=ᶠ[𝓝 p.val](U i).time.t := by
  classical
  intro Q
  letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  letI:Fact (Module.finrank ℝ SpaceModel=2+1):=⟨finrank_euclideanSpace_fin⟩
  let room:Option I→TopologicalSpace.Opens Q
    | none=>C.room none
    | some i=>⟨(U i).chart.source,(U i).chart.open_source⟩
  let dep:Option I→Q→ℝ
    | none=>C.depth none
    | some i=>fun q=>((U i).chart q).1
  let a:Option I→ℝ | none=>C.start none | some i=>(U i).cut
  have sr(j:Option I):(room j:Set Q)⊆(C.room j:Set Q):=by
    cases j with
    | none => exact Subset.rfl
    | some j => exact (U j).source
  have sky(i:I)(d:ℝ)(h:(U i).cut≤d):
      (U i).chart.source∩(fun q=>((U i).chart q).1) ⁻¹' Ici d=
        (U i).chart.symm '' (Ici d×ˢ(univ:Set (Y i))):=
    c30rTod5_a_late_real_end_slice_is_exactly_the_image_in_its_own_inverse (U i).chart _ (by
      rw [(U i).target]
      exact fun _ t=>⟨(U i).deep.trans_le (h.trans t.1),t.2⟩)
  have shell(i:I)(d:ℝ):
      (U i).chart.source∩(fun q=>((U i).chart q).1) ⁻¹' Icc (U i).cut d=
        (U i).chart.symm '' (Icc (U i).cut d×ˢ(univ:Set (Y i))):=
    c30rTod5_a_late_real_end_slice_is_exactly_the_image_in_its_own_inverse (U i).chart _ (by
      rw [(U i).target]
      exact fun _ t=>⟨(U i).deep.trans_le t.1.1,t.2⟩)
  have basic(i:I):
      (U i).chart.source∩(fun q=>((U i).chart q).1) ⁻¹' Ioi (U i).cut=
        (U i).chart.symm '' (Ioi (U i).cut×ˢ(univ:Set (Y i))):=
    c30rTod5_a_late_real_end_slice_is_exactly_the_image_in_its_own_inverse (U i).chart _ (by
      rw [(U i).target]
      exact fun _ t=>⟨(U i).deep.trans t.1,t.2⟩)
  let c:Option I→ℝ | none=>C.start none | some i=>(U i).cofinal.choose
  have late(j:Option I):C.start j≤c j:=by
    cases j with | none=>exact le_rfl | some j=>exact (U j).cofinal.choose_spec.1
  have retreat(j:Option I):(C.above j (c j):Set Q)⊆(room j:Set Q)∩(dep j)⁻¹'Ioi (a j):=by
    cases j with
    | none=>exact Subset.rfl
    | some j=>
      change (C.above (some j) (U j).cofinal.choose:Set Q)⊆
        (U j).chart.source∩(fun q=>((U j).chart q).1) ⁻¹' Ioi (U j).cut
      rw [basic j]
      exact (U j).cofinal.choose_spec.2
  have cd(j:Option I):ContinuousOn (dep j) (room j:Set Q):=by
    cases j with | none=>exact C.continuousDepth none | some j=>exact (U j).chart.continuousOn.fst
  have openLate(j:Option I):IsOpen ((room j:Set Q)∩(dep j)⁻¹'Ioi (a j)):=
    (cd j).isOpen_inter_preimage (room j).isOpen isOpen_Ioi
  let K:ActualGraphNativeLogClockCollars Q (Option I):=
    { room:=room,depth:=dep,start:=a,continuousDepth:=cd,
      separate:=fun i j h=>(C.separate i j h).mono (sr i) (sr j),
      closedHigh:=by
        intro j d h
        cases j with
        | none=>exact C.closedHigh none d h
        | some j=>
          change IsClosed ((U j).chart.source∩(fun q=>((U j).chart q).1) ⁻¹' Ici d)
          rw [sky j d h]
          exact (U j).closed d h,
      compactSlab:=by
        intro j d h
        cases j with
        | none=>exact C.compactSlab none d h
        | some j=>
          change IsCompact ((U j).chart.source∩(fun q=>((U j).chart q).1) ⁻¹' Icc (U j).cut d)
          rw [shell j]
          have inc:Icc (U j).cut d×ˢ(univ:Set (Y j))⊆(U j).chart.target:=by
            rw [(U j).target]
            exact fun _ t=>⟨(U j).deep.trans_le t.1.1,t.2⟩
          exact (isCompact_Icc.prod isCompact_univ).image_of_continuousOn ((U j).chart.symm.continuousOn.mono inc),
      initialComplement:=by
        refine (c30rTod5_the_old_native_log_clock_book_has_compact_complement_at_every_later_individual_depth C c late).of_isClosed_subset
          (isOpen_iUnion openLate).isClosed_compl ?_
        intro q h Hq
        obtain ⟨j,jq⟩:=mem_iUnion.mp Hq
        exact h (mem_iUnion.mpr ⟨j,retreat j jq⟩) }
  have st:K.start=a:=rfl
  have ks(i:I):(K.room (some i):Set Q)=(U i).chart.source:=rfl
  have kd(i:I):K.depth (some i)=(fun q=>((U i).chart q).1):=rfl
  have raw:(K.room none:Set Q)=H.actualTailQuotient '' {u:H.FarLabel|r<‖u.val‖}:=os.trans rsource
  have qr:∀u:H.FarLabel,r<‖u.val‖→K.depth none (H.actualTailQuotient u)=Real.log ‖u.val‖:=by
    intro u h
    change C.depth none (H.actualTailQuotient u)=_
    rw [od]
    exact rad u h
  have eqRoom(i:I):{q:Q|q∈(U i).chart.source ∧ (U i).cut<((U i).chart q).1}=
      (K.above (some i) (U i).cut:Set Q):=by
    change _ = (K.room (some i):Set Q)∩(K.depth (some i)) ⁻¹' Ioi (U i).cut
    rw [ks i,kd i]
    rfl
  let E(i:I):C30RTod5ActualDeepEndClock adm (K.above (some i) ((U i).cut)) (K.depth (some i)) :=
    c30rTod5_retypeTheSameActualEndClock adm (eqRoom i) (kd i).symm (U i).time
  have Etime(i:I):(E i).t=(U i).time.t:=
    c30rTod5_retypeTheSameActualEndClock_time adm (eqRoom i) (kd i).symm (U i).time
  have ready(i:I):K.start (some i)≤(U i).cut := le_of_eq (congrFun st (some i))
  obtain ⟨B,k,eAF,A,N,t,Bp,tar,ar,ad,fs,bs,fr,outerDomains,retain,ts,tp,prod,s₁,s₂,s₃,s₄,s₅,s₆,l,m,F,la,far,innerTime,germ⟩:=
    c30rTod5_all_original_inner_clocks_and_the_true_harmonic_outer_clock_match_with_both_forms_of_their_real_cartesian_domains adm r r0 K raw qr (fun i=>(U i).cut) ready E v vR
  refine ⟨A,eAF,k,B,N,t,Bp,tar,ar,ad,fs,bs,fr,outerDomains,?_,ts,tp,prod,s₁,s₂,s₃,s₄,s₅,s₆,(fun j=>max (l j) (m j)),?_,?_,?_⟩
  · intro i
    exact ⟨(congrArg (fun j:TopologicalSpace.Opens Q=>(j:Set Q)) (retain i).1).trans (ks i),
      (retain i).2.1.trans (congrFun st (some i)),(retain i).2.2.trans (kd i)⟩
  · exact fun j=>(la j).trans (le_max_left _ _)
  · intro p hp
    rw [←far]
    exact germ none p hp
  · intro i p hp
    rw [←Etime i,←innerTime i]
    exact germ (some i) p hp


/-- Match the time only after all physical zero sections have been
selected. All true deep events on those sections are preserved when
the original harmonic AF clock is joined on the whole exterior. -/
theorem c30rTod5_the_same_original_temporal_product_keeps_the_true_cartesian_outer_domains_and_all_of_the_actual_inner_zero_events
    {I:Type*}[Finite I] {Y:I→Type*}[∀ i,TopologicalSpace (Y i)][∀ i,CompactSpace (Y i)]
    (adm:RestActualOriginalPhysicalEndReceipt H τ)
    (C:ActualGraphNativeLogClockCollars (OrbitSpace H.flow H.outside) (Option I))
    (r:ℝ)(r0:H.R<r)
    (outer:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×ActualEndUnitSphere))
    (ot:outer.target=Ioi (Real.log r)×ˢ(univ:Set ActualEndUnitSphere))
    (os:(C.room none:Set (OrbitSpace H.flow H.outside))=outer.source)
    (rsource:outer.source=H.actualTailQuotient '' {u:H.FarLabel|r<‖u.val‖})
    (od:C.depth none=fun q=>(outer q).1)
    (start:Real.log r<C.start none)
    (rad:∀u:H.FarLabel,r<‖u.val‖→(outer (H.actualTailQuotient u)).1=Real.log ‖u.val‖)
    (U:∀ i:I,C30RTod5OneActualNormalizedInnerRimClock adm (Y:=Y i) C (some i))
    (write:∀i:I,ℝ→Y i→M)
    (event:∀i s,s>(U i).cut→∀y,∃h:write i s y∈H.outside,
      (U i).chart.symm (s,y)=H.actualOrbitProjection ⟨write i s y,h⟩ ∧ (U i).time.t (write i s y)=0)
    (v:SpaceModel)(vR:H.R<‖v‖):
    let Q:=OrbitSpace H.flow H.outside
    letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    letI:Fact (Module.finrank ℝ SpaceModel=2+1):=⟨finrank_euclideanSpace_fin⟩
    ∃ (A:ActualGraphNativeLogClockCollars Q (Option I))
      (eAF:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))
      (k:OpenPartialHomeomorph Q SpaceModel)(B:ℝ)(N:RestActualOriginalPhysicalEndReceipt H τ)(t:M→ℝ),
      0<B ∧ eAF.target=Ioi (Real.log B)×ˢ(univ:Set ActualEndUnitSphere) ∧
      (A.room none:Set Q)=eAF.source ∧ A.depth none=(fun q=>(eAF q).1) ∧
      ContMDiffOn CutModel (RModel.prod (𝓡 2)) ∞ eAF eAF.source ∧
      ContMDiffOn (RModel.prod (𝓡 2)) CutModel ∞ eAF.symm eAF.target ∧
      (∀q∈eAF.source,(eAF q).1=Real.log ‖k q‖ ∧ (eAF q).2.val=‖k q‖⁻¹ • k q) ∧
      C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains adm k eAF B ∧
      (∀i:I,(A.room (some i):Set Q)=(U i).chart.source ∧
        A.start (some i)=(U i).cut ∧ A.depth (some i)=fun q=>((U i).chart q).1) ∧
      ContMDiffOn STModel RModel ∞ t H.outside ∧
      (∀p∈H.outside,∀w:TVec p,FutureCausal H.g H.timeDirection p w→
        0<actualStationaryRealTangent (mfderiv STModel RModel t p w)) ∧
      (∀p:H.actualOutsideOpen,N.product.symm p=(t p.val,H.actualOrbitProjection p)) ∧
      N.a=adm.a ∧ N.m=adm.m ∧ N.electric=adm.electric ∧ N.magnetic=adm.magnetic ∧
      N.twist=adm.twist ∧ (∀z,N.A.inverseChart z=adm.A.inverseChart z) ∧
      ∃a:Option I→ℝ, (∀j,A.start j≤a j) ∧
      (∀p,H.actualOrbitProjection p∈A.above none (a none)→t=ᶠ[𝓝 p.val]c30rTod5OriginalADMAffineClock adm) ∧
      (∀ i p,H.actualOrbitProjection p∈A.above (some i) (a (some i))→t=ᶠ[𝓝 p.val](U i).time.t) ∧
      ∀i s,s>a (some i)→∀y,t (write i s y)=0 := by
  classical
  intro Q
  obtain ⟨A,eAF,k,B,N,T,Bp,tar,Ar,Ad,As,Ai,AF,outerDomains,retain,Smooth,Time,product,sa,sm,se,sb,sw,sv,a,al,far,inner⟩:=
    c30rTod5_the_same_original_inner_rims_make_the_matched_temporal_product_with_the_exact_actual_cartesian_and_logarithmic_outer_domains
      adm C r r0 outer ot os rsource od start rad U v vR
  refine ⟨A,eAF,k,B,N,T,Bp,tar,Ar,Ad,As,Ai,AF,outerDomains,retain,Smooth,Time,product,sa,sm,se,sb,sw,sv,a,al,far,inner,?_⟩
  intro i s hs y
  have earlier:(U i).cut<s:=((retain i).2.1.symm.trans_le (al (some i))).trans_lt hs
  obtain ⟨hp,hq,zero⟩:=event i s earlier y
  let q:H.actualOutsideOpen:=⟨write i s y,hp⟩
  have sMem:(s,y)∈(U i).chart.target:=by
    rw [(U i).target]
    exact ⟨(U i).deep.trans earlier,mem_univ _⟩
  have inRoom:H.actualOrbitProjection q∈A.above (some i) (a (some i)):=by
    change H.actualOrbitProjection q∈(A.room (some i):Set Q) ∧ a (some i)<A.depth (some i) (H.actualOrbitProjection q)
    rw [(retain i).1,(retain i).2.2,←hq]
    refine ⟨(U i).chart.map_target sMem,?_⟩
    change a (some i)<((U i).chart ((U i).chart.symm (s,y))).1
    rw [(U i).chart.right_inv sMem]
    exact hs
  exact (inner i q inRoom).eq_of_nhds.trans zero

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_all_original_inner_clocks_and_the_true_harmonic_outer_clock_match_with_both_forms_of_their_real_cartesian_domains
#print axioms EMClassification.Tod4.c30rTod5_the_same_original_inner_rims_make_the_matched_temporal_product_with_the_exact_actual_cartesian_and_logarithmic_outer_domains
#print axioms EMClassification.Tod4.c30rTod5_the_same_original_temporal_product_keeps_the_true_cartesian_outer_domains_and_all_of_the_actual_inner_zero_events
