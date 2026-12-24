import C30RTod5TheExactPhysicalClockOfEveryNormalizedInnerProductAndTheOriginalHarmonicOuterClockProduceOneMatchedStationaryTimeR2
import C30RTod5TheCofinalPhysicalEndReplacementKeepsTheSameOriginalOrbitCoreAndNativeClockWindows

namespace EMClassification.Tod4
open Set Filter Function Topology
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 {H:ClassificationInput (M:=M) (S:=S)} {τ:ℝ}

local notation "Ω" => (ℝ×ℝ)
local notation "P₃" => (ModelWithCorners.prod RModel 𝓘(ℝ,Ω))

/-- One physical end has only one genuine quotient coordinate for all
late truncations. The actual time derivatives are registered in this
same logarithmic variable. The old label is kept as the angular carrier,
even when its time-zero angular parameter has been changed. -/
structure C30RTod5OneActualNormalizedInnerRimClock
    (adm:RestActualOriginalPhysicalEndReceipt H τ)
    {I Y:Type*}[TopologicalSpace Y]
    (C:ActualGraphNativeLogClockCollars (OrbitSpace H.flow H.outside) I)(i:I) where
  charted : ChartedSpace Ω Y
  manifold : letI:ChartedSpace Ω Y:=charted; IsManifold 𝓘(ℝ,Ω) ∞ Y
  chart:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×Y)
  low : ℝ
  cut : ℝ
  deep : low<cut
  source : chart.source⊆(C.room i:Set (OrbitSpace H.flow H.outside))
  target : chart.target=Ioi low×ˢ(univ:Set Y)
  closed : ∀ b,cut≤b→IsClosed (chart.symm '' (Ici b×ˢ(univ:Set Y)))
  cofinal : ∃b,C.start i≤b ∧ (C.above i b : Set (OrbitSpace H.flow H.outside))⊆
      chart.symm '' (Ioi cut×ˢ(univ:Set Y))
  smooth : letI:ChartedSpace Ω Y:=charted
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    ContMDiffOn CutModel P₃ ∞ chart chart.source ∧ ContMDiffOn P₃ CutModel ∞ chart.symm chart.target
  time : C30RTod5ActualDeepEndClock adm {q|q∈chart.source ∧ cut<(chart q).1} (fun q=>(chart q).1)

/-- All true inner products are retimed before the finite atlas is
assembled. The harmonic far collar then replaces only the old raw outer
collar. This is the same actual orbit compact cut, with each true
inner chart, cofinal thresholds and clock germ retained. -/
theorem c30rTod5_the_same_exact_normalized_inner_packets_and_actual_far_chart_make_one_compact_cut_and_one_whole_original_temporal_product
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
  obtain ⟨B,k,eAF,A,N,t,Bp,tar,ar,ad,fs,bs,fr,retain,ts,tp,prod,s₁,s₂,s₃,s₄,s₅,s₆,l,m,F,la,far,innerTime,germ⟩:=
    c30rTod5_every_exact_inner_clock_and_the_same_original_harmonic_AF_clock_produce_one_real_global_matched_temporal_stationary_product adm r r0 K raw qr (fun i=>(U i).cut) ready E v vR
  refine ⟨A,eAF,k,B,N,t,Bp,tar,ar,ad,fs,bs,fr,?_,ts,tp,prod,s₁,s₂,s₃,s₄,s₅,s₆,(fun j=>max (l j) (m j)),?_,?_,?_⟩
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

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.C30RTod5OneActualNormalizedInnerRimClock
#print axioms EMClassification.Tod4.c30rTod5_the_same_exact_normalized_inner_packets_and_actual_far_chart_make_one_compact_cut_and_one_whole_original_temporal_product
