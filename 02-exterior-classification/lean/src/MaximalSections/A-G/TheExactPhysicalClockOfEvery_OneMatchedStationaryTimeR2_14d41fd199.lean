import C30RTod5TheSameHarmonicADMOuterClockAndRoundFillingWriterEnterTheOriginalInnerRosterAtOneActualLateThreshold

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


/-- Reindex the same physical clock by equal open subsets and depth
functions. In particular this transport does not choose a time. -/
def c30rTod5_retypeTheSameActualEndClock (adm:RestActualOriginalPhysicalEndReceipt H τ)
    {U V:Set (OrbitSpace H.flow H.outside)}
    {d e:OrbitSpace H.flow H.outside→ℝ}
    (same:U=V)(sameDepth:d=e)(K:C30RTod5ActualDeepEndClock adm U d):
    C30RTod5ActualDeepEndClock adm V e := same ▸ (sameDepth ▸ K)

theorem c30rTod5_retypeTheSameActualEndClock_time
    (adm:RestActualOriginalPhysicalEndReceipt H τ)
    {U V:Set (OrbitSpace H.flow H.outside)}
    {d e:OrbitSpace H.flow H.outside→ℝ}
    (same:U=V)(sameDepth:d=e)(K:C30RTod5ActualDeepEndClock adm U d):
    (c30rTod5_retypeTheSameActualEndClock adm same sameDepth K).t=K.t := by
  subst V
  subst e
  rfl

/-- The genuine harmonic ADM exterior is patched to the actual
physical inner clocks, including those which have changed their angular
label and fixed radial normalization inside their old physical rooms.
This construction uses no old, merely preliminary end clock. -/
theorem c30rTod5_every_exact_inner_clock_and_the_same_original_harmonic_AF_clock_produce_one_real_global_matched_temporal_stationary_product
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
  obtain ⟨B,k,eAF,C,A,At,far,Bp,tar,_,outRoom,outDepth,_,es,ei,read,_,retain⟩ :=
    c30rTod5_the_original_harmonic_far_writer_and_true_affine_clock_join_the_same_counted_inner_rooms_and_supply_the_exact_ADM_zero_cut_at_every_depth H τ adm C₀ r r0 raw rad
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
  refine ⟨B,k,eAF,C,N,T,Bp,tar,outRoom,outDepth,es,ei,read,retain,TS,sign,prod,na,nm,ne,nb,nt,inv,c,s,E,ca,At,Etime,?_⟩
  intro i p P
  let q:Q:=H.actualOrbitProjection p
  have z : max (c i) (s i)<C.depth i q := P.2
  have pk : q∈K.above i (s i) := by
    change q∈C.above i (c i) ∧ s i<C.depth i q
    exact ⟨⟨P.1,(le_max_left _ _).trans_lt z⟩,(le_max_right _ _).trans_lt z⟩
  exact read' i p pk

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_every_exact_inner_clock_and_the_same_original_harmonic_AF_clock_produce_one_real_global_matched_temporal_stationary_product
