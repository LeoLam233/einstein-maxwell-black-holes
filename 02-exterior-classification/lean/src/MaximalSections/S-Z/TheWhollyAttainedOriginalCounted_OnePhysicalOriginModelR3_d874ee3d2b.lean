import C30RTod5ACofinalNativePhysicalClockAndItsOwnLateChartGiveTheExactInnerRimPacketWithNoClockChoiceR2
import C30RTod5ASmoothTrueBalancedNormalTubePaysTheSamePolarQuotientAnglesOnItsOriginalCountedLabelR2
import C30RTod5TheOriginalLateLogChangeOnlyRestrictsTheVerySameOrbitReaderAndItsExactPhysicalInverseR2
import C30RTod5EveryTrueWhollyAttainedMixedCountedEndOwnsOneActualBalancedAffineClockAtAllOfItsOwnPositiveNormalPairsR5
import C30RTod5TheFixedFullyAttainedBalancedTubeSuppliesTheExactClockAlreadyUsedByItsDiagonalReference
import C30RTod5TheSameFullyAttainedCountedEndHasItsOneLiteralBalancedDiagonalOrbitProductWithoutAssumingTheOldAngularTimeCorrectionSmoothR2

namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology WedgeEdge ClassificationInput Tod4 Tod3.RestHarmonic
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "N₄" => (ModelWithCorners.prod I₂ I₂)
local notation "I₃" => (ModelWithCorners.prod RModel I₂)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- When the old counted reference carried a continuous angle-phase,
rewrite the physical orbit fibre, not the smoothness of that phase.
Both smooth directions, the exterior time and the true diagonal all
come from this one originally attained physical normal room. -/
theorem the_same_fully_attained_counted_component_supplies_one_smooth_true_diagonal_rim_packet_with_the_actual_original_time_zero_and_radius
    {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)
    {ι:Type*}(book:ActualGraphNativeLogClockCollars (OrbitSpace H.flow H.outside) ι)(i:ι)
    (R:OriginalC30RSignedDegreeSection H)(x:SpaceModel)(xR:H.R<‖x‖)
    (c:edgeComponents R.sectionSet)[CompactSpace ↥c.val][Nonempty ↥c.val][T2Space ↥c.val]
    (φ:↥c.val→H.originalPhysicalSeparatedDoubleSurface)
    (emb:IsOpenEmbedding φ)(kc:IsCompact (range φ))(kn:IsConnected (range φ))
    (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
    (D:PhysicalReferenceForOneOriginalMark R c)(reg:OriginalAttainedMarkedPhysicalCountingSource R c φ B D)
    (T:ℝ)(Tp:0<T)(period:∀y,D.P.eval T y=y)
    (pc:Continuous (fun z:ℝ×↥c.val=>D.P.eval z.1 z.2))
    (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×↥c.val))
    (room:(book.room i:Set (OrbitSpace H.flow H.outside))=e.source)
    (depth:book.depth i=fun q=>(e q).1)
    (b:ℝ)(bp:0<b)(ba:b<D.a)
    (et:e.target=Ioi (-Real.log b)×ˢ(univ:Set ↥c.val))
    (closed:∀s> -Real.log b,IsClosed (e.symm '' (Ici s×ˢ(univ:Set ↥c.val))))
    (read:∀s> -Real.log b,∀y:↥c.val,∃r:↥(Ioo (0:ℝ) D.a),r.val=Real.exp (-s)∧e.symm (s,y)=D.b (r,y)) :
    ∃ packet:C30RTod5OneActualNormalizedInnerRimClock adm (Y:=↥c.val) book i,
    let X:=H.originalPhysicalSeparatedDoubleSurface
    let K:TopologicalSpace.Opens X:=⟨range φ,emb.isOpen_range⟩
    ∃ch:ChartedSpace Ω X, letI:ChartedSpace Ω X:=ch
    ∃ (h w:X→ℝ)(κ:ℝ)(t ρ:M→ℝ)(η:ℝ),
      let G:=actualWhollyAttainedNormalizedCornerEvent B h w
      let q (m:↥K):M:=m.val.val.point
      let k (m:↥K):SpaceTimeModel:=Real.exp (-w m.val) • (B m.val).gaugedOutgoing (h m.val)
      let n (m:↥K):SpaceTimeModel:=Real.exp (w m.val) • (B m.val).gaugedIncoming (h m.val)
      let Y (z:Ω×↥K):M:=H.actualExpBase (originalCornerNormalPhase q k n z.2 z.1.1 z.1.2)
      IsManifold I₂ ∞ X ∧ 0<κ ∧ 0<η ∧ packet.time.t=t ∧
      (∀p,(packet.chart p).1=(e p).1) ∧
      (∀W:Set ℝ,packet.chart.symm '' (W×ˢ(univ:Set ↥c.val))=e.symm '' (W×ˢ(univ:Set ↥c.val))) ∧
      (∀u v y,Y ((u,v),⟨φ y,mem_range_self y⟩)=G (φ y) u v) ∧
      (∀u v:ℝ,0<u→0<v→Real.sqrt (u*v)<η→∀y:↥c.val,
        G (φ y) u v∈H.outside ∧ ρ (G (φ y) u v)=Real.sqrt (u*v) ∧
        t (G (φ y) u v)=(Real.log u-Real.log v)/(2*κ)) ∧
      (∀s y u v,G (φ y) u v∈H.outside→
        H.flow.eval s (G (φ y) u v)=G (φ (D.P.eval s y)) (Real.exp (κ*s)*u) (Real.exp (-(κ*s))*v)) ∧
      (∀ y,D.P.eval T y=y) ∧
      (∀m:↥K,
        (∀ᶠ z:Ω×↥K in 𝓝 (0,m),∃E:OpenPartialHomeomorph (Ω×↥K) M,
          z∈E.source ∧ Y=ᶠ[𝓝 z]E ∧ ContMDiffAt N₄ STModel ∞ Y z ∧ ContMDiffAt STModel N₄ ∞ E.symm (Y z)) ∧
        Y (0,m)=q m ∧
        (∀u v:Ω,(show SpaceTimeModel from mfderiv N₄ STModel Y (0,m) (u,v))=
          u.1 • k m+u.2 • n m+(show SpaceTimeModel from mfderiv I₂ STModel q m v)) ∧
        H.g (q m) (k m) (k m)=0 ∧ H.g (q m) (n m) (n m)=0 ∧ H.g (q m) (k m) (n m)=1/2 ∧
        FutureCausal H.g H.timeDirection (q m) (k m) ∧ FutureCausal H.g H.timeDirection (q m) (-(n m)) ∧
        ∀v:Ω,let z:SpaceTimeModel:=mfderiv I₂ STModel q m v
          H.g (q m) (k m) z=0 ∧ H.g (q m) (n m) z=0 ∧ (v≠0→0<H.g (q m) z z)) ∧
      ∀s>packet.cut,∀y:↥c.val,
        let r:=Real.exp (-s)
        let p:=actualWhollyAttainedNormalizedCornerEvent B h w (φ y) r r
        ∃hp:p∈H.outside,packet.chart.symm (s,y)=H.actualOrbitProjection ⟨p,hp⟩ ∧
          packet.time.t p=0 ∧ ρ p=r := by
  classical
  let Q:=OrbitSpace H.flow H.outside
  letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  let X:=H.originalPhysicalSeparatedDoubleSurface
  let K:TopologicalSpace.Opens X:=⟨range φ,emb.isOpen_range⟩
  let mark:↥c.val≃ₜ↥K:=emb.isEmbedding.toHomeomorph
  letI:CompactSpace ↥K:=isCompact_iff_compactSpace.mp kc
  have cont(y:↥c.val):Continuous (fun s:ℝ=>D.P.eval s y):=pc.comp (continuous_id.prodMk continuous_const)
  obtain ⟨ch,h,w,κ,t,ρ,η,l,man,qs,ps,hp,kp,ηp,ηb,ws,aff,dep,physical,move,eqY,signed,lc,orb,cover⟩:=
    c30rTod5_the_same_wholly_attained_positive_period_pays_the_whole_affine_log_clock_and_its_angular_bundle_with_the_actual_continuous_old_phase
      R x xR c φ emb kc kn B D reg T Tp period cont e b bp ba et read
  letI:ChartedSpace Ω X:=ch
  letI:IsManifold I₂ ∞ X:=man
  let G (a b':ℝ)(y:↥c.val):M:=actualWhollyAttainedNormalizedCornerEvent B h w (φ y) a b'
  let q (m:↥K):M:=m.val.val.point
  let kn₀(m:↥K):SpaceTimeModel:=Real.exp (-w m.val) • (B m.val).gaugedOutgoing (h m.val)
  let kn₁(m:↥K):SpaceTimeModel:=Real.exp (w m.val) • (B m.val).gaugedIncoming (h m.val)
  let Y (z:Ω×↥K):M:=H.actualExpBase (originalCornerNormalPhase q kn₀ kn₁ z.2 z.1.1 z.1.2)
  have param(a b':ℝ)(y:↥c.val):Y ((a,b'),mark y)=G a b' y:=eqY a b' y
  obtain ⟨eqv,_,_,_⟩:=a_positive_angular_return_of_the_same_wholly_attained_counted_end_has_one_mark_and_gauge_independent_strictly_expanding_normal_multiplier
    R x xR c φ emb.isOpen_range kn B D reg T Tp period
  let PK:ℝ×↥K→↥K:=fun z=>⟨H.originalDoubleKillingLabel z.1 z.2.val,by
    obtain ⟨y,hy⟩:=z.2.property
    exact ⟨D.P.eval z.1 y,by rw [eqv,hy]⟩⟩
  have common(s:ℝ)(y:↥c.val):PK (s,mark y)=mark (D.P.eval s y):=Subtype.ext (eqv s y).symm
  have fullSmooth:ContMDiff I₃ I₂ ∞ PK:=by
    have ls:ContMDiff I₃ I₃ ∞ (fun z:ℝ×↥K=>(z.1,z.2.val)):=
      contMDiff_fst.prodMk ((contMDiff_subtype_val (U:=K)).comp contMDiff_snd)
    exact (ContMDiff.subtypeVal_comp_iff (I:=I₃) (I':=I₂) K _).mp (ps.comp ls)
  have near(m:↥K):∀ᶠ z:Ω×↥K in 𝓝 (0,m),0<z.1.1→0<z.1.2→
      ∃E:OpenPartialHomeomorph (Ω×↥K) M,z∈E.source∧Y=ᶠ[𝓝 z]E∧
        ContMDiffAt N₄ STModel ∞ Y z∧ContMDiffAt STModel N₄ ∞ E.symm (Y z):=
    (signed m).1.mono (fun _ E _ _=>E)
  have rpos(r:ℝ)(hr:r∈Ioo (0:ℝ) η)(t:ℝ):
      Real.sqrt ((r*Real.exp (κ*t))*(r*Real.exp (-(κ*t))))=r:=by
    rw [show (r*Real.exp (κ*t))*(r*Real.exp (-(κ*t)))=r^2 by
      calc
        _=r^2*(Real.exp (κ*t)*Real.exp (-(κ*t))):=by ring
        _=r^2:=by rw [←Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]]
    exact Real.sqrt_sq hr.1.le
  have flight(r:ℝ)(hr:r∈Ioo (0:ℝ) η)(w':ℝ×↥c.val)(s:ℝ):
      Y ((r*Real.exp (κ*(w'.1+s)),r*Real.exp (-(κ*(w'.1+s)))),mark (D.P.eval s w'.2))=
       H.flow.eval s (Y ((r*Real.exp (κ*w'.1),r*Real.exp (-(κ*w'.1))),mark w'.2)):=by
    let a:=r*Real.exp (κ*w'.1)
    let d:=r*Real.exp (-(κ*w'.1))
    have ap:0<a:=mul_pos hr.1 (Real.exp_pos _)
    have dp:0<d:=mul_pos hr.1 (Real.exp_pos _)
    have ma:Real.exp (κ*s)*a=r*Real.exp (κ*(w'.1+s)):=by
      dsimp only [a];rw [mul_add,Real.exp_add];ring
    have md:Real.exp (-(κ*s))*d=r*Real.exp (-(κ*(w'.1+s))):=by
      dsimp only [d];rw [mul_add,neg_add,Real.exp_add];ring
    rw [param,param]
    have z:=move s w'.2 a d (physical a d ap dp ((rpos r hr w'.1).trans_lt hr.2) w'.2).1
    rw [ma,md] at z
    exact z.symm
  obtain ⟨A,_,k,ks,kt,kread,event,cutImage⟩:=
    c30rTod5_the_same_corner_recut_is_a_homeomorphism_of_its_original_angles_and_pays_every_literal_balanced_diagonal_fibre_of_its_own_orbit_log
      R c D e b bp ba et read κ l lc pc G orb
  have target:k.target=Ioi (-Real.log b)×ˢ(univ:Set ↥c.val):=kt.trans et
  have writeEvent(s:ℝ)(hs:-Real.log b<s)(y:↥c.val):
      ∃h:Y ((Real.exp (-s),Real.exp (-s)),mark y)∈H.outside,
      k.symm (s,y)=H.actualOrbitProjection ⟨Y ((Real.exp (-s),Real.exp (-s)),mark y),h⟩:=by
    obtain ⟨h,eq⟩:=event s hs y
    have p:=param (Real.exp (-s)) (Real.exp (-s)) y
    exact ⟨p.symm ▸ h,eq.trans (congrArg H.actualOrbitProjection (Subtype.ext p.symm))⟩
  obtain ⟨chC,manC,forwardC,backwardC,low,ll,sm⟩:=
    c30rTod5_a_fixed_measured_angular_correspondence_and_its_actual_two_normal_tube_make_the_true_late_orbit_product_smooth_on_the_original_clock_zero_label
      mark D.P PK fullSmooth common κ kp Y near η ηp flight k (-Real.log b) target writeEvent
  letI:ChartedSpace Ω ↥c.val:=chC
  letI:IsManifold I₂ ∞ ↥c.val:=manC
  obtain ⟨a,ad,clock,ct,cl⟩:=
    c30rTod5_the_fixed_actual_signed_wholly_attained_writer_pays_its_own_exterior_deep_clock_with_literal_readers
      adm mark mark.continuous mark.surjective D.P book i e room depth t ρ κ η kp ηp G Y q kn₀ kn₁ aff dep physical move param signed cover
  let s₀:=max (max (low+1) a) (-Real.log η)
  have d:-Real.log b<s₀:=ll.trans_lt ((lt_add_one low).trans_le ((le_max_left _ _).trans (le_max_left _ _)))
  have al:low<s₀:=(lt_add_one low).trans_le ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨j,jt,js,jf,ji,jfs,jis⟩:=
    c30rTod5_the_same_original_log_reader_can_be_restricted_to_its_literal_late_product_in_both_smooth_directions
      CutModel k (-Real.log b) s₀ d target (fun s h y=>sm s (al.trans h) y)
  let cut:=s₀+1
  have sameDepth:(fun p:Q=>(j p).1)=book.depth i:=by
    funext p
    rw [jf,depth]
    exact (kread p).1
  have into:{p:Q|p∈j.source∧cut<(j p).1}⊆(book.above i a:Set Q):=by
    intro p hp
    have z:p∈k.source:=(js ▸ hp.1).1
    refine ⟨room.symm ▸ (ks ▸ z),?_⟩
    rw [←sameDepth]
    exact ((le_max_right _ _).trans (le_max_left _ _)).trans_lt ((lt_add_one s₀).trans hp.2)
  let typed:=c30rTod5_retypeTheSameActualEndClock adm rfl sameDepth.symm (c30rTod5_restrictTheSamePhysicalRimClock adm clock into)
  have tc:typed.t=t:=
    (c30rTod5_retypeTheSameActualEndClock_time adm rfl sameDepth.symm (c30rTod5_restrictTheSamePhysicalRimClock adm clock into)).trans ct
  let packet:C30RTod5OneActualNormalizedInnerRimClock adm (Y:=↥c.val) book i:=
    {charted:=chC,manifold:=manC,chart:=j,low:=s₀,cut:=cut,deep:=lt_add_one s₀,
     source:=fun p h=>room.symm ▸ (ks ▸ (js ▸ h).1),target:=jt,
     closed:=by intro s h;rw [ji,cutImage];exact closed s (d.trans ((lt_add_one s₀).trans_le h)),
     cofinal:=by
       refine ⟨max (book.start i) cut,le_max_left _ _,?_⟩
       rw [ji,cutImage]
       intro q h
       change q∈(book.room i:Set Q) ∧ max (book.start i) cut<book.depth i q at h
       rw [room,depth] at h
       exact ⟨e q,⟨(le_max_right _ _).trans_lt h.2,mem_univ _⟩,e.left_inv h.1⟩,
     smooth:=⟨jfs,jis⟩,time:=typed}
  have layers(W:Set ℝ):j.symm '' (W×ˢ(univ:Set ↥c.val))=e.symm '' (W×ˢ(univ:Set ↥c.val)):=by rw [ji,cutImage]
  refine ⟨packet,ch,h,w,κ,t,ρ,η,man,kp,ηp,tc,
    fun q=>(congrArg Prod.fst (congrFun jf q)).trans (kread q).1,
    layers,param,physical,move,period,signed,?_⟩
  intro s hs y r p
  have hl:-Real.log b<s:=d.trans ((lt_add_one s₀).trans hs)
  have ht:-Real.log η<s:=(le_max_right _ _).trans_lt ((lt_add_one s₀).trans hs)
  have rr:r<η:=(Real.exp_lt_exp.mpr (by linarith only [ht]:-s<Real.log η)).trans_eq (Real.exp_log ηp)
  have rp:0<r:=Real.exp_pos _
  have rt:Real.sqrt (r*r)=r:=by rw [←pow_two,Real.sqrt_sq rp.le]
  obtain ⟨inside,val⟩:=event s hl y
  have paid:=physical r r rp rp (rt.trans_lt rr) y
  refine ⟨inside,by change j.symm (s,y)=_;rw [ji];exact val,?_,paid.2.1.trans rt⟩
  change typed.t p=0
  rw [tc,paid.2.2,sub_self,zero_div]

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_fully_attained_counted_component_supplies_one_smooth_true_diagonal_rim_packet_with_the_actual_original_time_zero_and_radius
