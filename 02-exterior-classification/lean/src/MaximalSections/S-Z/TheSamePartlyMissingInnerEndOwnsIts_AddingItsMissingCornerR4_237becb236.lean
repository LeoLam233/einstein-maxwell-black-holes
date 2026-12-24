import C30RTod5TheSameGenuineMiddleOfThePartialCountingTubePaysItsTrueLocalMixedDiagonalClockFromItsOwnMeasuredTagAndPositiveBoostR4
import C30RTod5TheExactNamedPhysicalArmAndTheMeasuredAngularChangeGiveTheSamePartlyMissingClockPriceInItsOwnCountedComponentR7
import C30RTod5TheSameMeasuredPartlyMissingModelHasItsOwnActualClockWithoutReplacingItsGaussianOrTruePhysicalMiddleR7
import C30RTod5ACofinalNativePhysicalClockAndItsOwnLateChartGiveTheExactInnerRimPacketWithNoClockChoiceR2
import C30RTod5TheOriginalLateLogChangeOnlyRestrictsTheVerySameOrbitReaderAndItsExactPhysicalInverseR2
import C30RTod5TheLiteralBalancedZeroTimeFibreOfAnyTrueEndPaysOneSmoothLogOrbitChartByItsOwnFourDimensionalInverseR3
import C30RTod5TheBareOriginalFutureAndExactCountingSheetRetainsItsGenuineMiddleTaggedPhysicalReaderOnThatSameChosenMeasuredAtlas

namespace EMClassification.C30RSeatEnds
open Set Function Filter Topology WedgeEdge ClassificationInput Tod4 Tod3.RestHarmonic
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => RealAnglePlane
local notation "I₂" => 𝓘(ℝ,RealAnglePlane)
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- The complete end has just one physical logarithmic time, radial label, and
stationary action. The two named arms and its genuine geometric middle certify
one cone of that same clock via the original finite angular cover. -/
theorem c30rTod5_the_same_partly_missing_original_counted_end_has_one_smooth_diagonal_packet_and_the_true_original_clock_zero
    {H:ClassificationInput (M:=M) (S:=S)} {τ:ℝ}
    (adm:RestActualOriginalPhysicalEndReceipt H τ)
    (R:OriginalC30RSignedDegreeSection H) (c:edgeComponents R.sectionSet)
    [CompactSpace ↥c.val][Nonempty ↥c.val]
    [ChartedSpace Ω (edgeOf R.sectionSet)][IsManifold I₂ ∞ (edgeOf R.sectionSet)]
    (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet) (k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel))
    (U:Set (edgeOf R.sectionSet))(b₀:U→H.originalPhysicalSeparatedDoubleSurface)
    (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
    (D:PhysicalReferenceForOneOriginalMark R c)
    (model:OriginalOwnedFutureMeasuredPartialEndModel R c P k U b₀ B D)
    (mid:C30RTod5ActualMeasuredPartialMiddleTag R c U b₀)
    (ord:∀y:edgeOf R.sectionSet,y∉doubleEdgeOf R→witnessedPhysicalAngularReader (fun z:edgeOf R.sectionSet=>z.val.point) y)
    {ι:Type*}(C₀:ActualGraphNativeLogClockCollars (OrbitSpace H.flow H.outside) ι)(i:ι)
    (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×↥c.val))
    (room:(C₀.room i:Set (OrbitSpace H.flow H.outside))=e.source)
    (depth:C₀.depth i=fun q=>(e q).1)
    (b:ℝ)(bp:0<b)(ba:b<D.a)
    (tar:e.target=Ioi (-Real.log b)×ˢ(univ:Set ↥c.val))
    (closed:∀s> -Real.log b,IsClosed (e.symm '' (Ici s×ˢ(univ:Set ↥c.val))))
    (read:∀s,-Real.log b<s→∀y:↥c.val,∃r:↥(Ioo (0:ℝ) D.a),r.val=Real.exp (-s)∧e.symm (s,y)=D.b (r,y)) :
    ∃ packet:C30RTod5OneActualNormalizedInnerRimClock adm (Y:=↥c.val) C₀ i,
    (∃co:IsOpen c.val,packet.charted=inferInstanceAs
      (ChartedSpace Ω (⟨c.val,co⟩:TopologicalSpace.Opens (edgeOf R.sectionSet)))) ∧
    letI:ChartedSpace Ω ↥c.val:=packet.charted
    ∃ (κ T a d η:ℝ)(G:Ω×↥c.val→M)(X:ℝ→ℝ→↥c.val→M)(t ρ:M→ℝ),
    0<κ ∧ 0<T ∧ 1<a ∧ κ=Real.log a/T ∧ 0<d ∧ 0<η ∧ η<d ∧ packet.time.t=t ∧
    (∀y,D.P.eval T y=y) ∧
    (∀z:U,z.val∈c.val→let m:=b₀ z;let p:=m.val.point
      H.originalDoubleKillingLabel T m=m ∧ ∀u:ℝ,0<u→
        H.framePush T p ((B m).gaugedOutgoing u)=a • (B m).gaugedOutgoing u ∧
        H.framePush T p ((B m).gaugedIncoming u)=a⁻¹ • (B m).gaugedIncoming u) ∧
    OriginalMeasuredPartialSectorReaders R c P k U b₀ B T a D.P G ∧
    (∀A B:ℝ,(A,B)∈truePositiveNormalSquare d→∀y:↥c.val,X A B y=G ((A,B),y)) ∧
    (∀A B:ℝ,0<A→0<B→Real.sqrt (A*B)<η→∀y:↥c.val,
      X A B y∈H.outside ∧ ρ (X A B y)=Real.sqrt (A*B) ∧
      t (X A B y)=(Real.log A-Real.log B)/(2*κ)) ∧
    (∀r>0,∀s y, X (r*Real.exp (κ*s)) (r*Real.exp (-(κ*s))) y=
      H.flow.eval s (G ((r,r),D.P.eval (-s) y))) ∧
    (∀q,(packet.chart q).1=(e q).1) ∧
    (∀W:Set ℝ,packet.chart.symm '' (W×ˢ(univ:Set ↥c.val))=e.symm '' (W×ˢ(univ:Set ↥c.val))) ∧
    ∀s>packet.cut,∀y:↥c.val,
      let r:=Real.exp (-s)
      let p:=G ((r,r),y)
      ∃h:p∈H.outside,packet.chart.symm (s,y)=H.actualOrbitProjection ⟨p,h⟩ ∧ packet.time.t p=0 ∧ ρ p=r := by
  classical
  let E:=edgeOf R.sectionSet
  let Y:=↥c.val
  obtain ⟨co,κ,T,a,d,η,δ,G,X,t,ρ,man,ret,kp,Tp,gt,rate,ηp,ηb,bd,period,pack,δp,δuse,strip,pos,aff,dep,full,flow,cover,PS,base⟩:=
    c30rTod5_the_same_counted_measured_partial_model_pays_the_whole_affine_log_clock_with_its_actual_named_sectors_and_material_normal_return_and_literal_diagonal
       R P k U b₀ B c D model e b bp ba tar read
  let dom:TopologicalSpace.Opens E:=⟨c.val,co⟩
  letI:ChartedSpace Ω Y:=inferInstanceAs (ChartedSpace Ω dom)
  letI:IsManifold I₂ ∞ Y:=man
  obtain ⟨cm,tag,tagging⟩:=mid
  have exactPack:=pack
  obtain ⟨A,V,W,h,K,as,wo,wu,all,hp,compact,which,obs,
    Ur,write,arms,f,w,ws,view,defG⟩:=pack
  have dp:0<d:=bp.trans bd
  have hh:η<d:=ηb.trans_lt bd
  have inN:∀r∈Ioo (0:ℝ) η,(r,r)∈truePositiveNormalSquare d:=by
    intro r rr
    exact ⟨⟨rr.1,rr.2.trans hh⟩,⟨rr.1,rr.2.trans hh⟩⟩
  have c₁:Continuous (fun z:Ω×Y=>z.1.1):=continuous_fst.comp continuous_fst
  have c₂:Continuous (fun z:Ω×Y=>z.1.2):=continuous_snd.comp continuous_fst
  have rows(y:Y):∀ᶠ z:Ω×Y in 𝓝 (0,y),0<z.1.1→0<z.1.2→
    t (G z)=(Real.log z.1.1-Real.log z.1.2)/(2*κ)∧ρ (G z)=Real.sqrt (z.1.1*z.1.2) := by
    have a₀:∀ᶠ z:Ω×Y in 𝓝 (0,y),z.1.1<η:=c₁.continuousAt.eventually (Iio_mem_nhds ηp)
    have b₀':∀ᶠ z:Ω×Y in 𝓝 (0,y),z.1.2<η:=c₂.continuousAt.eventually (Iio_mem_nhds ηp)
    filter_upwards [a₀,b₀'] with z za zb ap bp
    have zN:(z.1.1,z.1.2)∈truePositiveNormalSquare d:=
      ⟨⟨ap,za.trans hh⟩,⟨bp,zb.trans hh⟩⟩
    have ab:z.1.1*z.1.2<η^2:=by
      rw [pow_two]
      exact mul_lt_mul'' za zb ap.le bp.le
    have sr:Real.sqrt (z.1.1*z.1.2)<η:=(Real.sqrt_lt' ηp).2 ab
    rw [←(pos _ _ zN z.2)]
    obtain ⟨_,r,t⟩:=full _ _ ap bp sr z.2
    exact ⟨t,r⟩
  have fuv:∀r∈Ioo (0:ℝ) δ,∀y,FutureCausal H.g H.timeDirection
   (H.flow.eval 0 (G ((r,r),D.P.eval (-0) y)))
   (velocity (fun s:ℝ=>H.flow.eval s (G ((r,r),D.P.eval (-s) y))) 0):=
    fun r hr y=>(strip r hr 0 y).2
  have brmk(x:Y)(wx:x∈W):x.val∈U:=wu (subset_closure wx)
  have ob(x:Y)(wx:x∈W):SameOriginalMaterialObserverLegReading H B h (tag x):=by
    have e:tag x=b₀ ⟨x.val,brmk x wx⟩:=(tagging x (brmk x wx)).1
    apply obs
    exact (which (tag x)).2 ⟨x,subset_closure wx,brmk x wx,e.symm⟩
  have oneNamed(s:Bool)(x:Y)(sx:x∈A s):
    ∃ O:Set Y,IsOpen O∧x∈O∧∃ l>0,∃ m>0,∃ N>0,
      ∀y∈O,∀r∈Ioo (0:ℝ) l,C30RTod5ActualMixedDiagonalPrice H t ρ m N (G ((r,r),y)) := by
    obtain ⟨vo,ordinary,vc,inv,reg⟩:=arms s
    let i₀:↥(V s):=⟨x.val,(as s).2 (subset_closure sx)⟩
    letI:Nonempty ↥(V s):=⟨i₀⟩
    let ν:↥(V s)→Y:=fun z=>⟨z.val,vc z.property⟩
    have nx:ν i₀=x:=rfl
    obtain ⟨ch,art,ss,sc,J,L,v,vs,vp,rms,exactWrite,_⟩:=
      each_named_registered_physical_arm_carries_the_true_smooth_cut_and_the_positive_four_dimensional_inverse_of_the_identical_corrected_event_writer
        R P k U b₀ s (V s) inv T a B h
          (ν ⁻¹' (closure (A s)∩closure W)) (Ur s) (write s) reg
    letI:ChartedSpace Ω ↥(V s):=ch
    letI:IsManifold I₂ ∞ ↥(V s):=art
    have sameV(y:↥(V s)):y.val∉doubleEdgeOf R:=by
      intro z
      have hh:=ordinary y.val y.property
      have hop(Q:ClassificationInput (M:=M) (S:=S)):IsOpen (chronoFuture Q.g Q.timeDirection Q.saturatedEnd):=by
        apply isOpen_iff_mem_nhds.mpr
        rintro p ⟨z,hz,clock⟩
        exact Filter.mem_of_superset ((chronologyActualPoint_futureOpen Q.g Q.g_smooth Q.lorentz Q.timeDirection
          Q.direction_continuous Q.timelike_direction z).mem_nhds clock) (fun p hp=>⟨z,hz,hp⟩)
      cases s
      · have op:IsOpen (chronoPast H.g H.timeDirection H.saturatedEnd):=
          H.horizonTimeReverse_chronoFuture ▸ hop H.horizonTimeReverse
        have no:y.val.val.point∉H.HplusClosed:=fun j=>j.2 (op.interior_eq.symm ▸ hh.2)
        exact no z.1
      · have op:=hop H
        have no:y.val.val.point∉H.HminusClosed:=fun j=>j.2 (op.interior_eq.symm ▸ hh.2)
        exact no z.2
    let j:=vo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val:↥(V s)→E)
    have jv(z:↥(V s)):j z=z.val:=congrFun (vo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_apply _) z
    have ns:ContMDiff I₂ I₂ ∞ ν:=by
      apply (ContMDiff.subtypeVal_comp_iff (I:=I₂) (I':=I₂) dom ν).mp
      intro z
      have eq:(Subtype.val:Y→E)∘ν=ᶠ[𝓝 z]j:=Eventually.of_forall (fun u=>(jv u).symm)
      exact (the_genuine_ordinary_angular_immersion_of_either_original_arm_has_both_native_changes_to_the_same_measured_cut_reader
        R (V s) vo z (ord z.val (sameV z)) (ss z) (sc z)).1.congr_of_eventuallyEq eq
    have openν:IsOpenMap ν:=by
      intro O oo
      have e:ν '' O=(Subtype.val:Y→E) ⁻¹' (Subtype.val '' O):=by
        ext y
        constructor
        · rintro ⟨z,hz,rfl⟩
          exact ⟨z,hz,rfl⟩
        · rintro ⟨z,hz,eq⟩
          exact ⟨z,hz,Subtype.ext eq⟩
      rw [e]
      exact (vo.isOpenEmbedding_subtypeVal.isOpenMap _ oo).preimage continuous_subtype_val
    have emb:IsOpenEmbedding ν:=
      IsOpenEmbedding.of_continuous_injective_isOpenMap ns.continuous
        (fun _ _ h=>Subtype.ext (congrArg (Subtype.val:Y→E) h)) openν
    let idx:OriginalMixedNormalPatchIndex V:=some ⟨s,i₀⟩
    have lift(y:↥(V s)):originalMaterialOpenLift (Subtype.val:Y→E) (V s) i₀ (ν y)=y:=
      originalMaterialOpenLift_val (Subtype.val:Y→E) (V s) i₀ (ν y) y.property
    have registered:x∈originalMixedNormalPatchRoom (Subtype.val:Y→E) A W V Ur idx:=by
      change x∈A s∧originalMaterialOpenLift (Subtype.val:Y→E) (V s) i₀ x∈Ur s i₀
      refine ⟨sx,?_⟩
      rw [←nx,lift]
      exact (rms i₀).2
    let Z:Ω×↥(V s)→Ω×Y:=fun z=>(trueNormalFibreMove (Real.exp (-w (ν z.2))) z.1,ν z.2)
    have qC:Continuous (fun z:Ω×↥(V s)=>Real.exp (-w (ν z.2))):=
      Real.continuous_exp.comp (ws.continuous.comp (ns.continuous.comp continuous_snd)).neg
    have zc:Continuous Z:=
      ((qC.mul (continuous_fst.comp continuous_fst)).prodMk
        ((continuous_snd.comp continuous_fst).div qC (fun _=>Real.exp_ne_zero _))).prodMk
          (ns.continuous.comp continuous_snd)
    have z0:Z (0,i₀)=(0,x):=by simp [Z,trueNormalFibreMove,nx]
    have qT:Tendsto Z (𝓝 (0,i₀)) (𝓝 (0,x)):=by
      have z:=zc.tendsto (0,i₀)
      rw [z0] at z
      exact z
    have same:∀ᶠ z:Ω×↥(V s) in 𝓝 (0,i₀),0<z.1.1→0<z.1.2→
      G (z.1,ν z.2)=write s i₀ (trueNormalFibreMove (Real.exp (-w (ν z.2))) z.1,z.2) :=by
      filter_upwards [qT.eventually (view idx x registered)] with z j ap bp
      have jp:=j (mul_pos (Real.exp_pos _) ap) (div_pos bp (Real.exp_pos _))
      change f (Z z)=write s i₀ ((Z z).1,originalMaterialOpenLift (Subtype.val:Y→E) (V s) i₀ (ν z.2)) at jp
      rw [lift] at jp
      exact (congrFun defG (z.1,ν z.2)).trans jp
    have positiveRate:0<Real.log a/T:=rate ▸ kp
    obtain ⟨O,oo,oi,l,lp,m,mp,N,Np,prices⟩:=
      c30rTod5_an_original_named_arm_pays_the_clock_aperture_on_the_genuine_open_measured_angle_of_the_same_partly_missing_tube
        H G X D.P J (Real.log a/T) T d η δ positiveRate dp ηp δp i₀ (L i₀) s ν emb ns v vs vp w ws
           (write s i₀) (exactWrite i₀) same t ρ pos (by rw [←rate];exact full)
           (by rw [←rate];exact flow) fuv
    exact ⟨O,oo,nx ▸ oi,l,lp,m,mp,N,Np,prices⟩
  have localPrice(y:Y):∃ O:Set Y,IsOpen O∧y∈O∧∃ l>0,∃ m>0,∃ N>0,
      ∀z∈O,∀r∈Ioo (0:ℝ) l,C30RTod5ActualMixedDiagonalPrice H t ρ m N (G ((r,r),z)) :=by
    rcases all (mem_univ y) with ht|(hf|hm)
    · exact oneNamed true y ht
    · exact oneNamed false y hf
    · have patch:y∈originalMixedNormalPatchRoom (Subtype.val:Y→E) A W V Ur none:=hm
      exact c30rTod5_the_actual_registered_middle_of_the_same_partial_material_tube_supplies_its_original_signed_normal_clock_aperture
         R c U b₀ B h hp tag W wo brmk tagging ob T a κ gt kp ret f G w ws defG y hm
           (view none y patch) t ρ (rows y)
  have keep(y:Y):∃ O:Set Y,IsOpen O∧y∈O∧∃ l>0,∃ m>0,∃ N>0,
      ∀z∈O,∀r∈Ioo (0:ℝ) l,C30RTod5ActualMixedDiagonalPrice H t ρ m N (X r r z) :=by
    obtain ⟨O,oo,yO,l,lp,m,mp,N,Np,L⟩:=localPrice y
    refine ⟨O,oo,yO,min l η,lt_min lp ηp,m,mp,N,Np,?_⟩
    intro z zo r rr
    obtain ⟨rl,rη⟩:=lt_min_iff.mp rr.2
    rw [pos r r (inN r ⟨rr.1,rη⟩) z]
    exact L z zo r ⟨rr.1,rl⟩
  have diag:∀r∈Ioo (0:ℝ) η,∀y,X r r y∈H.outside:=by
    intro r rr y
    have h:Real.sqrt (r*r)<η:=by rw [←pow_two,Real.sqrt_sq rr.1.le];exact rr.2
    exact (full r r rr.1 rr.1 h y).1
  have inv(s:ℝ)(y:Y):D.P.eval s (D.P.eval (-s) y)=y:=by rw [←D.P.add,add_neg_cancel,D.P.zero]
  have push:∀s y r,r∈Ioo (0:ℝ) η→
      H.flow.eval s (X r r y)=X (r*Real.exp (κ*s)) (r*Real.exp (-(κ*s))) (D.P.eval s y):=by
    intro s y r rr
    rw [flow r rr.1 s (D.P.eval s y),←D.P.add,neg_add_cancel,D.P.zero,pos r r (inN r rr) y]

  obtain ⟨a₀,a₀l,clock,ct,cρ⟩:=
    c30rTod5_one_finite_cover_of_actual_balanced_angular_rooms_pays_one_complete_original_mixed_clock
       adm C₀ i e room depth t ρ X D.P.eval κ η ηp aff dep diag inv push cover keep
  let Q:=OrbitSpace H.flow H.outside
  letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  let J:ℝ×(ℝ×Y)→M:=fun z=>H.flow.eval z.2.1 (G ((z.1,z.1),D.P.eval (-z.2.1) z.2.2))
  have zero(r:ℝ)(y:Y):J (r,0,y)=G ((r,r),y):=by
    simp only [J,neg_zero,D.P.zero,H.flow.zero]
  have action(r:ℝ)(_hr:r∈Ioo (0:ℝ) δ)(w:ℝ×Y)(s:ℝ):
      J (r,w.1+s,D.P.eval s w.2)=H.flow.eval s (J (r,w)):=by
    simp only [J,←D.P.add]
    rw [show -(w.1+s)+s= -w.1 by ring,add_comm w.1 s,H.flow.add]
  have lit(s:ℝ)(hs:-Real.log b<s)(y:Y):∃hp:J (Real.exp (-s),0,y)∈H.outside,
      e.symm (s,y)=H.actualOrbitProjection ⟨J (Real.exp (-s),0,y),hp⟩:=by
    obtain ⟨r,rr,j⟩:=read s hs y
    obtain ⟨hp,Hq⟩:=base (r,y)
    have q:J (Real.exp (-s),0,y)=G ((r.val,r.val),y):=by rw [zero,rr]
    refine ⟨q.symm ▸ hp,j.trans (Hq.trans (congrArg H.actualOrbitProjection (Subtype.ext q.symm)))⟩
  have realRoom(r:ℝ)(hr:r∈Ioo (0:ℝ) δ)(y:Y):
      ∃E:OpenPartialHomeomorph (ℝ×(ℝ×Y)) M,
        (r,0,y)∈E.source ∧ EqOn J E E.source ∧
        ContMDiffAt (RModel.prod (RModel.prod I₂)) STModel ∞ J (r,0,y) ∧
        ContMDiffAt STModel (RModel.prod (RModel.prod I₂)) ∞ E.symm (J (r,0,y)):=by
    obtain ⟨E,e,ev,hf,hb⟩:=(strip r hr 0 y).1
    obtain ⟨O,S,o,p⟩:=mem_nhds_iff.mp ev
    exact ⟨E.restrOpen O o,⟨e,p⟩,fun z hz=>S hz.2,hf,hb⟩
  let l:=-Real.log b
  let s₀:=max (max (max (max l (-Real.log δ)) (-Real.log δ)+1) a₀) (-Real.log η)
  have first:max (max l (-Real.log δ)) (-Real.log δ)<s₀:=(lt_add_one _).trans_le ((le_max_left _ _).trans (le_max_left _ _))
  have ls:l<s₀:=((le_max_left _ _).trans (le_max_left _ _)).trans_lt first
  have sAll:=c30rTod5_the_same_late_balanced_zero_clock_reference_has_its_actual_smooth_logarithmic_orbit_chart_from_its_own_spacetime_inverse
    J D.P PS δ δp action e l tar lit δ δp realRoom
  obtain ⟨j,jt,js,jf,ji,jS,jsI⟩:=c30rTod5_the_same_original_log_reader_can_be_restricted_to_its_literal_late_product_in_both_smooth_directions
    CutModel e l s₀ ls tar (fun s h y=>sAll s (first.trans h) y)
  let last:=s₀+1
  have sameDepth:(fun u:Q=>(j u).1)=C₀.depth i:=by rw [jf,depth]
  have into:{p:Q|p∈j.source ∧ last<(j p).1}⊆(C₀.above i a₀:Set Q):=by
    intro p h
    refine ⟨room.symm ▸ (js ▸ h.1).1,?_⟩
    rw [←sameDepth]
    exact ((le_max_right _ _).trans (le_max_left _ _)).trans_lt ((lt_add_one s₀).trans h.2)
  let C:=c30rTod5_retypeTheSameActualEndClock adm rfl sameDepth.symm (c30rTod5_restrictTheSamePhysicalRimClock adm clock into)
  have cT:C.t=t:=(c30rTod5_retypeTheSameActualEndClock_time adm rfl sameDepth.symm
    (c30rTod5_restrictTheSamePhysicalRimClock adm clock into)).trans ct
  let packet:C30RTod5OneActualNormalizedInnerRimClock adm (Y:=Y) C₀ i:=
    {charted:=inferInstance,manifold:=man,chart:=j,low:=s₀,cut:=last,deep:=lt_add_one _,
     source:=fun q h=>room.symm ▸ (js ▸ h).1,target:=jt,
     closed:=by intro s h;rw [ji];exact closed s (ls.trans ((lt_add_one s₀).trans_le h)),
     cofinal:=by
       refine ⟨max (C₀.start i) last,le_max_left _ _,?_⟩
       rw [ji]
       intro q h
       change q∈(C₀.room i:Set Q) ∧ max (C₀.start i) last<C₀.depth i q at h
       rw [room,depth] at h
       exact ⟨e q,⟨(le_max_right _ _).trans_lt h.2,mem_univ _⟩,e.left_inv h.1⟩,
     smooth:=⟨jS,jsI⟩,time:=C}
  have layers(W:Set ℝ):j.symm '' (W×ˢ(univ:Set Y))=e.symm '' (W×ˢ(univ:Set Y)):=by rw [ji]
  refine ⟨packet,⟨co,rfl⟩,κ,T,a,d,η,G,X,t,ρ,kp,Tp,gt,rate,dp,ηp,hh,cT,period,ret,exactPack,
    pos,full,flow,(fun q=>congrArg Prod.fst (congrFun jf q)),layers,?_⟩
  intro s hs y r p
  have d:-Real.log η<s:=(le_max_right _ _).trans_lt ((lt_add_one s₀).trans hs)
  have rs:r<η:=(Real.exp_lt_exp.mpr (by linarith only [d] : -s<Real.log η)).trans_eq (Real.exp_log ηp)
  have rp:0<r:=Real.exp_pos _
  have h:Real.sqrt (r*r)=r:=by rw [←pow_two,Real.sqrt_sq rp.le]
  obtain ⟨hp,id⟩:=lit s (ls.trans ((lt_add_one s₀).trans hs)) y
  have qq:J (r,0,y)=p:=zero r y
  have inside:p∈H.outside:=qq ▸ hp
  have where':j.symm (s,y)=H.actualOrbitProjection ⟨p,inside⟩:=
    (congrFun ji (s,y)).trans (id.trans (congrArg H.actualOrbitProjection (Subtype.ext qq)))
  have result:=full r r rp rp (h.trans_lt rs) y
  rw [pos r r (inN r ⟨rp,rs⟩) y] at result
  refine ⟨inside,where',?_,result.2.1.trans h⟩
  change C.t p=0
  rw [cT,result.2.2,sub_self,zero_div]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod5_the_same_partly_missing_original_counted_end_has_one_smooth_diagonal_packet_and_the_true_original_clock_zero
