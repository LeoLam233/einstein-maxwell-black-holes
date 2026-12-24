import C30RTod6EveryTrueRetainedPositiveBandOrientsThePaddedLateGraphClockFromOnlyItsActualOriginalTimelikeDirectionAcrossDifferentFilledManifolds
import C30RTod6EachActualMovingFilledMaximalGraphOrientsItsOwnOriginalReferenceClockOnEveryPhysicalFutureLiftAtEveryTimeInTheUnchangedRoom
import C30RTod6TheTrueContactGapOfEachDifferentSolvedFillingIsTheExactOriginalPressureInequalityInEveryCompactTileAtEveryClockHeight
import C30RSeatSpin.OriginalPhysicalOneFixedTrueComparisonCoreChoosesItsOwnFiniteOriginalClosedChartTubesWithoutMovingTheOrbitLabelsR3
namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.RestHarmonic Tod3.SpinClifford Tod3.SwitchedFlux Tod3.StationaryTransform
open scoped Topology Manifold ContDiff BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]{H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local instance : ChartedSpace SpaceModel (C30RBase H):=H.actualOrbitChartedSpace

/-- The actual varying roots themselves choose ONE reference index and all
interior comparison constants, before any estimate for a moving graph angle.
The cutoffs, filled manifolds, root heights and signed observers vary with
the band. Only their true unchanged pages, original contact and height
bounds are used. The time window includes both the ADM zero-time read and
each moving graph's actual height. -/
theorem c30rTod6_one_of_the_actual_solved_roots_on_the_varying_filled_manifolds_supplies_the_one_fixed_original_reference_and_true_weighted_price_on_a_whole_late_parameter_neighborhood_of_zero
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
    (T:M→ℝ)(smooth:ContMDiffOn STModel RModel ∞ T H.outside)
    (readT:∀q:H.actualOutsideOpen,N.product.symm q=(T q.val,H.actualOrbitProjection q))
    (future:∀q∈H.outside,∀v:TVec q,FutureCausal H.g H.timeDirection q v→
      0<actualStationaryRealTangent (mfderiv STModel RModel T q v))
    (raw:∀x∈H.outside,c30rOriginalF H x<1)
    (B:ℕ→Type*)[∀n,TopologicalSpace (B n)][∀n,T2Space (B n)]
    [∀n,PreconnectedSpace (B n)][∀n,Nonempty (B n)]
    [∀n,ChartedSpace SpaceModel (B n)][∀n,IsManifold CutModel ∞ (B n)]
    (A:∀n,ActualSpatialMetricAtlas (B n))(F:∀n,C30RTod5ActualSameFillingSharpFamily (A n))
    (d s:ℕ→ℝ)(dp:∀n,0≤d n)(sp:∀n,s n∈Icc (d n) 1)(lim:Tendsto s atTop (𝓝 0))
    (C:∀(n:ℕ)(r:ℝ),r∈Icc (d n) 1→C30RTod5PhysicalFutureAffineColumn (A n) (F n) r)
    (flow:∀n (k:B n)(y:SpaceModel),y∈((A n).chart k).target→∃W:ℝ→SpaceModel,
      ContinuousOn W (Icc (d n) 1) ∧ (∀r (R:r∈Icc (d n) 1),(C n r R).v k y=W r) ∧
      W 1=c30rTod5ActualUnitTimeSpatialColumn ((F n).G 1 k y) ∧
      ∀i j,ContinuousOn (fun r=>(F n).G r k y i j) (Icc (d n) 1))
    (lor:∀(n:ℕ)(r:ℝ),r∈Icc (d n) 1→∀p y,y∈((A n).chart p).target→∃J:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀a b,actualFillingPair4 ((F n).G r p y) a b=graphMinkowskiPair (J a) (J b))
    (initial:∀n,∃p:B n,let y:=(A n).chart p p;let G:=((F n).nativeSharp (s n)).metricAt 0 p
      let z:=actualFillingNativeADMRead p y;let W:=actualAxisRepack.symm ((1:ℝ),(C n (s n) (sp n)).v p y)
      chartB G z (eAxis 0) (eAxis 0)<0 ∧ chartB G z W (eAxis 0)<0)
    (P:∀n,OpenPartialHomeomorph (C30RBase H) (B n))(K O:Set (C30RBase H))
    (kc:IsCompact K)(oo:IsOpen O)(ko:K⊆O)(op:∀n,O⊆(P n).source)
    (u:∀n,B n→ℝ)(uc:∀n k,ContDiffOn ℝ 2 (u n∘((A n).chart k).symm) ((A n).chart k).target)
    (us:∀n p,ContDiffOn ℝ ∞ (u n∘((A n).chart p).symm) ((A n).chart p).target)
    (pos:∀n,((F n).nativeSharp (s n)).pressureAdmissible 0 (u n))
    (h:ℝ)(hp:0≤h)(heights:∀n q,q∈K→|u n (P n q)|≤h)
    (read:∀n p,p∈K→∀q∈O,q∈(extChartAt CutModel p).source→
      P n q∈((A n).chart (P n p)).source ∧ (A n).chart (P n p) (P n q)=(extChartAt CutModel p) q ∧
      ∀r∈Icc (d n) 1,∀t:ℝ,(F n).G r (P n p) ((extChartAt CutModel p) q)=
        c30rGSharpFromOriginal N Q p r (actualAxisRepack.symm (t,(extChartAt CutModel p) q)))
    (contact:∀n q,q∈K→0≤c30rTod5NativeSharpContactGap (F n)
      (fun s b=>c30rTod2OriginalStationaryComparisonL N Q s ((P n).symm b)) (s n) (u n) (P n q)):
    ∃j:ℕ,∃J:Set ℝ,IsCompact J ∧ 0∈J ∧ s j∈J ∧ (∀ᶠn in atTop,s n∈J) ∧
     ∀c:ℝ,∃a b C₀ L:ℝ,0≤a ∧ 0≤b ∧ 0≤C₀ ∧ 0<L ∧
       (∀q∈K,∃p∈K,q∈(extChartAt CutModel p).source ∧
          let y:=(extChartAt CutModel p) q
          let θ:=c30rTod5TrueComparisonClock (fun v=>u j (P j ((extChartAt CutModel p).symm v))) c
          (∀r∈J,∀t∈Icc (-h) h,C30RLead14OriginalWeightedReserve (c30rGSharpFromOriginal N Q p r) θ
            (actualAxisRepack.symm (t,y)) a b C₀ L) ∧
          ∃v:SpaceModel,∃k:ℝ,0<k ∧ let z:=actualAxisRepack.symm ((0:ℝ),y);let X:=actualAxisRepack.symm ((1:ℝ),v)
            mfderiv STModel STModel (c30rSourceRoom N p) z X=k • H.timeDirection (c30rSourceRoom N p z) ∧
            0<fderiv ℝ θ z X) ∧
       ∀n,s n∈J→∀q∈K,∃p∈K,q∈(extChartAt CutModel p).source ∧
         let y:=(extChartAt CutModel p) q
         let θ:=c30rTod5TrueComparisonClock (fun v=>u j (P j ((extChartAt CutModel p).symm v))) c
         let G:=c30rGSharpFromOriginal N Q p (s n)
         0<fderiv ℝ θ (actualFillingNativeADMRead (P n p) y)
              (actualAxisRepack.symm (1,(C n (s n) (sp n)).v (P n p) y)) ∧
         C30RLead14OriginalWeightedReserve G θ (actualAxisRepack.symm (u n (P n q),y)) a b C₀ L:=by
  classical
  obtain ⟨I,E,EC,ET,EK,cover,tubes⟩:=c30rTod2_one_original_compact_core_produces_its_finite_true_chart_tubes_in_its_fixed_open_buffer
       (H:=H) K O kc oo ko (-h) h
  let p(i:I):C30RBase H:=i.val.val
  let e(i:I):=extChartAt CutModel (p i)
  let V(i:I):Set SpaceModel:=(e i).target∩(e i).symm ⁻¹' O
  let Z(i:I):Set SpaceTimeModel:=actualAxisRepack.symm '' (Icc (-h) h ×ˢ E i)
  let w(n:ℕ)(i:I)(v:SpaceModel):=u n (P n ((e i).symm v))
  have Vo(i:I):IsOpen (V i):=(continuousOn_extChartAt_symm (I:=CutModel) (p i)).isOpen_inter_preimage
      (isOpen_extChartAt_target (I:=CutModel) (p i)) oo
  have meet(n:ℕ)(i:I)(y:SpaceModel)(hy:y∈V i):
      let x:=(e i).symm y
      P n x∈((A n).chart (P n (p i))).source ∧ (A n).chart (P n (p i)) (P n x)=y ∧
        ∀r∈Icc (d n) 1,∀a:ℝ,(F n).G r (P n (p i)) y=c30rGSharpFromOriginal N Q (p i) r (actualAxisRepack.symm (a,y)):=by
    intro x
    have v:=read n (p i) i.val.property x hy.2 ((e i).map_target hy.1)
    rwa [(e i).right_inv hy.1] at v
  have maps(n:ℕ)(i:I)(y:SpaceModel)(hy:y∈V i):y∈((A n).chart (P n (p i))).target:=
    (meet n i y hy).2.1 ▸ ((A n).chart (P n (p i))).map_source (meet n i y hy).1
  have back(n:ℕ)(i:I)(y:SpaceModel)(hy:y∈V i):((A n).chart (P n (p i))).symm y=P n ((e i).symm y):=
    (congrArg ((A n).chart (P n (p i))).symm (meet n i y hy).2.1.symm).trans
      (((A n).chart (P n (p i))).left_inv (meet n i y hy).1)
  have sameH(n:ℕ)(i:I):EqOn (w n i) (u n∘((A n).chart (P n (p i))).symm) (V i):=by
    intro y hy
    exact congrArg (u n) (back n i y hy).symm
  have ws(n:ℕ)(i:I):ContDiffOn ℝ ∞ (w n i) (V i):=
    ((us n (P n (p i))).mono (fun _ hy=>maps n i _ hy)).congr (sameH n i)
  have ET'(i:I)(y:SpaceModel)(hy:y∈E i):y∈V i:=⟨ET i hy,ko (EK i y hy)⟩
  have src(i:I)(z:SpaceTimeModel)(hz:z∈Z i):c30rInsideSource H (p i) z:=((tubes i).2 z hz).1
  have f(i:I)(z:SpaceTimeModel)(_hz:z∈Z i):c30rOriginalF H (c30rSourceRoom N (p i) z)<1:=by
    apply raw
    unfold c30rSourceRoom
    exact (N.product _).property
  have norm(n:ℕ)(i:I)(z:SpaceTimeModel)(hz:z∈Z i):
      let U:=stationaryGraphPressure (c30rGSharpFromOriginal N Q (p i) (s n)) (c30rHeightSlope (w n i)) z
      0<U ∧ 0≤(1+s n)^4/4-(1-(s n)^2)*(c30rSourceL N Q (p i) (s n) z)^((2:ℝ)/3)/U:=by
    obtain ⟨⟨t,y⟩,⟨_,yE⟩,rfl⟩:=hz
    let q:=(e i).symm y
    have yV:=ET' i y yE
    have eh:(w n i)=ᶠ[𝓝 y] (u n∘((A n).chart (P n (p i))).symm):=
      (Vo i).eventually_mem yV |>.mono (fun v hv=>sameH n i hv)
    let Ln:=fun r v=>c30rTod2OriginalStationaryComparisonL N Q r ((P n).symm v)
    have scale:Ln (s n) (((A n).chart (P n (p i))).symm y)=c30rSourceL N Q (p i) (s n) (actualAxisRepack.symm (t,y)):=by
      dsimp only [Ln]
      rw [back n i y yV,(P n).left_inv (op n (ko (EK i y yE)))]
      exact c30rTod2_the_literal_original_L_on_the_quotient_reads_the_identical_scalar_at_every_true_stationary_time N Q (p i) (s n) t y (ET i yE)
    have r:=c30rTod6_an_existing_moving_filling_root_pays_exactly_the_original_contact_inequality_and_true_pressure_everywhere_in_a_retained_tile_at_its_own_or_any_time
      N Q (A n) (F n) Ln (s n) (u n) (uc n) (pos n) (p i) (P n (p i)) y (maps n i y yV) (w n i) eh t
      ((meet n i y yV).2.2 _ (sp n) _) scale
    exact ⟨r.2.1,r.2.2.mpr (by rw [back n i y yV];exact contact n q (EK i y yE))⟩
  have seed(n:ℕ)(i:I)(z:SpaceTimeModel)(hz:z∈Z i)(c:ℝ)(X:SpaceTimeModel)(a:ℝ)(ap:0<a)
      (g:mfderiv STModel STModel (c30rSourceRoom N (p i)) z X=a • H.timeDirection (c30rSourceRoom N (p i) z)):
      0<fderiv ℝ (c30rTod5TrueComparisonClock (w n i) c) z X:=by
    obtain ⟨⟨t,y⟩,⟨tH,yE⟩,rfl⟩:=hz
    have yV:=ET' i y yE
    have yT:=maps n i y yV
    obtain ⟨W,wc,wr,one,joint⟩:=flow n (P n (p i)) y yT
    have fdr:=c30rTod6_a_genuine_solved_positive_root_in_its_own_filled_metric_reads_every_true_original_future_direction_positively_at_every_time_on_the_retained_chart
      N Q T smooth readT future raw (A n) (F n) (d n) (s n) (dp n) (sp n) (C n) (p i) (P n (p i)) y yT W wc wr one joint (lor n)
      (u n) (uc n) (pos n) (initial n) t (src i _ ⟨(t,y),⟨tH,yE⟩,rfl⟩) (fun r hr=>(meet n i y yV).2.2 r hr t) c X a ap g
    let O':Set SpaceTimeModel:=(fun z:SpaceTimeModel=>(actualAxisRepack z).2) ⁻¹' V i
    have oz:IsOpen O':=(Vo i).preimage (continuous_snd.comp actualAxisRepack.continuous)
    have memz:actualAxisRepack.symm (t,y)∈O':=by
      change (actualAxisRepack (actualAxisRepack.symm (t,y))).2∈V i
      rwa [ContinuousLinearEquiv.apply_symm_apply]
    have clk:c30rTod5TrueComparisonClock (w n i) c=ᶠ[𝓝 (actualAxisRepack.symm (t,y))]
        c30rTod5TrueComparisonClock (u n∘((A n).chart (P n (p i))).symm) c:=by
      filter_upwards [oz.mem_nhds memz] with q hq
      change axisRead 0 q-w n i (actualAxisRepack q).2+c=axisRead 0 q-(u n∘((A n).chart (P n (p i))).symm) (actualAxisRepack q).2+c
      rw [sameH n i hq]
    rwa [clk.fderiv_eq]
  have ts(a:ℝ)(q:C30RBase H):T (N.product (a,q)).val=a:=by
    have E':=congrArg Prod.fst (readT (N.product (a,q)))
    rw [N.product.symm_apply_apply] at E'
    exact E'.symm
  obtain ⟨j,_,J,Jc,zeroJ,sj,late,_,oldHand,price⟩:=
    c30rTod2_the_same_actual_positive_contact_sequence_pays_the_fixed_comparison_clock_and_all_original_compact_tile_reserves
      N Q T smooth ts (fun q v h=>future q.val q.property v h) p Z (fun i=>(tubes i).1) src f
      0 (by norm_num) s 0 ⟨le_rfl,zero_le_one⟩ zero_lt_one lim w 0 (fun n _=>⟨(dp n).trans (sp n).1,(sp n).2⟩)
      V Vo (by rintro i z ⟨⟨t,y⟩,⟨_,yE⟩,rfl⟩;simpa only [ContinuousLinearEquiv.apply_symm_apply] using ET' i y yE) (fun n _=>ws n)
      (fun n _=>norm n) (fun n _=>seed n)
  refine ⟨j,J,Jc,zeroJ,sj,late,?_⟩
  intro c
  obtain ⟨a,b,C₀,L,ap,bp,cp,lp,prices⟩:=price c
  refine ⟨a,b,C₀,L,ap,bp,cp,lp,?_,?_⟩
  · intro q qK
    obtain ⟨i,qi,yy⟩:=cover q qK
    let y:=(e i) q
    have keep(t:ℝ)(tH:t∈Icc (-h) h):actualAxisRepack.symm (t,y)∈Z i:=⟨(t,y),⟨tH,yy⟩,rfl⟩
    obtain ⟨v,k,kp,dv,sg⟩:=oldHand i _ (keep 0 ⟨neg_nonpos.mpr hp,hp⟩)
    exact ⟨p i,i.val.property,qi,(fun r rJ t th=>prices i r _ rJ (keep t th)),v,k,kp,dv,sg c⟩
  intro n nJ q qK
  obtain ⟨i,qi,yy⟩:=cover q qK
  let y:=(e i) q
  let k:=P n (p i)
  have yV:=ET' i y yy
  have yT:=maps n i y yV
  have yy0:actualFillingNativeADMRead k y∈Z i:=⟨(0,y),⟨⟨neg_nonpos.mpr hp,hp⟩,yy⟩,rfl⟩
  have yy1:actualAxisRepack.symm (u n (P n q),y)∈Z i:=⟨(_,y),⟨abs_le.mp (heights n q qK),yy⟩,rfl⟩
  obtain ⟨W,wc,wr,one,joint⟩:=flow n k y yT
  have phys:=prices i (s n) (actualFillingNativeADMRead k y) nJ yy0
  let θ:=c30rTod5TrueComparisonClock (w j i) c
  have Lpos:0<graphActualClockSquare (c30rGSharpFromOriginal N Q (p i) (s n)) θ (actualFillingNativeADMRead k y):=
    lp.trans_le phys.hL
  have hand:=c30rTod6_every_true_unchanged_filling_column_reads_the_correct_sign_of_the_independently_selected_late_physical_clock_from_the_actual_original_future_direction
    N Q T smooth readT future raw (A n) (F n) (d n) (s n) (dp n) (sp n) (C n) (p i) k y yT W wc wr one joint (lor n)
    (src i _ yy0) (fun r hr=>(meet n i y yV).2.2 r hr 0) θ Lpos (seed j i _ yy0 c)
  exact ⟨p i,i.val.property,qi,hand,prices i (s n) _ nJ yy1⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_one_of_the_actual_solved_roots_on_the_varying_filled_manifolds_supplies_the_one_fixed_original_reference_and_true_weighted_price_on_a_whole_late_parameter_neighborhood_of_zero
