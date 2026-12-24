import C30RTod6OnOneOriginalCompactTheActualContactRootsOfVaryingFillingsNeedOnlyPhysicalBoundaryAnglesToBoundTheirEntireInteriorAllTheWayToParameterZero
import C30RTod6TheActualExistingMovingRootsOnEveryOriginalTimelikeOuterCutPayTheirWholeFixedReferenceAngleDownToZeroFromTheirOwnNativeContactAndAnyTrueTilePressure
import C30RTod6ThePositivePressureOfOneLatePhysicalClockOnActualDifferentFillingTilesPassesToEveryTrueOriginalZeroParameterChartBeforeTheLimitingGraphExists
import C30RTod6EveryInteriorPointOfTheSameTrueCompactGetsItsOwnOriginalZeroParameterCompactnessRoomFromItsActualLateReferenceAndPhysicalInteriorAngle
import C30RTod6TheActualContactRootsOnDifferentCofinalDoublesChooseOnePhysicalComparisonClockBeforeEveryMovingInteriorAngleAndPayItsTrueCompactReservesDownToZero
import C30RTod6TheActualRimBoundsAndSinglePhysicalReferenceOnOneEnlargedOriginalCompactGiveEveryMovingGraphItsUniformAngleWhileTheFillingManifoldsChange
import C30RSeatSpin.OriginalPhysicalTheSameStationaryErnstScalarIsJointlyContinuousOnTheTrueQuotientAndReadsEveryActualRetainedTimeR4
namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.RestHarmonic Tod3.SpinClifford Tod3.SwitchedFlux Tod3.StationaryTransform
open scoped Topology Manifold ContDiff BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]{H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local instance : ChartedSpace SpaceModel (C30RBase H):=H.actualOrbitChartedSpace

local instance : IsManifold CutModel ∞ (C30RBase H):=H.actualOrbitIsManifold

/-- One true root is chosen before treating the inner boundaries. Its centered
clock is strictly temporal at zero at every original orbit of K. A genuine
timelike exterior compact pays its entire own boundary. For all remaining
physical boundary points only a measured angle, not an interior PDE estimate,
is needed to produce every local input of the uncut section constructor. -/
theorem c30rTod6_the_same_single_reference_and_outer_contact_on_the_real_varying_fillings_reduce_all_original_local_compactness_rooms_to_only_the_remaining_marked_inner_boundary_angles
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
    (T:M→ℝ)(smooth:ContMDiffOn STModel RModel ∞ T H.outside)
    (readT:∀q:H.actualOutsideOpen,N.product.symm q=(T q.val,H.actualOrbitProjection q))
    (future:∀q∈H.outside,∀v:TVec q,FutureCausal H.g H.timeDirection q v→
      0<actualStationaryRealTangent (mfderiv STModel RModel T q v))
    (raw:∀x∈H.outside,c30rOriginalF H x<1)
    (B:ℕ→Type*)[∀n,TopologicalSpace (B n)][∀n,T2Space (B n)][∀n,CompactSpace (B n)]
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
    (u:∀n,B n→ᵇℝ)
    (us:∀n p,ContDiffOn ℝ ∞ (u n∘((A n).chart p).symm) ((A n).chart p).target)
    (pos:∀n,((F n).nativeSharp (s n)).pressureAdmissible 0 (u n))
    (h:ℝ)(hp:0≤h)(heights:∀n q,q∈K→|u n (P n q)|≤h)
    (read:∀n p,p∈K→∀q∈O,q∈(extChartAt CutModel p).source→
      P n q∈((A n).chart (P n p)).source ∧ (A n).chart (P n p) (P n q)=(extChartAt CutModel p) q ∧
      ∀r∈Icc (d n) 1,∀t:ℝ,(F n).G r (P n p) ((extChartAt CutModel p) q)=
        c30rGSharpFromOriginal N Q p r (actualAxisRepack.symm (t,(extChartAt CutModel p) q)))
    (contact:∀n q,q∈K→0≤c30rTod5NativeSharpContactGap (F n)
      (fun s b=>c30rTod2OriginalStationaryComparisonL N Q s ((P n).symm b)) (s n) (u n) (P n q))
    (Pi:∀n,ContMDiffOn CutModel CutModel ∞ (P n).symm (P n).target)
    (ws:∀n,ContMDiffOn CutModel RModel ∞ (fun x=>u n (P n x)) O)
    (ac:∀n p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ ((A n).chart p).symm ((A n).chart p).target)
    (eqn:∀n,actualFillingCompactADMPhysicalResidual (A n) ((F n).nativeSharp (s n)) 0 (u n)=0)
    (Kout:Set (C30RBase H))(outer:IsCompact Kout)(sub:Kout⊆K)
    (tim:∀p∈Kout,0<c30rOldKillingNormAtBase N p ∧ c30rOldKillingNormAtBase N p<1):
    ∃j:ℕ,let v:=fun n x=>u n (P n x);let w:=v j;let c:=2*h+1;
      (∃l>0,(∀p∈K,l≤graphActualClockSquare (c30rGSharpFromOriginal N Q p 0)
        (c30rTod5TrueComparisonClock (c30rNativeHeight H w p) c) (c30rBaseOrigin H p)) ∧
        ∀ᶠn in atTop,∀p∈K,∃(E:OpenPartialHomeomorph (C30RBase H) SpaceModel)(k:B n)(g:Cov2)(t:ℝ),
        p∈E.source ∧ C30RTod6OneTrueUnchangedChartOfThisMovingFilling (A n) (F n) (s n) (P n) O E k g ∧
        l≤graphActualClockSquare g (c30rTod5TrueComparisonClock (w∘E.symm) c) (actualAxisRepack.symm (t,E p))) ∧
      (∃m≥1,∀ᶠn in atTop,∀p∈Kout,c30rTod6MovingOriginalGraphAndFixedClockAngle (c30rTod6OriginalUnchangedOrbitOpenChart p)
          (c30rGSharpFromOriginal N Q p (s n)) (v n) w p c∈Icc 1 m) ∧
      ((∃m≥1,∀ᶠn in atTop,∀q∈(K \ interior K) \ Kout,∃(E:OpenPartialHomeomorph (C30RBase H) SpaceModel)(k:B n)(G:Cov2),
        q∈E.source ∧ C30RTod6OneTrueUnchangedChartOfThisMovingFilling (A n) (F n) (s n) (P n) O E k G ∧
        c30rTod6MovingOriginalGraphAndFixedClockAngle E G (v n) w q c≤m)→
       ∀p∈interior K,let x:=c30rModelCenter H p;let hs:=fun n=>c30rNativeHeight H (v n) p;
        let G:=fun r=>c30rGSharpFromOriginal N Q p r;
        ∃(V:Set SpaceModel)(i:ℕ),IsOpen V ∧ V⊆(extChartAt CutModel p).target ∧
          (∀y∈V,∀u':SpaceModel→ℝ,c30rOriginalF H (c30rLocalGraphInSpacetime N p u' y)<1) ∧
          (∀n≥i,∀y∈V,hs n y∈Icc (-h) h) ∧ (∀n≥i,V⊆((A n).chart (P n p)).target) ∧
          (∀n≥i,EqOn (hs n) (u n∘((A n).chart (P n p)).symm) V) ∧
          (∀n≥i,∀t y,y∈V→G (s n) (actualAxisRepack.symm (t,y))=
             ((F n).nativeSharp (s n)).metricAt 0 (P n p) (actualAxisRepack.symm (t,y))) ∧
          Nonempty (C30RTod5SharpCoreComparisonOrbitRoom G s hs 0 x V i)):=by
  classical
  obtain ⟨j,J,Jc,zJ,sj,late,prices⟩:=
    c30rTod6_one_of_the_actual_solved_roots_on_the_varying_filled_manifolds_supplies_the_one_fixed_original_reference_and_true_weighted_price_on_a_whole_late_parameter_neighborhood_of_zero
      N Q T smooth readT future raw B A F d s dp sp lim C flow lor initial P K O kc oo ko op
      (fun n=>(u n:B n→ℝ)) (fun n k=>(us n k).of_le (by simp)) us pos h hp heights read contact
  let v:=fun (n:ℕ)(x:C30RBase H)=>u n (P n x)
  let w:=v j
  let c:=2*h+1
  obtain ⟨a,b,C₀,L,ap,bp,cp,lp,all,hand⟩:=prices c
  have same(n:ℕ)(p:C30RBase H)(pk:p∈K):C30RTod6OneTrueUnchangedChartOfThisMovingFilling
      (A n) (F n) (s n) (P n) O (c30rTod6OriginalUnchangedOrbitOpenChart p) (P n p) (c30rGSharpFromOriginal N Q p (s n)):=by
    intro x xO xe
    obtain ⟨xs,rr,metric⟩:=read n p pk x xO xe
    refine ⟨xs,rr,?_⟩
    intro t
    let y:=(extChartAt CutModel p) x
    have eq:((F n).nativeSharp (s n)).metricAt 0 (P n p) (actualAxisRepack.symm (t,y))=
       ((F n).nativeSharp (s n)).metricAt 0 (P n p) (actualFillingNativeADMRead (P n p) y):=by
      simp only [ActualFillingNativeADMAtlas.metricAt,actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply]
    exact eq.trans (((F n).nativeSharpReadsAllOriginalMetricSlots (s n) 0 (P n p) y).trans (metric _ (sp n) t))
  have paid(n:ℕ)(nJ:s n∈J)(q:C30RBase H)(qK:q∈K):
       ∃(E:OpenPartialHomeomorph (C30RBase H) SpaceModel)(k:B n)(g:Cov2)(t:ℝ),
       q∈E.source ∧ C30RTod6OneTrueUnchangedChartOfThisMovingFilling (A n) (F n) (s n) (P n) O E k g ∧
       L≤graphActualClockSquare g (c30rTod5TrueComparisonClock (w∘E.symm) c) (actualAxisRepack.symm (t,E q)):=by
    obtain ⟨p,pk,qe,_,rr⟩:=hand n nJ q qK
    exact ⟨c30rTod6OriginalUnchangedOrbitOpenChart p,P n p,c30rGSharpFromOriginal N Q p (s n),u n (P n q),qe,same n p pk,rr.hL⟩
  have press(p:C30RBase H)(pk:p∈K):
      L≤graphActualClockSquare (c30rGSharpFromOriginal N Q p 0)
        (c30rTod5TrueComparisonClock (c30rNativeHeight H w p) c) (c30rBaseOrigin H p):=by
    let e:=c30rTod6OriginalUnchangedOrbitOpenChart p
    have ep:p∈e.source:=mem_extChartAt_source _
    have low:c30rOriginalF H (c30rSourceRoom N p (c30rBaseOrigin H p))<1:=by
      apply raw; unfold c30rSourceRoom; exact (N.product _).property
    apply c30rTod6_the_pressure_floor_measured_on_some_actual_receiving_tile_of_every_late_root_is_the_floor_of_the_specified_true_original_chart_at_zero
       N Q p p e ep O oo (ko pk) w (ws j) 0 c L (c30rBaseOrigin_inside H p) low B A F s lim P op Pi ac
    exact late.mono (fun n nJ=>⟨⟨P n p,same n p pk⟩,paid n nJ p pk⟩)
  obtain ⟨mi,mi1,direct⟩:=c30rTod6_the_actual_outer_timelike_compact_needs_only_its_real_moving_filling_contacts_and_some_true_reference_pressure_to_pay_its_entire_boundary_angle_down_to_zero
    N Q Kout O outer oo (sub.trans ko) tim B A F P op Pi ac s (fun n=>(u n:B n→ℝ)) (fun n k=>(us n k).of_le (by simp)) pos
    (fun n q hq=>contact n q (sub hq)) (fun n p pk q qo qe=>by obtain ⟨h₁,h₂,h₃⟩:=read n p (sub pk) q qo qe; exact ⟨h₁,h₂,h₃ _ (sp n)⟩)
    w (ws j) c L lp
  have half:∀ᶠn in atTop,s n∈Icc (0:ℝ) (1/2):=by
    have Hs:=lim.eventually (gt_mem_nhds (by norm_num:(0:ℝ)<1/2))
    exact Hs.mono (fun n hn=>⟨(dp n).trans (sp n).1,le_of_lt hn⟩)
  have rimOut:∀ᶠn in atTop,∀p∈Kout,c30rTod6MovingOriginalGraphAndFixedClockAngle (c30rTod6OriginalUnchangedOrbitOpenChart p)
          (c30rGSharpFromOriginal N Q p (s n)) (v n) w p c∈Icc 1 mi:=by
    filter_upwards [late,half] with n nJ sn
    intro p hp'
    have R:=direct n sn p hp' (paid n nJ p (sub hp'))
    let e:=c30rTod6OriginalUnchangedOrbitOpenChart p
    let hu:=c30rNativeHeight H (v n) p
    let y:=c30rModelCenter H p
    have ep:p∈e.source:=mem_extChartAt_source _
    have val:hu y=v n p:=by change v n (e.symm (e p))=v n p;rw [e.left_inv ep]
    have den:actualGraphVerticalPhysicalSlope hu=c30rHeightSlope hu:=by
      funext z k; exact actualGraph_same_regraph_actual_slope_in_Appendix_axis hu (actualAxisRepack z).2 k
    change -chartB (c30rGSharpFromOriginal N Q p (s n)) (actualAxisRepack.symm (v n p,y))
      (stationaryGraphNormalCoord _ (actualGraphVerticalPhysicalSlope hu) _) (graphActualTemporalObserver _ (c30rTod5TrueComparisonClock (c30rNativeHeight H w p) c) _)∈Icc 1 mi
    rwa [←val,den]
  refine ⟨j,⟨L,lp,press,late.mono (fun n nJ=>paid n nJ)⟩,⟨mi,mi1,rimOut⟩,?_⟩
  rintro ⟨mo,mo1,inner⟩
  let rim:=max mi mo
  have rp:1≤rim:=mi1.trans (le_max_left _ _)
  have edge:∀ᶠn in atTop,∀q∈K \ interior K,∃(E:OpenPartialHomeomorph (C30RBase H) SpaceModel)(k:B n)(G:Cov2),
      q∈E.source ∧ C30RTod6OneTrueUnchangedChartOfThisMovingFilling (A n) (F n) (s n) (P n) O E k G ∧
      c30rTod6MovingOriginalGraphAndFixedClockAngle E G (v n) w q c≤rim:=by
    filter_upwards [rimOut,inner] with n o i
    intro q qK
    by_cases outerq:q∈Kout
    · exact ⟨c30rTod6OriginalUnchangedOrbitOpenChart q,P n q,_,mem_extChartAt_source _,same n q qK.1,(o q outerq).2.trans (le_max_left _ _)⟩
    · obtain ⟨E,k,G,qE,wet,cost⟩:=i q ⟨qK,outerq⟩
      exact ⟨E,k,G,qE,wet,cost.trans (le_max_right _ _)⟩
  obtain ⟨N₀,Nok⟩:=Filter.eventually_atTop.mp (late.and edge)
  let ii:=fun n:ℕ=>N₀+n
  have big(n:ℕ):N₀ ≤ ii n:=Nat.le_add_right _ _
  have hc(n:ℕ)(q:C30RBase H)(qK:q∈K):u n (P n q)-w q+c∈Icc 1 (4*h+1):=by
    have e:=abs_le.mp (heights n q qK)
    have f:=abs_le.mp (heights j q qK)
    dsimp only [w,c]
    constructor <;> linarith [e.1,e.2,f.1,f.2]
  have rooms(n:ℕ)(q:C30RBase H)(qK:q∈K):∃(E:OpenPartialHomeomorph (C30RBase H) SpaceModel)(k:B (ii n))(g:Cov2),
      q∈E.source ∧ C30RTod6OneTrueUnchangedChartOfThisMovingFilling (A (ii n)) (F (ii n)) (s (ii n)) (P (ii n)) O E k g ∧
      let θ:=c30rTod5TrueComparisonClock (w∘E.symm) c
      0<fderiv ℝ θ (actualFillingNativeADMRead k (E q)) (actualAxisRepack.symm (1,(C (ii n) (s (ii n)) (sp (ii n))).v k (E q))) ∧
      C30RLead14OriginalWeightedReserve g θ (actualAxisRepack.symm (u (ii n) (P (ii n) q),E q)) a b C₀ L:=by
    obtain ⟨p,pk,qe,sg,price⟩:=hand (ii n) (Nok _ (big n)).1 q qK
    exact ⟨c30rTod6OriginalUnchangedOrbitOpenChart p,P (ii n) p,c30rGSharpFromOriginal N Q p (s (ii n)),qe,same (ii n) p pk,sg,price⟩
  obtain ⟨m,mp,bound⟩:=c30rTod6_the_original_edge_angles_and_one_original_weighted_clock_bound_all_the_actual_moving_graph_angles_on_the_whole_compact_even_when_its_filled_manifold_changes
    (fun n=>B (ii n)) (fun n=>A (ii n)) (fun n=>F (ii n)) (fun n=>s (ii n)) (fun n=>C (ii n) (s (ii n)) (sp (ii n)))
    (fun n=>P (ii n)) (fun n=>Pi (ii n)) K O kc oo ko (fun n=>op (ii n)) w (ws j) (fun n=>ac (ii n))
    (fun n=>u (ii n)) (fun n=>us (ii n)) (fun n=>pos (ii n)) (fun n=>eqn (ii n))
    (fun n=>lor (ii n) _ (sp (ii n))) (fun n=>initial (ii n)) c a b C₀ L (4*h+1) rim ap bp cp lp
    (by linarith only [hp]) rp (fun n=>hc (ii n)) rooms (fun n=>(Nok _ (big n)).2)
  intro p pi
  have pk:p∈K:=interior_subset pi
  apply c30rTod6_the_same_moving_filling_interior_angle_and_a_centered_physical_pressure_supply_the_whole_actual_original_local_compactness_room_and_all_of_its_retained_page_reads
    N Q T smooth readT future raw B A F P d s j (dp j) sp (C j) (flow j) (lor j) (initial j)
    (fun n=>(u n:B n→ℝ)) us (pos j) K O oo ko p pi h c m mp heights (fun n=>read n p pk)
  · exact lp.trans_le (press p pk)
  · exact Filter.eventually_atTop.mpr ⟨N₀,by
      intro n hn q qK qE
      obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hn
      exact bound k q qK (c30rTod6OriginalUnchangedOrbitOpenChart p) _ _ qE (same _ p pk)⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_same_single_reference_and_outer_contact_on_the_real_varying_fillings_reduce_all_original_local_compactness_rooms_to_only_the_remaining_marked_inner_boundary_angles
