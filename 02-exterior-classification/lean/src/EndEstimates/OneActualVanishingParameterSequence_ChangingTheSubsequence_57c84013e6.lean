import C30RTod6OneActualReferenceOnTheChangingSharpFillingsPaysEveryTrueOriginalInteriorCompactnessRoomDownToZeroFromJustTheRemainingInnerBoundaryAngles
import C30RSeatSpin.OriginalPhysicalTheSameContinuedSharpCofinalGraphsPayTheFinalOriginalSectionWithoutAnotherNativeShiftOrContactPrice
import C30RSeatSpin.OriginalPhysicalTheSameStationaryErnstScalarIsJointlyContinuousOnTheTrueQuotientAndReadsEveryActualRetainedTimeR4
import C30RTod6TheClosedCofinalGraphsPassTheirNativeBaseLapsesToTheTrueUnitBaseNormalOfTheVerySameUncutZeroSectionAtAllMarkedPoints
namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.RestHarmonic Tod3.SpinClifford Tod3.SwitchedFlux Tod3.StationaryTransform
open scoped Topology Manifold ContDiff BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]{H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local instance c30rTod6FinalCoincidingOrbitCharts : ChartedSpace SpaceModel (C30RBase H):=H.actualOrbitChartedSpace

local instance c30rTod6FinalCoincidingOrbitSmooth : IsManifold CutModel ∞ (C30RBase H):=H.actualOrbitIsManifold

/-- A late estimate on one fixed original region need not hold on the
first finitely many members of the sequence. Transport only its weighted
graph observation to the unshifted sequence: the open set, matrices,
coframe and comparison clock are literally preserved. -/
private theorem genuineWeightedRoomOfSameLateTail6
    (G:ℝ→Cov2)(s:ℕ→ℝ)(u:ℕ→SpaceModel→ℝ)(k i:ℕ)(x:SpaceModel)(V:Set SpaceModel)
    (R:C30RTod5SharpCoreComparisonOrbitRoom G (fun n=>s (k+n)) (fun n=>u (k+n)) 0 x V i):
    Nonempty (C30RTod5SharpCoreComparisonOrbitRoom G s u 0 x V (k+i)):=by
  refine ⟨{R with weighted:=?_}⟩
  intro n big
  have kn:k≤n:=(Nat.le_add_right k i).trans big
  obtain ⟨l,rfl⟩:=Nat.exists_eq_add_of_le kn
  exact R.weighted l (Nat.le_of_add_le_add_left big)

/-- On the very same registered shrinking fillings and their original roots, the actual
local room extraction is performed only once. Its chosen subsequence gives the
global graph, every physical first jet, and the genuine final lapse. All inner
tail prices belong to this one section; a separately selected zero solution,
a zero-parameter compact root and any cutoff common to all radii are unnecessary. -/
theorem c30rTod6_the_same_vanishing_parameter_fills_give_one_true_global_zero_section_all_its_original_jets_and_the_uniform_physical_lapse_trace_on_every_original_marked_end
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
    (P:∀n,OpenPartialHomeomorph (C30RBase H) (B n))(q₀:C30RBase H)
    (u:∀n,B n→ᵇℝ)(sol:∀n,C30RTod5ActualNormalizedSharpZero (F n) (P n q₀) (s n) (u n))
    (us:∀n p,ContDiffOn ℝ ∞ (u n∘((A n).chart p).symm) ((A n).chart p).target)
    (Pi:∀n,ContMDiffOn CutModel CutModel ∞ (P n).symm (P n).target)
    (ac:∀n p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ ((A n).chart p).symm ((A n).chart p).target)
    (K O Kout:ℕ→Set (C30RBase H))(enter:ℕ→ℕ)(h:ℕ→ℝ)
    (cover:∀p,∃b,p∈interior (K b))
    (kc:∀b,IsCompact (K b))(oo:∀b,IsOpen (O b))(ko:∀b,K b⊆O b)
    (outer:∀b,IsCompact (Kout b))(sub:∀b,Kout b⊆K b)
    (tim:∀b p,p∈Kout b→0<c30rOldKillingNormAtBase N p ∧ c30rOldKillingNormAtBase N p<1)
    (op:∀b n,enter b≤n→O b⊆(P n).source)
    (hp:∀b,0≤h b)(heights:∀b n,enter b≤n→∀q∈K b,|u n (P n q)|≤h b)
    (ws:∀b n,enter b≤n→ContMDiffOn CutModel RModel ∞ (fun x=>u n (P n x)) (O b))
    (read:∀b n,enter b≤n→∀p∈K b,∀q∈O b,q∈(extChartAt CutModel p).source→
       P n q∈((A n).chart (P n p)).source ∧ (A n).chart (P n p) (P n q)=(extChartAt CutModel p) q ∧
       ∀r∈Icc (d n) 1,∀t:ℝ,(F n).G r (P n p) ((extChartAt CutModel p) q)=
         c30rGSharpFromOriginal N Q p r (actualAxisRepack.symm (t,(extChartAt CutModel p) q)))
    (contact:∀b n,enter b≤n→∀q∈K b,0≤c30rTod5NativeSharpContactGap (F n)
       (fun r x=>c30rTod2OriginalStationaryComparisonL N Q r ((P n).symm x)) (s n) (u n) (P n q))
    (inner:∀b j,enter b≤j→let w:=fun p=>u j (P j p);let c:=2*h b+1;
       (∃l>0,(∀p∈K b,l≤graphActualClockSquare (c30rGSharpFromOriginal N Q p 0)
          (c30rTod5TrueComparisonClock (c30rNativeHeight H w p) c) (c30rBaseOrigin H p)) ∧
          ∀ᶠn in atTop,∀p∈K b,∃(E:OpenPartialHomeomorph (C30RBase H) SpaceModel)(k:B n)(g:Cov2)(t:ℝ),
            p∈E.source ∧ C30RTod6OneTrueUnchangedChartOfThisMovingFilling (A n) (F n) (s n) (P n) (O b) E k g ∧
            l≤graphActualClockSquare g (c30rTod5TrueComparisonClock (w∘E.symm) c) (actualAxisRepack.symm (t,E p)))→
       ∃m≥1,∀ᶠn in atTop,∀q∈(K b \ interior (K b)) \ Kout b,
         ∃(E:OpenPartialHomeomorph (C30RBase H) SpaceModel)(a:B n)(G:Cov2),
         q∈E.source ∧ C30RTod6OneTrueUnchangedChartOfThisMovingFilling (A n) (F n) (s n) (P n) (O b) E a G ∧
         c30rTod6MovingOriginalGraphAndFixedClockAngle E G (fun x=>u n (P n x)) w q c≤m)
    {Inner : Type*} {Angular : Inner→Type*} [∀ i,TopologicalSpace (Angular i)]
    (ends : ∀ i,OpenPartialHomeomorph (C30RBase H) (ℝ×Angular i)) (bottom : Inner→ℝ) :
    let native := fun (n:ℕ) (p:C30RBase H)=>
      (c30rTod2OriginalStationaryComparisonL N Q (s n) ((P n).symm (P n p)))^(1/3:ℝ)/
      Real.sqrt (actualFillingCenteredNativePressure (A n) ((F n).nativeSharp (s n)) 0 (P n p)
         (u n∘((A n).chart (P n p)).symm))
    let jet := fun (p:C30RBase H) (v:C30RBase H→ℝ)=>
      actualGraphFullJetDisplay (c30rNativeHeight H v p) (c30rModelCenter H p)
    (∀ (i:Inner) (η:ℝ), 0<η → ∃r>0,∀ρ∈Ioo (0:ℝ) r,∀p∈(ends i).source,
       ((ends i) p).1= -Real.log ρ → ∀ᶠ n in atTop, |native n p|≤η) →
    (∀ i:Inner,
      (∃r>0,∀ρ∈Ioo (0:ℝ) r,∀p∈(ends i).source,((ends i) p).1= -Real.log ρ →
        c30rOriginalF H (N.product (0,p)).val≤1/2) ∨
      (∃c>0,∃r>0,∀ρ∈Ioo (0:ℝ) r,∀p∈(ends i).source,((ends i) p).1= -Real.log ρ →
        ∀v:C30RBase H→ℝ,c≤(c30rPhysicalReadout N Q 0 v p).2.1)) →
    ∃(seq:ℕ→ℕ)(w:C30RBase H→ℝ)(σ:C30RBase H→H.actualOutsideOpen),
      StrictMono seq ∧ ContMDiff CutModel RModel ∞ w ∧ w q₀=0 ∧ ContMDiff CutModel STModel ∞ σ ∧
      (∀p,σ p=N.product (w p,p) ∧ H.actualOrbitProjection (σ p)=p ∧
        c30rZeroPhysicalGraphLaw N Q p (c30rNativeHeight H w p) ∧
        c30rZeroMeasuredSectionAt N Q p (c30rNativeHeight H w p) ∧
        c30rZeroIntrinsicGeometryAt N Q p (c30rNativeHeight H w p) ∧
        Tendsto (fun n=>u (seq n) (P (seq n) p)) atTop (𝓝 (w p)) ∧
        Tendsto (fun n=>jet p (fun x=>u (seq n) (P (seq n) x))) atTop (𝓝 (jet p w)) ∧
        Tendsto (fun n=>native (seq n) p) atTop
          (𝓝 (c30rTod6UncutZeroUnitBaseKillingLapse N Q p (c30rNativeHeight H w p)))) ∧
      ∀ (i:Inner) (ε:ℝ),0<ε→∃b>bottom i,∀p∈(ends i).source,b≤((ends i) p).1→
        let a:=c30rPhysicalReadout N Q 0 w p
        |c30rScaledPhysicalLapse 0 a.2.1 a.2.2|<ε := by
  classical
  intro native jet measured factor
  let L:=fun (n:ℕ)(r:ℝ)(x:B n)=>c30rTod2OriginalStationaryComparisonL N Q r ((P n).symm x)
  have real(p:C30RBase H):c30rOldKillingNormAtBase N p<1:=by
    change c30rOriginalF H (c30rSourceRoom N p (c30rBaseOrigin H p))<1
    rw [c30rStationaryBaseEventReallyZero N p]
    exact raw _ (N.product (0,p)).property
  have pay(p:C30RBase H):∀ᶠn in atTop,
      let a:=P n p
      s n∈Icc (0:ℝ) 1 ∧ (A n).chart a a=c30rModelCenter H p ∧
      L n (s n) a=c30rSourceL N Q p (s n) (c30rBaseOrigin H p) ∧
      0≤c30rTod5NativeSharpContactGap (F n) (L n) (s n) (u n) a:=by
    obtain ⟨b,pb⟩:=cover p
    have pk:=interior_subset pb
    have ep:p∈(c30rTod6OriginalUnchangedOrbitOpenChart p).source:=mem_extChartAt_source _
    filter_upwards [eventually_ge_atTop (enter b)] with n hn
    have pp:=(op b n hn) (ko b pk)
    have here:=read b n hn p pk p (ko b pk) ep
    refine ⟨⟨(dp n).trans (sp n).1,(sp n).2⟩,here.2.1,?_,contact b n hn p pk⟩
    change c30rTod2OriginalStationaryComparisonL N Q (s n) ((P n).symm (P n p))=_
    rw [(P n).left_inv pp]
    let E:=c30rTod6OriginalUnchangedOrbitOpenChart p
    have atZero:=c30rTod2_the_literal_original_L_on_the_quotient_reads_the_identical_scalar_at_every_true_stationary_time
      N Q p (s n) 0 (c30rModelCenter H p) (E.map_source ep)
    change c30rTod2OriginalStationaryComparisonL N Q (s n) (E.symm (E p))=
      c30rSourceL N Q p (s n) (c30rBaseOrigin H p) at atZero
    rwa [E.left_inv ep] at atZero

  have solved := c30rTod6_the_actual_retained_native_filling_pressures_converge_to_the_unit_base_normal_of_one_global_uncut_horizontal_section_along_its_same_full_first_jet_diagonal
    N Q B A F L P q₀ s lim u sol us real pay (by
      intro p
      obtain ⟨b,pb⟩:=cover p
      let i:=fun n:ℕ=>enter b+n
      have le(n:ℕ):enter b ≤ i n:=Nat.le_add_right _ _
      have co:Tendsto i atTop atTop:=tendsto_atTop.mpr (fun m=>
        (eventually_ge_atTop m).mono (fun n hn=>hn.trans (Nat.le_add_left n (enter b))))
      obtain ⟨j,temporal,_,rooms⟩:=
        c30rTod6_the_same_single_reference_and_outer_contact_on_the_real_varying_fillings_reduce_all_original_local_compactness_rooms_to_only_the_remaining_marked_inner_boundary_angles
          N Q T smooth readT future raw (fun n=>B (i n)) (fun n=>A (i n)) (fun n=>F (i n))
          (fun n=>d (i n)) (fun n=>s (i n)) (fun n=>dp (i n)) (fun n=>sp (i n)) (lim.comp co)
          (fun n=>C (i n)) (fun n=>flow (i n)) (fun n=>lor (i n)) (fun n=>initial (i n))
          (fun n=>P (i n)) (K b) (O b) (kc b) (oo b) (ko b) (fun n=>op b (i n) (le n))
          (fun n=>u (i n)) (fun n=>us (i n)) (fun n=>(sol (i n)).2.2.1) (h b) (hp b)
          (fun n=>heights b (i n) (le n)) (fun n=>read b (i n) (le n))
          (fun n=>contact b (i n) (le n)) (fun n=>Pi (i n)) (fun n=>ws b (i n) (le n)) (fun n=>ac (i n))
          (fun n=>(sol (i n)).2.2.2) (Kout b) (outer b) (sub b) (tim b)
      obtain ⟨ell,ep,zero,tile⟩:=temporal
      obtain ⟨t₀,ht⟩:=Filter.eventually_atTop.mp tile
      have witness:=inner b (i j) (le j)
      obtain ⟨m,mp,moving⟩:=witness ⟨ell,ep,zero,Filter.eventually_atTop.mpr ⟨enter b+t₀,by
        intro n hn
        obtain ⟨l,rfl⟩:=Nat.exists_eq_add_of_le ((Nat.le_add_right (enter b) t₀).trans hn)
        exact ht l (Nat.le_of_add_le_add_left hn)⟩⟩
      obtain ⟨V,k,Vo,VS,strict,bdd,tar,same,whole,⟨R⟩⟩:=rooms ⟨m,mp,co.eventually moving⟩ p pb
      refine ⟨V,enter b+k,-h b,h b,Vo,VS,strict,?_,?_,?_,?_,?_⟩
      · intro n hn
        obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le ((Nat.le_add_right (enter b) k).trans hn)
        exact bdd r (Nat.le_of_add_le_add_left hn)
      · intro n hn
        obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le ((Nat.le_add_right (enter b) k).trans hn)
        exact tar r (Nat.le_of_add_le_add_left hn)
      · intro n hn
        obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le ((Nat.le_add_right (enter b) k).trans hn)
        exact same r (Nat.le_of_add_le_add_left hn)
      · intro n hn
        obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le ((Nat.le_add_right (enter b) k).trans hn)
        exact whole r (Nat.le_of_add_le_add_left hn)
      · exact genuineWeightedRoomOfSameLateTail6
            (fun r=>c30rGSharpFromOriginal N Q p r) s (fun n=>c30rNativeHeight H (fun x=>u n (P n x)) p)
            (enter b) k (c30rModelCenter H p) V R )

  obtain ⟨seq,w,σ,incr,wc,wbase,sc,roots⟩:=solved
  refine ⟨seq,w,σ,incr,wc,wbase,sc,roots,?_⟩
  intro i
  let e:=ends i
  have law(p:C30RBase H)(_ : p∈e.source):c30rZeroPhysicalGraphLaw N Q p (c30rNativeHeight H w p):=(roots p).2.2.1
  have baseLim(p:C30RBase H)(_ : p∈e.source):Tendsto (fun n=>native (seq n) p) atTop
      (𝓝 (c30rTod6UncutZeroUnitBaseKillingLapse N Q p (c30rNativeHeight H w p))):=(roots p).2.2.2.2.2.2.2
  rcases factor i with ⟨r,rp,small⟩|⟨c,cp,r,rp,lower⟩
  · apply c30rTod6_all_sufficiently_small_measured_original_spheres_force_uniform_decay_of_the_actual_horizontal_lapse_of_the_same_final_zero_section_along_its_whole_counted_log_tail
      N Q w e (bottom i) (fun n=>native (seq n)) wc law baseLim
    intro η ηp
    obtain ⟨a,ap,test⟩:=measured i η ηp
    refine ⟨min r a,lt_min rp ap,?_⟩
    intro ρ hρ p inside depth
    exact ⟨small ρ ⟨hρ.1,hρ.2.trans_le (min_le_left _ _)⟩ p inside depth,
       incr.tendsto_atTop.eventually (test ρ ⟨hρ.1,hρ.2.trans_le (min_le_right _ _)⟩ p inside depth)⟩
  · apply c30rTod6_the_genuine_measured_Ernst_lower_price_on_the_same_original_small_spheres_transfers_their_uncut_base_lapse_to_the_registered_horizontal_inner_trace
      N Q w e (bottom i) (fun n=>native (seq n)) wc law baseLim c cp
    intro η ηp
    obtain ⟨a,ap,test⟩:=measured i η ηp
    refine ⟨min r a,lt_min rp ap,?_⟩
    intro ρ hρ p inside depth
    exact ⟨real p,lower ρ ⟨hρ.1,hρ.2.trans_le (min_le_left _ _)⟩ p inside depth w,
       incr.tendsto_atTop.eventually (test ρ ⟨hρ.1,hρ.2.trans_le (min_le_right _ _)⟩ p inside depth)⟩
end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod6_the_same_vanishing_parameter_fills_give_one_true_global_zero_section_all_its_original_jets_and_the_uniform_physical_lapse_trace_on_every_original_marked_end
