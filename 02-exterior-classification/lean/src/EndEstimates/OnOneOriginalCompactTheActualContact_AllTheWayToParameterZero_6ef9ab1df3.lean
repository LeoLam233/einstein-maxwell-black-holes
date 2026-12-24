import C30RTod6TheActualContactRootsOnDifferentCofinalDoublesChooseOnePhysicalComparisonClockBeforeEveryMovingInteriorAngleAndPayItsTrueCompactReservesDownToZero
import C30RTod6TheActualRimBoundsAndSinglePhysicalReferenceOnOneEnlargedOriginalCompactGiveEveryMovingGraphItsUniformAngleWhileTheFillingManifoldsChange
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

private def tod6TheGenuineSpatialChart6 (p:C30RBase H):OpenPartialHomeomorph (C30RBase H) SpaceModel where
  toPartialEquiv := extChartAt CutModel p
  open_source := isOpen_extChartAt_source p
  open_target := isOpen_extChartAt_target p
  continuousOn_toFun := continuousOn_extChartAt (I:=CutModel) p
  continuousOn_invFun := continuousOn_extChartAt_symm (I:=CutModel) p

/-- TeX 4393--4410, the compact interior step with genuinely *different*
filled manifolds: contact selects a single late physical solution as the
clock before the sphere angles are estimated. All interior differential
prices, the sign at the zero parameter, the positive height shift and the
compact maximum are now conclusions, not data supplied per root. -/
theorem c30rTod6_the_same_original_positive_roots_on_varying_compact_fillings_convert_only_physical_edge_prices_into_one_whole_original_compact_angle_bound_as_their_parameters_go_to_zero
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
    (eqn:∀n,actualFillingCompactADMPhysicalResidual (A n) ((F n).nativeSharp (s n)) 0 (u n)=0):
    ∃j:ℕ,let w:=fun x=>u j (P j x);let c:=2*h+1;
       (∃L>0,∀q∈K,∃p∈K,q∈(extChartAt CutModel p).source ∧
          let y:=(extChartAt CutModel p) q;let z:=actualAxisRepack.symm ((0:ℝ),y)
          let θ:=c30rTod5TrueComparisonClock (w∘(extChartAt CutModel p).symm) c
          L≤graphActualClockSquare (c30rGSharpFromOriginal N Q p 0) θ z ∧
          ∃v:SpaceModel,∃a:ℝ,0<a ∧ let X:=actualAxisRepack.symm ((1:ℝ),v)
            mfderiv STModel STModel (c30rSourceRoom N p) z X=a • H.timeDirection (c30rSourceRoom N p z) ∧
            0<fderiv ℝ θ z X) ∧
       ((∃rim≥1,∀ᶠn in atTop,∀q∈K \ interior K,∃(E:OpenPartialHomeomorph (C30RBase H) SpaceModel)(k:B n)(G:Cov2),
          q∈E.source ∧ C30RTod6OneTrueUnchangedChartOfThisMovingFilling (A n) (F n) (s n) (P n) O E k G ∧
          c30rTod6MovingOriginalGraphAndFixedClockAngle E G (fun x=>u n (P n x)) w q c≤rim) →
       ∃m≥1,∀ᶠn in atTop,∀q∈K,∀(E:OpenPartialHomeomorph (C30RBase H) SpaceModel)(k:B n)(G:Cov2),
          q∈E.source → C30RTod6OneTrueUnchangedChartOfThisMovingFilling (A n) (F n) (s n) (P n) O E k G →
          c30rTod6MovingOriginalGraphAndFixedClockAngle E G (fun x=>u n (P n x)) w q c∈Icc 1 m):=by
  classical
  obtain ⟨j,J,Jc,zJ,sj,late,prices⟩:=
    c30rTod6_one_of_the_actual_solved_roots_on_the_varying_filled_manifolds_supplies_the_one_fixed_original_reference_and_true_weighted_price_on_a_whole_late_parameter_neighborhood_of_zero
      N Q T smooth readT future raw B A F d s dp sp lim C flow lor initial P K O kc oo ko op
      (fun n=>(u n:B n→ℝ)) (fun n k=>(us n k).of_le (by simp)) us pos h hp heights read contact
  refine ⟨j,?_⟩
  let w:=fun x=>u j (P j x)
  let c:=2*h+1
  obtain ⟨a,b,C₀,L,ap,bp,cp,lp,all,hand⟩:=prices c
  constructor
  · refine ⟨L,lp,?_⟩
    intro q qK
    obtain ⟨p,pk,qe,cost,facing⟩:=all q qK
    exact ⟨p,pk,qe,(cost 0 zJ 0 ⟨neg_nonpos.mpr hp,hp⟩).hL,facing⟩
  rintro ⟨rim,rp,edge⟩
  obtain ⟨N₀,Nok⟩:=Filter.eventually_atTop.mp (late.and edge)
  let ii:=fun n:ℕ=>N₀+n
  have big(n:ℕ):N₀ ≤ ii n:=Nat.le_add_right _ _
  have same(n:ℕ)(p:C30RBase H)(pk:p∈K):C30RTod6OneTrueUnchangedChartOfThisMovingFilling
      (A n) (F n) (s n) (P n) O (tod6TheGenuineSpatialChart6 p) (P n p) (c30rGSharpFromOriginal N Q p (s n)):=by
    intro x xO xe
    obtain ⟨xs,rr,metric⟩:=read n p pk x xO xe
    refine ⟨xs,rr,?_⟩
    intro t
    let y:=(extChartAt CutModel p) x
    have eq:((F n).nativeSharp (s n)).metricAt 0 (P n p) (actualAxisRepack.symm (t,y))=
       ((F n).nativeSharp (s n)).metricAt 0 (P n p) (actualFillingNativeADMRead (P n p) y):=by
      simp only [ActualFillingNativeADMAtlas.metricAt,actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply]
    exact eq.trans (((F n).nativeSharpReadsAllOriginalMetricSlots (s n) 0 (P n p) y).trans (metric _ (sp n) t))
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
    exact ⟨tod6TheGenuineSpatialChart6 p,P (ii n) p,c30rGSharpFromOriginal N Q p (s (ii n)),qe,same (ii n) p pk,sg,price⟩
  obtain ⟨m,mp,bound⟩:=c30rTod6_the_original_edge_angles_and_one_original_weighted_clock_bound_all_the_actual_moving_graph_angles_on_the_whole_compact_even_when_its_filled_manifold_changes
    (fun n=>B (ii n)) (fun n=>A (ii n)) (fun n=>F (ii n)) (fun n=>s (ii n)) (fun n=>C (ii n) (s (ii n)) (sp (ii n)))
    (fun n=>P (ii n)) (fun n=>Pi (ii n)) K O kc oo ko (fun n=>op (ii n)) w (ws j) (fun n=>ac (ii n))
    (fun n=>u (ii n)) (fun n=>us (ii n)) (fun n=>pos (ii n)) (fun n=>eqn (ii n))
    (fun n=>lor (ii n) _ (sp (ii n))) (fun n=>initial (ii n)) c a b C₀ L (4*h+1) rim ap bp cp lp
    (by linarith only [hp]) rp (fun n=>hc (ii n)) rooms (fun n=>(Nok _ (big n)).2)
  refine ⟨m,mp,Filter.eventually_atTop.mpr ⟨N₀,?_⟩⟩
  intro n hn
  obtain ⟨v,rfl⟩:=Nat.exists_eq_add_of_le hn
  exact bound v
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_same_original_positive_roots_on_varying_compact_fillings_convert_only_physical_edge_prices_into_one_whole_original_compact_angle_bound_as_their_parameters_go_to_zero
