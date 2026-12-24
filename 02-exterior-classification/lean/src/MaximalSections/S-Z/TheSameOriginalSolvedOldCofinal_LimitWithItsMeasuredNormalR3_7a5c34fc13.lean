import C30RTod5TheActualOldCofinalPagesPreserveTheirLiteralCutAndDoubleForOneSubsequenceLimitOfTheVerySameSolvedHeights
import C30RSeatSpin.OriginalPhysicalEveryPointOfTheSameCofinalOldSequenceGetsItsRealObserverFromOneFixedCutAndItsActualRims

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix Metric ContinuousLinearMap
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford Tod3.SwitchedFlux
open scoped Topology Manifold ContDiff BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe uM uS
variable {M:Type uM}{S:Type uS}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

def C30RTod5TheActualRetainedOldPageNativeTimeAngle
    {N:RestActualOriginalPhysicalEndReceipt H τ}{Qe:ActualNormalizedErnstPotentials H}
    {q₀:Q}{f:Q→ℝ}{O:Set Q}
    (V:C30RTod5TheSameOldRetainedPageWithItsLiteralOriginalCutAndDouble N Qe q₀ f O)(q:Q):ℝ:=
  letI:=V.atlas
  letI:=V.man
  let data:= V.F.the_same_normalized_sharp_zero_pays_every_native_room_input
    (actualFillingDoubleIncl V.d true ⟨q₀,V.zeroInside⟩) 1 V.u V.inverseAtlas V.zero
  let R:=(V.F.nativeSharp 1).registerSameHeight 0 V.u
    (fun j=>(data.2.1 j).of_le (by simp)) (data.2.2 0).1
  R.writtenFixedComparisonAngle (fun _=>0) (V.P q) (V.A.chart (V.P q) (V.P q))

set_option maxHeartbeats 0 in
/-- The first global uncut old graph uses a subsequence of the same
original solved heights, not of another artificial double family.
The only boundary pricing is on one fixed physical compact core
around each point, with the native time observer on its actual rims. -/
theorem c30rTod5_the_original_old_graph_is_the_single_global_maximal_limit_of_its_actual_native_cut_sequence_once_its_true_fixed_rims_are_paid
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (T:M→ℝ)(Tread:∀p:H.actualOutsideOpen,N.product.symm p=(T p.val,H.actualOrbitProjection p))
    (Ts:ContMDiffOn STModel RModel ∞ T H.outside)
    (Tf:∀p∈H.outside,∀v:TVec p,FutureCausal H.g H.timeDirection p v→
      0<actualStationaryRealTangent (mfderiv STModel RModel T p v))
    {I:Type*}[Fintype I]{Y:I→Type*}[∀i,TopologicalSpace (Y i)]
    (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(q₀:Q)(f:ℕ→Q→ℝ)(O:ℕ→Set Q)
    (ret:∀K:Set Q,IsCompact K→∀ᶠ n in atTop,K⊆O n)
    (native:∀ᶠ n in atTop,Nonempty (C30RTod5TheSameOldRetainedPageWithItsLiteralOriginalCutAndDouble N Qe q₀ (f n) (O n)))
    (compact:∀K:Set Q,IsCompact K→∃A:ℝ,∀ᶠ n in atTop,∀q∈K,|f n q|≤A)
    (rims:∀p:Q,∃s:I→ℝ,
      let K:=c30rTod5SameOriginalCut e s
      IsCompact K ∧ p∈interior K ∧
      (∀i,IsClosed {q:Q|q∈(e i).source ∧ s i≤(e i q).1}) ∧
      ∃J≥1,∀ᶠ n in atTop,∀V:C30RTod5TheSameOldRetainedPageWithItsLiteralOriginalCutAndDouble N Qe q₀ (f n) (O n),
        ∀i y,(s i,y)∈(e i).target→(e i).symm (s i,y)∈K→
          C30RTod5TheActualRetainedOldPageNativeTimeAngle V ((e i).symm (s i,y))≤J):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    ∃(k:ℕ→ℕ)(w:Q→ℝ)(σ:Q→H.actualOutsideOpen),
      StrictMono k ∧ ContMDiff CutModel RModel ∞ w ∧ w q₀=0 ∧
      ContMDiff CutModel STModel ∞ σ ∧
      (∀p,σ p=N.product (w p,p) ∧ H.actualOrbitProjection (σ p)=p ∧
        Tendsto (fun n=>f (k n) p) atTop (𝓝 (w p)) ∧
        c30rTod5CofinalNativeMaximalAt N Qe 1 p (c30rNativeHeight H w p)) ∧
      ∀p,
        let v:=c30rNativeHeight H w p
        let y:=c30rModelCenter H p
        let G:=c30rSourceMetric N p
        let z:=c30rHeightPoint v y
        let m:=(σ p).val
        let N₀:=(Real.sqrt (stationaryGraphPressure G (c30rHeightSlope v) z))⁻¹
        let n:=mfderiv STModel STModel (c30rSourceRoom N p) z (stationaryGraphNormalCoord G (c30rHeightSlope v) z)
        H.g m n n= -1 ∧
        (∀e:SpaceModel,H.g m n (mfderiv CutModel STModel (c30rLocalGraphInSpacetime N p v) y e)=0) ∧
        -H.g m n (H.T m)=N₀ ∧ 0<N₀:=by
  classical
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  obtain ⟨n₀,existsPage⟩:=eventually_atTop.mp native
  let V(n:ℕ):= (existsPage (n+n₀) (Nat.le_add_left n₀ n)).some
  let K(n:ℕ):Set Q:=(V n).K
  let W(n:ℕ):Set Q:=O (n+n₀)
  let d(n:ℕ):K n→ℝ:=(V n).d
  let D(n:ℕ):Type uM:=ActualFillingDouble (d n)
  letI(n:ℕ):T2Space (D n):=(V n).t2
  letI(n:ℕ):CompactSpace (D n):=(V n).compact
  letI(n:ℕ):PreconnectedSpace (D n):=(V n).conn
  letI(n:ℕ):Nonempty (D n):=(V n).ne
  letI(n:ℕ):ChartedSpace SpaceModel (D n):=(V n).atlas
  letI(n:ℕ):IsManifold CutModel ∞ (D n):=(V n).man
  let A(n:ℕ):ActualSpatialMetricAtlas (D n):=(V n).A
  let F(n:ℕ):C30RTod5ActualSameFillingSharpFamily (A n):=(V n).F
  let futureCol(n:ℕ):C30RTod5PhysicalFutureAffineColumn (A n) (F n) 1:=(V n).future
  let base(n:ℕ):D n:=actualFillingDoubleIncl (d n) true ⟨q₀,(V n).zeroInside⟩
  let h(n:ℕ):D n→ᵇℝ:=(V n).u
  let P(n:ℕ):OpenPartialHomeomorph Q (D n):=(V n).P
  let f'(n:ℕ):Q→ℝ:=f (n+n₀)
  have past {G:ℕ→Prop}(p:∀ᶠ n in atTop,G n):∀ᶠ n in atTop,G (n+n₀):=by
    obtain ⟨a,h⟩:=eventually_atTop.mp p
    exact eventually_atTop.mpr ⟨a,fun n andn=>h _ (andn.trans (Nat.le_add_right n n₀))⟩
  have ex (K:Set Q)(KC:IsCompact K):∀ᶠ n in atTop,K⊆W n:=past (ret K KC)
  have retain(K:Set Q)(KC:IsCompact K):∀ᶠ n in atTop,K⊆(P n).source:=by
    filter_upwards [ex K KC] with n h
    rw [show (P n).source=W n from (V n).source]
    exact h
  have oldHeight(K:Set Q)(KC:IsCompact K):∃A:ℝ,∀ᶠ n in atTop,∀q∈K,|f' n q|≤A:=by
    obtain ⟨a,h⟩:=compact K KC
    exact ⟨a,past h⟩
  have sameHeight(n:ℕ)(q:Q)(qr:q∈(P n).source):f' n q=h n (P n q):=
    (V n).sameHeight q ((V n).source ▸ qr)
  have initial(n:ℕ):=show ∃p:D n,
      let y:=(A n).chart p p
      let G:=((F n).nativeSharp 1).metricAt 0 p
      let z:=actualFillingNativeADMRead p y
      let B:=actualAxisRepack.symm ((1:ℝ),(futureCol n).v p y)
      chartB G z (eAxis 0) (eAxis 0)<0 ∧ chartB G z B (eAxis 0)<0 from
    ⟨base n,(V n).initial⟩
  have reg(n:ℕ)(p q:Q)(pp:p∈(P n).source)(qq:q∈(P n).source)(pq:q∈(extChartAt CutModel p).source):=
    (V n).register p q ((V n).source ▸ pp) ((V n).source ▸ qq) pq
  have comparison:=
    c30rTod5_each_point_of_the_same_old_cofinal_sequence_has_its_original_maximal_limit_room_from_only_its_true_fixed_rim_angles
      N Qe T Tread Ts Tf e D A F futureCol h base (fun n=>(V n).zero) (fun n=>(V n).inverseAtlas)
      (fun n=>(V n).lorentz) initial P retain f' sameHeight oldHeight reg
      (by
        intro p
        obtain ⟨s,kc,q,sides,J,J₁,prices⟩:=rims p
        refine ⟨s,kc,q,sides,J,J₁,?_⟩
        filter_upwards [past prices] with n bound
        exact bound (V n))
  let data(n:ℕ):=(F n).the_same_normalized_sharp_zero_pays_every_native_room_input
    (base n) 1 (h n) (V n).inverseAtlas (V n).zero
  have read(n:ℕ)(p q:W n)(qq:q.val∈(extChartAt CutModel p.val).source):
      let X:=actualFillingDoubleIncl (d n) true ⟨p.val,(V n).inside p.property⟩
      let Y:=actualFillingDoubleIncl (d n) true ⟨q.val,(V n).inside q.property⟩
      let y:=(extChartAt CutModel p.val) q.val
      Y∈((A n).chart X).source ∧ (A n).chart X Y=y ∧
      ∀a:ℝ,(F n).G 1 X y=c30rGSharpFromOriginal N Qe p.val 1 (actualAxisRepack.symm (a,y)):=by
    intro X Y y
    have phys:=(V n).register p.val q.val p.property q.property qq
    rw [(V n).read p.val p.property,(V n).read q.val q.property] at phys
    exact ⟨phys.1,phys.2.1,fun a=>((F n).nativeSharpReadsAllOriginalMetricSlots 1 0 X y).symm.trans (phys.2.2 a)⟩
  have literal(n:ℕ):c30rTod5PositiveFillingHeightOnOriginalBase (K n) (d n) (h n)=f' n:=(V n).literalHeight.symm
  let f''(n:ℕ):Q→ℝ:=c30rTod5PositiveFillingHeightOnOriginalBase (K n) (d n) (h n)
  have hf'':f''=f':=funext literal
  obtain ⟨k,w,σ,mono,ws,w0,σs,σread,nn⟩:=
    c30rTod5_the_literal_cofinal_native_fills_and_physical_comparison_prices_give_one_uncut_section_with_its_own_original_unit_normal
      N Qe K W (fun n=>(V n).inside) ex d q₀ (fun n=>(V n).zeroInside)
      A F h (fun _=>1) 1 (by norm_num) tendsto_const_nhds
      (Filter.Eventually.of_forall (fun n=>(V n).zero.2.1)) (fun n=>(data n).2.1)
      (fun n=>((data n).2.2 1).1) (fun n=>((data n).2.2 1).2) read
      (by
        change ∀K:Set Q,IsCompact K→∃A:ℝ,∀ᶠ n in atTop,∀q∈K,|f'' n q|≤A
        rw [hf'']
        exact oldHeight)
      (by
        intro p
        obtain ⟨r,rp,n₁,win,h⟩:=comparison p
        refine ⟨r,rp,n₁,win,Or.inl rfl,?_⟩
        change Nonempty (C30RTod5SharpCoreComparisonOrbitRoom (c30rGSharpFromOriginal N Qe p) (fun _=>1)
          (fun n=>c30rNativeHeight H (f'' n) p) 1 (c30rModelCenter H p) (ball (c30rModelCenter H p) r) n₁)
        rw [hf'']
        exact h)
  refine ⟨fun n=>k n+n₀,w,σ,(fun a b ab=>Nat.add_lt_add_right (mono ab) n₀),ws,w0,σs,?_,nn rfl⟩
  intro p
  obtain ⟨p₁,p₂,conv,eq⟩:=σread p
  change Tendsto (fun n=>f'' (k n) p) atTop (𝓝 (w p)) at conv
  rw [hf''] at conv
  exact ⟨p₁,p₂,conv,eq⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_original_old_graph_is_the_single_global_maximal_limit_of_its_actual_native_cut_sequence_once_its_true_fixed_rims_are_paid
