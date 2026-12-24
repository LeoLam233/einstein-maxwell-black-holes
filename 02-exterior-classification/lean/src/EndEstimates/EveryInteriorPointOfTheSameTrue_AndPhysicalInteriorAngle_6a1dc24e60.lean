import C30RTod6EachActualMovingFilledMaximalGraphOrientsItsOwnOriginalReferenceClockOnEveryPhysicalFutureLiftAtEveryTimeInTheUnchangedRoom
import C30RTod6TheActualRimBoundsAndSinglePhysicalReferenceOnOneEnlargedOriginalCompactGiveEveryMovingGraphItsUniformAngleWhileTheFillingManifoldsChange
import C30RSeatSpin.OriginalPhysicalTheSameMeasuredCofinalCoreAndItsOneLateClockProduceTheOriginalLocalBadHeightCompactnessRoomR2
import C30RSeatSpin.OriginalPhysicalTheSameRetainedSourceHasItsOwnTrueFutureAffineColumnThroughoutTheClosedSharpFamilyR4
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

def c30rTod6OriginalUnchangedOrbitOpenChart (p:C30RBase H):OpenPartialHomeomorph (C30RBase H) SpaceModel where
  toPartialEquiv := extChartAt CutModel p
  open_source := isOpen_extChartAt_source p
  open_target := isOpen_extChartAt_target p
  continuousOn_toFun := continuousOn_extChartAt (I:=CutModel) p
  continuousOn_invFun := continuousOn_extChartAt_symm (I:=CutModel) p

/-- At a prescribed interior orbit rather than the center chosen by a finite
cover, use the real cofinal root as the fixed clock. Its coorientation, its
smoothness, the open comparison room for the physical PDE at parameter zero,
the height/field reads and both unchanged-page identifications are produced
together for the local-to-global uncut limit. -/
theorem c30rTod6_the_same_moving_filling_interior_angle_and_a_centered_physical_pressure_supply_the_whole_actual_original_local_compactness_room_and_all_of_its_retained_page_reads
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
    (T:M→ℝ)(smooth:ContMDiffOn STModel RModel ∞ T H.outside)
    (readT:∀q:H.actualOutsideOpen,N.product.symm q=(T q.val,H.actualOrbitProjection q))
    (future:∀q∈H.outside,∀v:TVec q,FutureCausal H.g H.timeDirection q v→
      0<actualStationaryRealTangent (mfderiv STModel RModel T q v))
    (raw:∀x∈H.outside,c30rOriginalF H x<1)
    (B:ℕ→Type*)[∀n,TopologicalSpace (B n)][∀n,T2Space (B n)][∀n,PreconnectedSpace (B n)][∀n,Nonempty (B n)]
    [∀n,ChartedSpace SpaceModel (B n)][∀n,IsManifold CutModel ∞ (B n)]
    (A:∀n,ActualSpatialMetricAtlas (B n))(F:∀n,C30RTod5ActualSameFillingSharpFamily (A n))
    (P:∀n,OpenPartialHomeomorph (C30RBase H) (B n))(d s:ℕ→ℝ)(j:ℕ)(dp:0≤d j)(sp:∀n,s n∈Icc (d n) 1)
    (C:∀r:ℝ,r∈Icc (d j) 1→C30RTod5PhysicalFutureAffineColumn (A j) (F j) r)
    (flow:∀(k:B j)(y:SpaceModel),y∈((A j).chart k).target→∃W:ℝ→SpaceModel,
        ContinuousOn W (Icc (d j) 1) ∧ (∀r (R:r∈Icc (d j) 1),(C r R).v k y=W r) ∧
        W 1=c30rTod5ActualUnitTimeSpatialColumn ((F j).G 1 k y) ∧ ∀i l,ContinuousOn (fun r=>(F j).G r k y i l) (Icc (d j) 1))
    (lor:∀r∈Icc (d j) 1,∀p y,y∈((A j).chart p).target→∃J:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀a b,actualFillingPair4 ((F j).G r p y) a b=graphMinkowskiPair (J a) (J b))
    (seed:∃k:B j,let y:=(A j).chart k k;let G:=((F j).nativeSharp (s j)).metricAt 0 k
      let z:=actualFillingNativeADMRead k y;let W:=actualAxisRepack.symm ((1:ℝ),(C (s j) (sp j)).v k y)
      chartB G z (eAxis 0) (eAxis 0)<0 ∧ chartB G z W (eAxis 0)<0)
    (u:∀n,B n→ℝ)(us:∀n k,ContDiffOn ℝ ∞ (u n∘((A n).chart k).symm) ((A n).chart k).target)
    (pos:((F j).nativeSharp (s j)).pressureAdmissible 0 (u j))
    (K O:Set (C30RBase H))(oo:IsOpen O)(ko:K⊆O)(p:C30RBase H)(pin:p∈interior K)
    (L c m:ℝ)(mp:1≤m)(heights:∀n q,q∈K→|u n (P n q)|≤L)
    (read:∀n q,q∈O→q∈(extChartAt CutModel p).source→
        P n q∈((A n).chart (P n p)).source ∧ (A n).chart (P n p) (P n q)=(extChartAt CutModel p) q ∧
        ∀r∈Icc (d n) 1,∀t:ℝ,(F n).G r (P n p) ((extChartAt CutModel p) q)=
          c30rGSharpFromOriginal N Q p r (actualAxisRepack.symm (t,(extChartAt CutModel p) q))):
    let e:=c30rTod6OriginalUnchangedOrbitOpenChart p
    let h:=fun n=>c30rNativeHeight H (fun x=>u n (P n x)) p
    let G:=fun r=>c30rGSharpFromOriginal N Q p r
    let θ:=c30rTod5TrueComparisonClock (h j) c
    let x:=c30rModelCenter H p
    0<graphActualClockSquare (G 0) θ (actualAxisRepack.symm (0,x)) →
    (∀ᶠn in atTop,∀q∈K,q∈e.source→c30rTod6MovingOriginalGraphAndFixedClockAngle e (G (s n))
       (fun x=>u n (P n x)) (fun x=>u j (P j x)) q c∈Icc 1 m) →
    ∃(V:Set SpaceModel)(i:ℕ),IsOpen V ∧ V⊆(extChartAt CutModel p).target ∧
      (∀y∈V,∀v:SpaceModel→ℝ,c30rOriginalF H (c30rLocalGraphInSpacetime N p v y)<1) ∧
      (∀n≥i,∀y∈V,h n y∈Icc (-L) L) ∧
      (∀n≥i,V⊆((A n).chart (P n p)).target) ∧
      (∀n≥i,EqOn (h n) (u n∘((A n).chart (P n p)).symm) V) ∧
      (∀n≥i,∀a y,y∈V→G (s n) (actualAxisRepack.symm (a,y))=
        ((F n).nativeSharp (s n)).metricAt 0 (P n p) (actualAxisRepack.symm (a,y))) ∧
      Nonempty (C30RTod5SharpCoreComparisonOrbitRoom G s h 0 x V i):=by
  classical
  intro e h G θ x pressure angles
  let V:=e.target∩e.symm ⁻¹' interior K
  have Vo:IsOpen V:=e.continuousOn_symm.isOpen_inter_preimage e.open_target isOpen_interior
  have ep:p∈e.source:=mem_extChartAt_source _
  have xV:x∈V:=⟨e.map_source ep,by change e.symm (e p)∈interior K;rw [e.left_inv ep];exact pin⟩
  have rr(n:ℕ)(y:SpaceModel)(hy:y∈V):
       P n (e.symm y)∈((A n).chart (P n p)).source ∧
       (A n).chart (P n p) (P n (e.symm y))=y ∧ ∀r∈Icc (d n) 1,∀t:ℝ,
       (F n).G r (P n p) y=G r (actualAxisRepack.symm (t,y)):=by
    have a:=read n (e.symm y) (ko (interior_subset hy.2)) (e.map_target hy.1)
    change _ ∧ _=e (e.symm y) ∧ ∀r∈Icc (d n) 1,∀t:ℝ,(F n).G r (P n p) (e (e.symm y))=G r (actualAxisRepack.symm (t,e (e.symm y))) at a
    rwa [e.right_inv hy.1] at a
  have vj(n:ℕ):V⊆((A n).chart (P n p)).target:=by
    intro y hy
    rw [←(rr n y hy).2.1]
    exact ((A n).chart (P n p)).map_source (rr n y hy).1
  have matchH(n:ℕ):EqOn (h n) (u n∘((A n).chart (P n p)).symm) V:=by
    intro y hy
    let k:=(A n).chart (P n p)
    have r:=rr n y hy
    have b : k.symm y=P n (e.symm y):=(congrArg k.symm r.2.1.symm).trans (k.left_inv r.1)
    exact congrArg (u n) b.symm
  have small(n:ℕ)(y:SpaceModel)(hy:y∈V):h n y∈Icc (-L) L:=abs_le.mp (heights n (e.symm y) (interior_subset hy.2))
  have Gsame(n:ℕ)(a:ℝ)(y:SpaceModel)(hV:y∈V):
       G (s n) (actualAxisRepack.symm (a,y))=((F n).nativeSharp (s n)).metricAt 0 (P n p) (actualAxisRepack.symm (a,y)):=by
    have d₀:((F n).nativeSharp (s n)).metricAt 0 (P n p) (actualAxisRepack.symm (a,y))=
       ((F n).nativeSharp (s n)).metricAt 0 (P n p) (actualFillingNativeADMRead (P n p) y):=by
      simp only [ActualFillingNativeADMAtlas.metricAt,actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply]
    exact (((rr n y hV).2.2 _ (sp n) a).symm.trans ((F n).nativeSharpReadsAllOriginalMetricSlots _ 0 (P n p) y).symm).trans d₀.symm
  obtain ⟨i,ia⟩:=Filter.eventually_atTop.mp angles
  refine ⟨V,i,Vo,(fun _ hy=>hy.1),?_,(fun n _=>small n),(fun n _=>vj n),(fun n _=>matchH n),(fun n _=>Gsame n),?_⟩
  · intro y hy v
    apply raw
    unfold c30rLocalGraphInSpacetime c30rSourceRoom
    exact (N.product _).property
  let z:=actualAxisRepack.symm ((0:ℝ),x)
  have inside:c30rInsideSource H p z:=c30rBaseOrigin_inside H p
  have low:c30rOriginalF H (c30rSourceRoom N p z)<1:=by
    apply raw
    unfold c30rSourceRoom
    exact (N.product _).property
  have tR(a:ℝ)(q:C30RBase H):T (N.product (a,q)).val=a:=by
    have a':=congrArg Prod.fst (readT (N.product (a,q)));rw [N.product.symm_apply_apply] at a';exact a'.symm
  obtain ⟨v,b,bp,physical,tim⟩:=c30rTod2_each_retained_original_stationary_room_has_its_true_future_affine_column_from_the_matched_clock_for_the_entire_closed_sharp_family
    N Q T smooth tR (fun q w h'=>future q.val q.property w h') p z inside low
  obtain ⟨W,wc,wread,one,joint⟩:=flow (P j p) x (vj j xV)
  let X:=actualAxisRepack.symm ((1:ℝ),v)
  have signN:=c30rTod6_a_genuine_solved_positive_root_in_its_own_filled_metric_reads_every_true_original_future_direction_positively_at_every_time_on_the_retained_chart
     N Q T smooth readT future raw (A j) (F j) (d j) (s j) dp (sp j) C p (P j p) x (vj j xV) W wc wread one joint lor
     (u j) (fun k=>(us j k).of_le (by simp)) pos seed 0 inside (fun r hr=>(rr j x xV).2.2 r hr 0) c X b bp physical
  let U:Set SpaceTimeModel:=(fun z:SpaceTimeModel=>(actualAxisRepack z).2) ⁻¹' V
  have Uo:IsOpen U:=Vo.preimage (continuous_snd.comp actualAxisRepack.continuous)
  have zU:z∈U:=by change (actualAxisRepack (actualAxisRepack.symm ((0:ℝ),x))).2∈V;rwa [ContinuousLinearEquiv.apply_symm_apply]
  have sameθ:θ=ᶠ[𝓝 z] c30rTod5TrueComparisonClock (u j∘((A j).chart (P j p)).symm) c:=by
    filter_upwards [Uo.mem_nhds zU] with a ha
    change axisRead 0 a-h j (actualAxisRepack a).2+c=axisRead 0 a-(u j∘((A j).chart (P j p)).symm) (actualAxisRepack a).2+c
    rw [matchH j ha]
  have sign:0<fderiv ℝ θ z X:=by rwa [sameθ.fderiv_eq]
  refine c30rTod2_one_true_cofinal_core_clock_and_its_actual_measured_moving_angles_pay_the_local_original_compactness_room_without_a_separate_ambient_frame
    N Q p s (fun n q=>u n (P n q)) 0 ⟨le_rfl,zero_le_one⟩ low V V Vo Subset.rfl i (h j)
      (((us j (P j p)).mono (vj j)).congr (matchH j)) c (-L) L m (zero_le_one.trans mp) v
      xV pressure (tim 0 ⟨le_rfl,zero_le_one⟩) sign (fun n _=>small n) ?_
  intro n ni y hy
  have ang:=ia n ni (e.symm y) (interior_subset hy.2) (e.map_target hy.1)
  unfold c30rTod6MovingOriginalGraphAndFixedClockAngle at ang
  rw [e.right_inv hy.1] at ang
  exact ang
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_same_moving_filling_interior_angle_and_a_centered_physical_pressure_supply_the_whole_actual_original_local_compactness_room_and_all_of_its_retained_page_reads
