import C30RTod5OneRealCausalCoreAndItsActualOuterBridgeAssembleAllTwoWayPathsOfTheSameClosedSharpFilling
import C30RTod5TheSameCompactPhysicalEndBandGivesItsEntireTwoWayNativeCommunicationBeforeAnySharpGraph
import C30RTod5TheSameTwoWaySharpPathsAtOneActuallySolveTheOldADMShiftAndProduceTheSeedOfThatExactPositiveFillingR3

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap MeasureTheory TopologicalSpace
open Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford Tod3.SwitchedFlux
open scoped Topology Manifold ContDiff BigOperators BoundedContinuousFunction
noncomputable section
set_option autoImplicit false

variable {B I J Lab:Type*}[TopologicalSpace B][T2Space B]{d:B→ℝ}[Fintype Lab]
variable {Y V:Lab→Type*}[∀i,TopologicalSpace (Y i)][∀i,NormedAddCommGroup (V i)]
  [∀i,NormedSpace ℝ (V i)][∀i,ChartedSpace (V i) (Y i)]
  [∀i,IsManifold (𝓘(ℝ,V i)) ∞ (Y i)][∀i,CompactSpace (Y i)][∀i,Nonempty (Y i)]
local notation "X" => (ActualFillingDouble d)

set_option maxHeartbeats 0 in
/-- Once the actual retained core and the genuine signed bands of one
physical filling have their true angles, signs and native chart, that
same F pays both complete timed directions at all parameters and owns
the genuine normalized seed at one. A second path or maximal graph
at the seed parameter is not part of the hypotheses. -/
theorem c30rTod5_the_actual_two_retained_cores_and_all_true_signed_band_directions_give_the_full_path_book_and_the_same_old_maximal_seed
    (C:ActualPhysicalDoubleChartCover d I SpaceModel)(δ:ℝ)(d1:δ≤1)
    (Z:ActualSignedGenuineSharpPhysicalPieces (J:=J) C (Icc δ (1:ℝ)))
    (xc:CompactSpace X)(xt:T2Space X)(xs:SecondCountableTopology X)(xn:ConnectedSpace X):
    let _ : ChartedSpace SpaceModel X:=C.sameChartedSpace d
    ∀(A:ActualSpatialMetricAtlas X)(F:C30RTod5ActualSameFillingSharpFamily A)
    (N:∀s:Icc δ (1:ℝ),C30RTod5PhysicalFutureAffineColumn A F s.val)
    (j:X→I)(Jp:∀x,x∈(C.chart (j x)).source)(cj:∀x,A.chart x=C.chart (j x))
    (same:∀s∈Icc δ (1:ℝ),∀p y,F.G s p y=Z.actualTensor s (j p) y)
    (lor:∀s∈Icc δ (1:ℝ),∀p y,y∈(A.chart p).target→∃L:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀u v,actualFillingPair4 (F.G s p y) u v=graphMinkowskiPair (L u) (L v))
    (time:∀p y,y∈(A.chart p).target→((F.G 1 p y)⁻¹) 0 0<0)
    (D:ActualFillingNativeADMAtlas A)
    (one:∀p y,D.metricAt 1 p (actualFillingNativeADMRead p y)=F.G 1 p y)
    (dt:∀μ p y,y∈(A.chart p).target→((D.metricAt μ p (actualFillingNativeADMRead p y))⁻¹) 0 0<0)
    (cross:∀p y,y∈(A.chart p).target→∀i:Ix3,((D.metricAt 0 p (actualFillingNativeADMRead p y))⁻¹) i.succ 0=0)
    (frames:∀μ p y,y∈(A.chart p).target→∃L:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀u v,actualFillingPair4 (D.metricAt μ p (actualFillingNativeADMRead p y)) u v=graphMinkowskiPair (L u) (L v))
    (p₀ p₁:X)(K₀ K₁:Set X)(t₀:ℝ)
    (wait:∀s:Icc δ (1:ℝ),let G:=(F.nativeSharp s.val).metricAt 0 p₀
      let y:=A.chart p₀ p₀
      let z:=actualFillingNativeADMRead p₀ y
      let v:=actualAxisRepack.symm ((1:ℝ),(0:SpaceModel))
      let w:=actualAxisRepack.symm ((1:ℝ),(N s).v p₀ y)
      chartB G z v v<0 ∧ chartB G z v w<0)
    (core0:∀s:Icc δ (1:ℝ),∀x∈K₀,
      C30RTod5TrueSharpFilledTimelikeChain A F s.val (N s) (-t₀,p₀) (0,x) ∧
      C30RTod5TrueSharpFilledTimelikeChain A F s.val (N s) (0,x) (t₀,p₀))
    (core1:∀s:Icc δ (1:ℝ),∀x∈K₁,
      C30RTod5TrueSharpFilledTimelikeChain A F s.val (N s) (-t₀,p₁) (0,x) ∧
      C30RTod5TrueSharpFilledTimelikeChain A F s.val (N s) (0,x) (t₀,p₁))
    (P:∀i,StationaryFlow (Y i))
    (PS:∀i,ContMDiff (RModel.prod (𝓘(ℝ,V i))) (𝓘(ℝ,V i)) ∞ (fun z:ℝ×Y i=>(P i).eval z.1 z.2))
    (g:∀i,ℝ×Y i→X)(O:∀i,Opens (ℝ×Y i))
    (room:∀i,∀r (y:Y i),r∈Icc (0:ℝ) 1→(r,y)∈O i)
    (smooth:∀i,ContMDiffOn (RModel.prod (𝓘(ℝ,V i))) CutModel ∞ (g i) (O i))
    (m:Lab→ℝ→ℝ)(ms:∀i,ContDiff ℝ ∞ (m i))
    (front:∀i y,g i (0,y)∈K₀∪K₁)
    (every:∀x,x∈K₀∪K₁∨∃(i:Lab)(r:ℝ)(y:Y i),r∈Icc (0:ℝ) 1∧g i (r,y)=x)
    (Tend:∀s∈Icc δ (1:ℝ),∀i (q:ℝ×Y i),q.1∈Icc (0:ℝ) 1→
       (((Z.actualTensor s (j (g i q)) (C.chart (j (g i q)) (g i q)))⁻¹) 0 0<0))
    (velocity:∀s∈Icc δ (1:ℝ),∀i (q:ℝ×Y i),q.1∈Icc (0:ℝ) 1→
      let Y₀:V i:=mfderiv RModel (𝓘(ℝ,V i)) (fun t:ℝ=>(P i).eval t q.2) 0 (1:ℝ)
      let w:SpaceModel:=(-m i q.1) • mfderiv (RModel.prod (𝓘(ℝ,V i))) CutModel (g i) q (0,Y₀)
      ∃k,g i q∈(C.chart k).source∧
        let v:=actualAxisRepack.symm (1,(mfderiv CutModel 𝓘(ℝ,SpaceModel) (C.chart k) (g i q)) w)
        actualFillingPair4 (Z.actualTensor s k (C.chart k (g i q))) v v<0)
    (i₀:Lab)(y₀:Y i₀)(rot:∀t,(P i₀).eval t y₀=y₀)
    (a₀:g i₀ (0,y₀)=p₀)(a₁:g i₀ (1,y₀)=p₁),
    ∃ (B₀:ℝ)(u:X→ᵇℝ),C30RTod5ActualNormalizedSharpZero F p₀ 1 u ∧
      (∀μ∈Icc (0:ℝ) 1,C30RLead14SmoothActualFilledMaximalHeight A D p₀ μ) ∧
      ∀s:Icc δ (1:ℝ),∀x,
        C30RTod5TrueSharpFilledTimelikeChain A F s.val (N s) (-B₀,p₀) (0,x) ∧
        C30RTod5TrueSharpFilledTimelikeChain A F s.val (N s) (0,x) (B₀,p₀):=by
  intro cs A F N j Jp cj same lor time D one dt cross frames p₀ p₁ t₁ t₂ t₀ wait core0 core1
    P PS g O room smooth m ms front every Tend velocity i₀ y₀ rot a₀ a₁
  letI:ChartedSpace SpaceModel X:=cs
  letI:IsManifold CutModel ∞ X:=C.sameDoubleIsManifold d
  letI:CompactSpace X:=xc
  letI:T2Space X:=xt
  letI:SecondCountableTopology X:=xs
  letI:ConnectedSpace X:=xn
  letI:PseudoMetricSpace X:=TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  letI:MeasurableSpace X:=borel X
  letI:BorelSpace X:=⟨rfl⟩
  letI:Nonempty X:=⟨p₀⟩
  letI:IsLocallyFiniteMeasure A.volume:=A.volume_locallyFinite
  letI:IsFiniteMeasure A.volume:=⟨isCompact_univ.measure_lt_top⟩
  have chart (p:X):A.chart p∈IsManifold.maximalAtlas CutModel ∞ X:=by
    rw [cj p]
    exact IsManifold.subset_maximalAtlas (I:=CutModel) (n:=∞) ⟨j p,rfl⟩
  have he(p:X):ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target:=
    contMDiffOn_symm_of_mem_maximalAtlas (chart p)
  have hq(p:X):ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A.chart p) (A.chart p).source:=
    contMDiffOn_of_mem_maximalAtlas (chart p)
  have oneMem:(1:ℝ)∈Icc δ 1:=⟨d1,le_rfl⟩
  let N₀:=N ⟨1,oneMem⟩
  have lines (i:Lab):∃k>0,∀s:Icc δ (1:ℝ),∀(y:Y i)(a b:ℝ),a∈Icc (0:ℝ) 1→b∈Icc (0:ℝ) 1→
     (∃u v:Y i,C30RTod5TrueSharpFilledTimelikeChain A F s.val (N s) (-k,g i (a,u)) (0,g i (b,y))∧
         C30RTod5TrueSharpFilledTimelikeChain A F s.val (N s) (0,g i (b,y)) (k,g i (a,v))) ∧
     ((∀t,(P i).eval t y=y)→C30RTod5TrueSharpFilledTimelikeChain A F s.val (N s) (0,g i (a,y)) (k,g i (b,y))∧
                              C30RTod5TrueSharpFilledTimelikeChain A F s.val (N s) (0,g i (b,y)) (k,g i (a,y))):=by
    obtain ⟨k,kp,all⟩:=
      c30rTod5_the_same_compact_physical_end_book_has_its_full_two_way_native_path_for_every_parameter_and_the_actual_unrotated_outer_crossing
        C Z isCompact_Icc ⟨1,oneMem⟩ A F j cj same lor (P i) (PS i) (g i) (O i) (room i) (smooth i)
        (m i) (ms i) (by
          intro s hs q r
          rw [same s hs,cj]
          exact Tend s hs i q r) hq (by
           intro s hs q r
           obtain ⟨k,K,paid⟩:=velocity s hs i q r
           let Y₀:V i:=mfderiv RModel (𝓘(ℝ,V i)) (fun t:ℝ=>(P i).eval t q.2) 0 (1:ℝ)
           let w:SpaceModel:=(-m i q.1) • mfderiv (RModel.prod (𝓘(ℝ,V i))) CutModel (g i) q (0,Y₀)
           let u:ℝ×SpaceModel:=(1,w)
           change c30rTod5ActualSharpSignedPathPair C Z s (g i q) u u<0
           exact (c30rTod5_the_intrinsic_sharp_path_pair_reads_any_actual_material_chart C Z s hs
             (g i q) k K u u).trans_lt paid)
    exact ⟨k,kp,fun s=>all s.val s.property (N s)⟩
  choose k kp pay using lines
  have around(s:Icc δ (1:ℝ)):
      C30RTod5TrueSharpFilledTimelikeChain A F s.val (N s) (0,p₀) (k i₀,p₁) ∧
      C30RTod5TrueSharpFilledTimelikeChain A F s.val (N s) (0,p₁) (k i₀,p₀):=by
    have V:=(pay i₀ s y₀ 0 1 ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩).2 rot
    rwa [a₀,a₁] at V
  obtain ⟨B₀,trav⟩:=c30rTod5_one_fixed_cofinal_filling_uses_its_same_original_two_core_copies_and_all_real_band_paths_to_pay_one_common_sharp_height_clock
    A F δ N p₀ p₁ t₁ t₂ t₀ wait core0 core1 g every front k kp
    (fun s i y r hr=>(pay i s y 0 r ⟨le_rfl,zero_le_one⟩ hr).1) i₀ around
  have D1(p:X)(y:SpaceModel)(_ :y∈(A.chart p).target):
      D.metricAt 1 p (actualFillingNativeADMRead p y)=Z.actualTensor 1 (j p) y:=
    (one p y).trans (same 1 oneMem p y)
  have read:=c30rTod5_the_same_actual_filled_ADM_pair_uses_each_prescribed_physical_room_and_its_true_tangent_columns
    C Z 1 oneMem A D j cj he hq (frames 0) (dt 0) cross D1
  have transfer (p x:X)(xp:x∈(A.chart p).source)(u v:ℝ×SpaceModel):
      let J:=mfderiv CutModel 𝓘(ℝ,SpaceModel) (A.chart p) x
      let a:=c30rTod5ActualIntrinsicOldADMLapse A D x
      let h:=c30rTod5ActualIntrinsicOldADMSpatialMetric A D x
      let z:=c30rTod5ActualIntrinsicOldADMShift A D x
      filledADMShiftPair a h z 1 u v=chartB ((F.nativeSharp 1).metricAt 0 p)
       (actualFillingNativeADMRead p (A.chart p x)) (actualAxisRepack.symm (u.1,J u.2))
       (actualAxisRepack.symm (v.1,J v.2)):=by
    intro J a h z
    let y:=A.chart p x
    let G:=(F.nativeSharp 1).metricAt 0 p
    let q:=actualFillingNativeADMRead p y
    have M:G q=Z.actualTensor 1 (j p) y:=
      (F.nativeSharpReadsAllOriginalMetricSlots 1 0 p y).trans (same 1 oneMem p y)
    have sy:(G q).transpose=G q:=by
      have M₀:G q=F.G 1 p y := F.nativeSharpReadsAllOriginalMetricSlots 1 0 p y
      exact (congrArg Matrix.transpose M₀).trans ((F.symmetric 1 p y ((A.chart p).map_source xp)).trans M₀.symm)
    change filledADMShiftPair a h z 1 u v=chartB G q _ _
    rw [←c30rLead14_same_old_metric_pair_as_its_true_bilinear_operator G q _ _ sy,M]
    have result:=read (j p) x (show x∈(C.chart (j p)).source from cj p ▸ xp) u v
    dsimp only [J,y]
    rw [cj p]
    exact result
  obtain ⟨branch,u,seed⟩:=c30rTod5_the_same_true_sharp_paths_at_one_produce_its_actual_old_maximal_height_and_the_identical_seed_for_the_positive_ERnst_family
    A F N₀ he hq time (lor 1 oneMem) D one dt cross frames transfer p₀ B₀ (wait ⟨1,oneMem⟩).1 (trav ⟨1,oneMem⟩)
  exact ⟨B₀,u,seed,branch,trav⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_two_retained_cores_and_all_true_signed_band_directions_give_the_full_path_book_and_the_same_old_maximal_seed
