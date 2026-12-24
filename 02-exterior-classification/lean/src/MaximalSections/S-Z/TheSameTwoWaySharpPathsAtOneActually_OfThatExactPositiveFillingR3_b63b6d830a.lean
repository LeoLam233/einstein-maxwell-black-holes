import C30RTod5TheActualSharpTimeOnePathPiecesAreTheSameIntrinsicOldADMPathsOnTheirTemporalEndpointR4
import C30RTod5OneActualCausalSharpFillingAtOneProducesItsOwnOriginalMaximalGraphAndItsIdenticalSharpSeed

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap MeasureTheory
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci Tod3.SpinWeak Tod3.SwitchedFlux
open scoped Topology ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false

variable {B:Type*}[PseudoMetricSpace B][ChartedSpace SpaceModel B][T2Space B]
  [MeasurableSpace B][BorelSpace B][Nonempty B][SecondCountableTopology B]
  [CompactSpace B][PreconnectedSpace B][IsManifold CutModel ∞ B]

set_option maxHeartbeats 0 in
/-- The measured two-direction paths through the actual filled metric
at parameter one supply its own auxiliary ADM shift continuation.
The resulting smooth solution is retained as the seed of this same F.
The curves, spatial atlas, and old/positive equality are never chosen
a second time. -/
theorem c30rTod5_the_same_true_sharp_paths_at_one_produce_its_actual_old_maximal_height_and_the_identical_seed_for_the_positive_ERnst_family
    (A:ActualSpatialMetricAtlas B)[IsFiniteMeasure A.volume](F:C30RTod5ActualSameFillingSharpFamily A)
    (Q:C30RTod5PhysicalFutureAffineColumn A F 1)
    (he:∀p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (hq:∀p,ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A.chart p) (A.chart p).source)
    (time:∀p y,y∈(A.chart p).target→((F.G 1 p y)⁻¹) 0 0<0)
    (lor:∀p y,y∈(A.chart p).target→∃J:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀u v,actualFillingPair4 (F.G 1 p y) u v=graphMinkowskiPair (J u) (J v))
    (D:ActualFillingNativeADMAtlas A)
    (one:∀p y,D.metricAt 1 p (actualFillingNativeADMRead p y)=F.G 1 p y)
    (dt:∀μ p y,y∈(A.chart p).target→((D.metricAt μ p (actualFillingNativeADMRead p y))⁻¹) 0 0<0)
    (cross:∀p y,y∈(A.chart p).target→∀i:Ix3,((D.metricAt 0 p (actualFillingNativeADMRead p y))⁻¹) i.succ 0=0)
    (frames:∀μ p y,y∈(A.chart p).target→∃J:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀u v,actualFillingPair4 (D.metricAt μ p (actualFillingNativeADMRead p y)) u v=graphMinkowskiPair (J u) (J v))
    (physical:∀p x,x∈(A.chart p).source→∀U V:ℝ×SpaceModel,
      let J:=mfderiv CutModel 𝓘(ℝ,SpaceModel) (A.chart p) x
      let a:=c30rTod5ActualIntrinsicOldADMLapse A D x
      let h:=c30rTod5ActualIntrinsicOldADMSpatialMetric A D x
      let Z:=c30rTod5ActualIntrinsicOldADMShift A D x
      filledADMShiftPair a h Z 1 U V=chartB ((F.nativeSharp 1).metricAt 0 p)
        (actualFillingNativeADMRead p (A.chart p x))
        (actualAxisRepack.symm (U.1,J U.2)) (actualAxisRepack.symm (V.1,J V.2)))
    (p:B)(T:ℝ)
    (wait:let G:=(F.nativeSharp 1).metricAt 0 p
      let z:=actualFillingNativeADMRead p (A.chart p p)
      let v:=actualAxisRepack.symm ((1:ℝ),(0:SpaceModel))
      chartB G z v v<0)
    (travel:∀x,C30RTod5TrueSharpFilledTimelikeChain A F 1 Q (-T,p) (0,x) ∧
      C30RTod5TrueSharpFilledTimelikeChain A F 1 Q (0,x) (T,p)):
    (∀ s∈Icc (0:ℝ) 1,C30RLead14SmoothActualFilledMaximalHeight A D p s) ∧
    ∃u:B→ᵇℝ,C30RTod5ActualNormalizedSharpZero F p 1 u:=by
  let α:=c30rTod5ActualIntrinsicOldADMLapse A D
  let h:=c30rTod5ActualIntrinsicOldADMSpatialMetric A D
  let Z:=c30rTod5ActualIntrinsicOldADMShift A D
  let S:=actualFillingOriginalSplitPiece α h Z 1
  have read{a b:ℝ×B}(P:C30RTod5TrueSharpFilledTimelikeChain A F 1 Q a b):
      a=b ∨ Relation.TransGen S a b:=by
    induction P with
    | refl => exact Or.inl rfl
    | tail _ path ih =>
        obtain ⟨path⟩:=path
        have step:=c30rTod5_the_same_native_sharp_path_at_one_is_its_actual_intrinsic_old_ADM_path_with_no_readjustment_of_its_curve
          A F Q D he hq time lor physical path
        refine Or.inr ?_
        rcases ih with e|J
        · rw [e];exact Relation.TransGen.single step
        · exact J.tail step
  have neg:filledADMShiftPair (α p) (h p) (Z p) 1 (1,0) (1,0)<0:=by
    have H:=physical p p (A.memSource p) (1,0) (1,0)
    let J:=mfderiv CutModel 𝓘(ℝ,SpaceModel) (A.chart p) p
    change filledADMShiftPair (α p) (h p) (Z p) 1 (1,0) (1,0)=
      chartB ((F.nativeSharp 1).metricAt 0 p) (actualFillingNativeADMRead p (A.chart p p))
        (actualAxisRepack.symm (1,J 0)) (actualAxisRepack.symm (1,J 0)) at H
    rw [map_zero] at H
    exact H.trans_lt wait
  let a:= -T-1
  let b:= T+1
  have pad₁:=c30rLead14_actual_timelike_reference_orbit_supplies_waiting α h Z p a (-T) (by dsimp [a];linarith) neg
  have pad₂:=c30rLead14_actual_timelike_reference_orbit_supplies_waiting α h Z p T b (by dsimp [b];linarith) neg
  have paid(x:B):Relation.TransGen S (a,p) (0,x)∧Relation.TransGen S (0,x) (b,p):=by
    constructor
    · rcases read (travel x).1 with E|P
      · rw [←E];exact Relation.TransGen.single pad₁
      · exact (Relation.TransGen.single pad₁).trans P
    · rcases read (travel x).2 with E|P
      · rw [E];exact Relation.TransGen.single pad₂
      · exact P.tail pad₂
  obtain ⟨ap,hp,_⟩:=c30rTod5_the_same_true_filling_produces_its_actual_intrinsic_ADM_path_fields_and_exact_graph_pair
    A D he hq (frames 0) (dt 0) cross
  have H(x:B)(v:SpaceModel):0≤h x v v:=by
    by_cases eq:v=0
    · rw [eq,map_zero] <;> exact le_rfl
    · exact (hp x v eq).le
  obtain ⟨k,kp,shift⟩:=c30rTod5_the_same_filled_ADM_pair_pays_its_one_finite_intrinsic_shift_size_for_the_actual_path_bound
    A D he hq frames (dt 0) cross
  let M:=4*(1+k)*(|a|+|b|)
  have M0:0≤M:=by dsimp only [M];positivity
  have sol:=c30rTod5_the_actual_old_temporal_filling_closes_its_full_smooth_shift_continuation_with_only_its_true_causal_height_price
    A D he hq frames (dt 0) cross p M M0 (by
      intro s hs u us at₀ hp _ x
      exact actualFilling_the_true_split_path_clock_bounds_every_same_normalized_spacelike_graph_of_the_whole_shift_homotopy
        α h Z k kp ap H shift p a b paid s hs u (us.of_le (by simp)) at₀
        (c30rTod5_the_same_filled_graph_conormal_increases_on_its_actual_intrinsic_ADM_path_velocities
          A D he hq frames dt cross s u us hp) x)
  obtain ⟨u,us,u₀,P,R⟩:=sol 1 ⟨zero_le_one,le_rfl⟩
  exact ⟨sol,u,c30rTod5_the_actual_original_height_at_full_old_shift_is_the_same_sharp_seed_at_one_on_the_same_filling
    A D F p u he us u₀ P R (fun p y _=>(one p y).symm)⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_true_sharp_paths_at_one_produce_its_actual_old_maximal_height_and_the_identical_seed_for_the_positive_ERnst_family
