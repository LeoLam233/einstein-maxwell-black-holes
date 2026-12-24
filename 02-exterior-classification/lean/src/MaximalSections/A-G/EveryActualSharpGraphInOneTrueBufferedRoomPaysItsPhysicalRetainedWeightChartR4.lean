import C30RTod5ARealLocalObserverPaysTheExactFiniteMaximalGraphInTheUnchangedSharpMetricR2
import C30RTod5TheMeasuredPhysicalAngleInEachBufferedRegionPaysTheSameNativeObserverRoomsR4
import C30RTod5NativeStationaryWeightedRoomR4

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SwitchedFlux
open scoped Topology ContDiff Manifold BoundedContinuousFunction
noncomputable section

/-- On the unchanged room of a real sharp graph, a fixed physical
comparison clock and its ambient reserve determine the actual local
weighted angle chart. Its maximality, positive graph metric, normal
and angle are all read from the same registered smooth filled zero,
not assumed as independent geometric data. -/
theorem c30rTod5_the_same_filled_sharp_graph_and_its_actual_buffered_comparison_clock_produce_its_own_retained_weight_chart
    {B : Type*} [TopologicalSpace B] [T2Space B] [CompactSpace B]
    [ChartedSpace SpaceModel B] [IsManifold CutModel ∞ B]
    (A : ActualSpatialMetricAtlas B) (F : C30RTod5ActualSameFillingSharpFamily A)
    (s : ℝ) (u : B→ᵇℝ) (w : B→ℝ)
    (UC : ∀ q,ContDiffOn ℝ ∞ (u∘(A.chart q).symm) (A.chart q).target)
    (WC : ∀ q,ContDiffOn ℝ ∞ (w∘(A.chart q).symm) (A.chart q).target)
    (P : (F.nativeSharp s).pressureAdmissible 0 u)
    (Z : actualFillingCompactADMPhysicalResidual A (F.nativeSharp s) 0 u=0)
    (p : B) (x : SpaceModel) (O : Set SpaceModel) (Oo : IsOpen O) (X : x∈O)
    (OT : O⊆(A.chart p).target)
    (Lor : ∀ y∈O,∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,actualFillingPair4 (F.G s p y) a b=graphMinkowskiPair (J a) (J b))
    (c a b C L : ℝ) :
    let G := (F.nativeSharp s).metricAt 0 p
    let θ := c30rTod5TrueComparisonClock (w∘(A.chart p).symm) c
    let h := (u:B→ℝ)∘(A.chart p).symm
    let j := actualGraphTiltedRepackImmersion h
    let v := fun q=>((F.nativeSharp s).registerSameHeight 0 u (fun j=>(UC j).of_le (by simp)) P).writtenFixedComparisonAngle w q (A.chart q q)
    let σ := fun q=>u q-w q+c
    (∀ z,(actualAxisRepack z).2∈O→0<graphActualClockSquare G θ z) →
    C30RLead14OriginalWeightedReserve G θ (j x) a b C L →
    0<v ((A.chart p).symm x) →
    Nonempty (C30RLead14OriginalWeightChart σ v ((A.chart p).symm x) a b C L) := by
  intro G θ h j v σ temp ares ang
  let W := (fun z=>(actualAxisRepack z).2) ⁻¹' O
  have Wo : IsOpen W := Oo.preimage (continuous_snd.comp actualAxisRepack.continuous)
  have read (z : SpaceTimeModel) : G z=F.G s p (actualAxisRepack z).2 := by
    calc
      G z = G (actualFillingNativeADMRead p (actualAxisRepack z).2) := by
        simp only [G,ActualFillingNativeADMAtlas.metricAt,actualFillingNativeADMRead,
          ContinuousLinearEquiv.apply_symm_apply]
      _ = _ := F.nativeSharpReadsAllOriginalMetricSlots s 0 p (actualAxisRepack z).2
  have gs (i k : Ix4) : ContDiffOn ℝ ∞ (fun z=>G z i k) W := by
    have g := (F.smooth s p i k).comp
      ((ContinuousLinearMap.snd ℝ ℝ SpaceModel).contDiff.comp actualAxisRepack.contDiff).contDiffOn
      (fun z (Z : z∈W)=>OT Z)
    exact g.congr (fun z _=>congrArg (fun M : Matrix Ix4 Ix4 ℝ=>M i k) (read z))
  have gd (z : SpaceTimeModel) (Z : z∈W) : (G z).det<0 := by
    rw [read]; exact F.negative s p _ (OT Z)
  have ge (z : SpaceTimeModel) (Z : z∈W) : IsUnit (G z).det :=
    isUnit_iff_ne_zero.mpr (gd z Z).ne
  have sy (z : SpaceTimeModel) (Z : z∈W) : (G z).transpose=G z := by
    rw [read]; exact F.symmetric s p _ (OT Z)
  have gl (z : SpaceTimeModel) (Z : z∈W) :
      ∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,∀ a b,chartB G z a b=graphMinkowskiPair (J a) (J b) := by
    obtain ⟨J,f⟩ := Lor (actualAxisRepack z).2 Z
    refine ⟨J,fun a b=>(c30rLead14_same_old_metric_pair_as_its_true_bilinear_operator G z a b (sy z Z)).symm.trans ?_⟩
    rw [read]
    exact f a b
  have jW : MapsTo j O W := by
    intro y Y
    change (actualAxisRepack (actualAxisRepack.symm (h y,y))).2∈O
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using Y
  have thetaS : ContDiffOn ℝ ∞ θ W := by
    let f : SpaceTimeModel→SpaceModel := fun z=>(actualAxisRepack z).2
    have fa : ContDiff ℝ ∞ f := (ContinuousLinearMap.snd ℝ ℝ SpaceModel).contDiff.comp actualAxisRepack.contDiff
    have Cw := (WC p).comp fa.contDiffOn (fun z (Z : z∈W)=>OT Z)
    exact (((axisRead 0).contDiff.contDiffOn.sub Cw).add contDiffOn_const)
  have theta3 : ContDiffOn ℝ 3 θ W := thetaS.of_le (by simp)
  let obs := graphActualTemporalObserver G θ
  have obsC : ContinuousOn obs W :=
    (c30rLead14_actual_clock_observer_is_smooth_where_temporal G θ W Wo gs ge theta3 temp).continuousOn
  have obsT (z : SpaceTimeModel) (Z : z∈W) : chartB G z (obs z) (obs z)<0 := by
    change chartB G z (graphActualTemporalObserver G θ z) (graphActualTemporalObserver G θ z)<0
    rw [actualGraph_temporalObserver_unit G θ z (ge z Z) (temp z Z)]
    norm_num
  have Gsame (t : ℝ) (y : SpaceModel) (_ : y∈O) :
      G (actualAxisRepack.symm (t,y))=(F.nativeSharp s).metricAt 0 p (actualAxisRepack.symm (t,y)) := rfl
  obtain ⟨hS,⟨V,Vo,jV,NS⟩,facts⟩ :=
    c30rTod5_the_true_finite_filled_graph_has_its_own_original_sharp_maximal_gauge_with_a_real_local_observer
      A (F.nativeSharp s) 0 p u UC P Z G h O Oo OT (fun _ _=>rfl) Gsame W Wo gs gd sy gl obs obsC obsT jW
  have jc : ContDiffOn ℝ ∞ j O := (actualAxisRepack.symm.contDiff.contDiffOn (s:=Set.univ)).comp
    (hS.prodMk contDiff_id.contDiffOn) (fun _ _=>mem_univ _)
  refine c30rTod5_the_original_maximal_graph_pays_its_native_weight_chart_in_its_own_stationary_room
    σ v ((A.chart p).symm x) O Oo x X (A.chart p).symm rfl
      ((A.chart p).symm.continuousAt (OT X)) G W Wo gs ge sy gl θ theta3 temp h hS jW a b C L
      (NS.comp jc jV) (fun y Y=>⟨(facts y Y).2.1,(facts y Y).2.2.1,(facts y Y).2.2.2.2⟩) ang ares ?_ ?_
  · intro y Y
    change u ((A.chart p).symm y)-w ((A.chart p).symm y)+c=θ (j y)
    have T₀ : axisRead 0 (actualAxisRepack.symm (u ((A.chart p).symm y),y))=u ((A.chart p).symm y) :=
      (c30rLead14_actualAxisRepack_symm_reads_all_slots (h y,y)).1
    simp only [θ,c30rTod5TrueComparisonClock,j,actualGraphTiltedRepackImmersion,
      ContinuousLinearEquiv.apply_symm_apply,Function.comp_apply,h]
    rw [T₀]
  · intro y Y
    exact c30rTod5_the_measured_fixed_comparison_angle_is_the_same_actual_moving_angle_at_every_stationary_height
      A F s u w (fun q=>(UC q).of_le (by simp)) (fun q=>(WC q).of_le (by simp)) P
        p y (OT Y) (h y) c

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_same_filled_sharp_graph_and_its_actual_buffered_comparison_clock_produce_its_own_retained_weight_chart
