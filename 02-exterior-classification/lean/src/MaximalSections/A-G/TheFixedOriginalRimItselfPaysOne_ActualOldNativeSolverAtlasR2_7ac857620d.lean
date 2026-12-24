import C30RTod5TheOriginalUnchangedStationaryRimPullbackPaysItsExactSmoothMetricItsTrueComparisonPressureAndTheAffineRightTime
import C30RTod5TheTrueBufferedOldRimReserveIsUnchangedOnEveryLaterRegisteredNativeMetricAndClockGermR2

namespace EMClassification.Tod4
open Set Filter Function Metric Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.RestHarmonic Tod3.StationaryRicci
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}

/-- All finite comparison reserve constants come from the fixed
original retained rim. The graph may be any of the later solutions
satisfying only its fixed height bound. Its ambient metric and
comparison clock are consumed in their actual matching open germs.
Neither a lapse margin for the graph nor a coordinate-slope
estimate on any of the moving artificial caps enters here. -/
theorem c30rTod5_one_actual_fixed_original_stationary_rim_produces_the_full_weighted_reserve_for_all_its_later_registered_solver_germs
    {J:Type*}[Fintype J]
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (p:J→C30RBase H)(K:J→Set SpaceModel)(kc:∀j,IsCompact (K j))
    (U:Set M)(Uo:IsOpen U)(σ:M→ℝ)
    (rs:ContMDiffOn STModel RModel ∞ σ U)
    (future:∀x∈U,∀v:TVec x,FutureCausal H.g H.timeDirection x v→
      0<actualStationaryRealTangent (mfderiv STModel RModel σ x v))
    (B:ℝ)
    (loc:∀j y,y∈K j→∀v∈Icc (-B) B,
      let z:=actualAxisRepack.symm (v,y)
      c30rInsideSource H (p j) z ∧ c30rSourceRoom N (p j) z∈U):
    ∃ a b E L:ℝ,0≤a ∧ 0≤b ∧ 0≤E ∧ 0<L ∧
      ∀j y,y∈K j→∀v∈Icc (-B) B,
      let z:=actualAxisRepack.symm (v,y)
      ∀(G:Cov2)(θ:SpaceTimeModel→ℝ)(O:Set SpaceTimeModel),IsOpen O→z∈O→
      EqOn (c30rGSharpFromOriginal N Qe (p j) 1) G O→
      EqOn (σ∘c30rSourceRoom N (p j)) θ O→
      C30RLead14OriginalWeightedReserve G θ z a b E L:=by
  let V (j:J):Set SpaceTimeModel:={z|c30rInsideSource H (p j) z ∧ c30rSourceRoom N (p j) z∈U}
  let Box (j:J):Set SpaceTimeModel:=actualAxisRepack.symm '' (Icc (-B) B×ˢK j)
  have cc (j:J):IsCompact (Box j):=(isCompact_Icc.prod (kc j)).image actualAxisRepack.symm.continuous
  have incl (j:J):Box j⊆V j:=by
    rintro z ⟨⟨v,y⟩,⟨hv,hy⟩,rfl⟩
    exact loc j y hy v hv
  have D (j:J):=c30rTod5_the_unchanged_actual_rim_room_supplies_its_real_smooth_metric_and_strict_clock_pressure_on_its_whole_original_open_buffer
    N Qe (p j) U Uo σ rs future
  obtain ⟨a,b,E,L,ap,bp,Ep,Lp,R⟩:=
    c30rTod5_the_fixed_finite_original_receiving_buffers_pay_one_weighted_ambient_reserve_for_every_same_native_rim_solver
      (fun j=>c30rGSharpFromOriginal N Qe (p j) 1) (fun j=>σ∘c30rSourceRoom N (p j)) V Box
      (fun j=>(D j).1) cc incl (fun j=>(D j).2.1) (fun j=>(D j).2.2.1)
      (fun j z Z=>((D j).2.2.2.1 z Z).1) (fun j z Z=>((D j).2.2.2.1 z Z).2.2)
  refine ⟨a,b,E,L,ap,bp,Ep,Lp,?_⟩
  intro j y Y v V' z G θ O Oo Z Gs Ts
  have zC:z∈Box j:=⟨(v,y),⟨V',Y⟩,rfl⟩
  exact R j G θ O Oo Gs Ts z ⟨zC,Z⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_actual_fixed_original_stationary_rim_produces_the_full_weighted_reserve_for_all_its_later_registered_solver_germs
