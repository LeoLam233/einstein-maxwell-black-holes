import C30RTod5TheSameOldWeightedGraphsBoundTheirPhysicalUnitNormalOnEveryNativePatchR4
import C30RLead14OriginalPhysicalSlopeR3

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci Tod3.SpinWeak
open scoped Topology ContDiff BoundedContinuousFunction
noncomputable section

variable {B : Type*} [TopologicalSpace B] [CompactSpace B] [PreconnectedSpace B] [Nonempty B]

/-- Once the higher bad-height argument has recovered a true
positive lapse, the actual old stationary heights are uniformly
Lipschitz in each small original chart. Combined with the same
normalized height interval, this is precisely the input of
Arzelà–Ascoli on the unchanged compact filling. No translated
or tilted chart slopes are used as stationary derivatives. -/
theorem c30rTod5_one_fixed_maximal_filling_with_the_recovered_actual_lapse_has_equicontinuous_original_stationary_heights
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A)
    (Lor : ∀ t p y,y∈(A.chart p).target→∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,actualFillingPair4 (D.metricAt t p (actualFillingNativeADMRead p y)) a b=
        graphMinkowskiPair (J a) (J b))
    (time : ∀ p y,y∈(A.chart p).target→((D.metricAt 0 p (actualFillingNativeADMRead p y))⁻¹) 0 0<0)
    (T : Set ℝ) (Tc : IsCompact T) (lo hi : ℝ) (LH : lo≤hi)
    (t : ℕ→ℝ) (tT : ∀ n,t n∈T)
    (u : ℕ→B→ℝ) (uC : ∀ n,Continuous (u n))
    (uc : ∀ n p,ContDiffOn ℝ ∞ (u n∘(A.chart p).symm) (A.chart p).target)
    (H : ∀ n x,u n x∈Icc lo hi)
    (P : ∀ n,D.pressureAdmissible (t n) (u n))
    (Z : ∀ n,actualFillingCompactADMPhysicalResidual A D (t n) (u n)=0)
    (η : ℝ) (ηp : 0<η)
    (lap : ∀ n x,η≤actualFillingCenteredNativeLapse A D (t n) x (u n∘(A.chart x).symm)) :
    ∀ x : B,∃ C≥0,∀ᶠ y in 𝓝 x,∀ n,
      ‖u n y-u n x‖≤C*‖A.chart x y-A.chart x x‖ := by
  intro x
  let e := A.chart x
  let y₀ := e x
  have xS : x∈e.source := A.memSource x
  have yT : y₀∈e.target := e.map_source xS
  obtain ⟨r,rp,inT⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds yT)
  let s := r/2
  have sp : 0<s := half_pos rp
  let K := closedBall y₀ s
  have KT : K⊆e.target := (closedBall_subset_ball (half_lt_self rp)).trans inT
  obtain ⟨a,b,a0,b0,normals⟩ :=
    c30rTod5_one_fixed_old_fill_and_its_actual_height_bounds_produce_the_true_coordinate_normal_bound_before_positive_stationary_lapse
      A D Lor time T Tc lo hi LH t tT u uC uc H P Z x K (isCompact_closedBall _ _) KT
  let C := 48*a*b/η
  have C0 : 0≤C := by dsimp only [C]; positivity
  have good : ∀ᶠ z in 𝓝 x,e z∈ball y₀ s :=
    (e.continuousAt xS).tendsto.eventually (Metric.ball_mem_nhds y₀ sp)
  refine ⟨C,C0,?_⟩
  filter_upwards [e.open_source.eventually_mem xS,good] with q Q near
  intro n
  let O := ball y₀ s
  let w := u n∘e.symm
  let G := D.metricAt (t n) x
  have Cv : Convex ℝ O := convex_ball _ _
  have ds (y : SpaceModel) (Y : y∈O) : DifferentiableAt ℝ w y :=
    ((uc n x).contDiffAt (e.open_target.mem_nhds (KT (ball_subset_closedBall Y)))).differentiableAt (by simp)
  have props (y : SpaceModel) (Y : y∈O) :
      let z := actualGraphTiltedRepackImmersion w y
      let sl := actualGraphVerticalPhysicalSlope w
      let N := stationaryGraphNormalCoord G sl z
      (G z).transpose=G z ∧ IsUnit (G z).det ∧ 0<stationaryGraphPressure G sl z ∧
      (∀ i j,|G z i j|≤a) ∧ actualGraphWrittenCoordinateBound b N ∧ η≤ -chartB G z N (eAxis 0) := by
    intro z sl N
    obtain ⟨S,I,P₀,G₀,N₀,_,_,L⟩ := normals n y (ball_subset_closedBall Y)
    exact ⟨S,I,P₀,G₀,N₀,L.symm ▸ lap n (e.symm y)⟩
  have k := c30rLead14_old_true_graph_height_has_its_native_compact_slope_bound
    G w O Cv a b η a0 b0 ηp ds props (e q) near y₀ (mem_ball_self sp)
  change ‖u n (e.symm (e q))-u n (e.symm (e x))‖≤C*‖e q-e x‖ at k
  rwa [e.left_inv Q,e.left_inv xS] at k

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_one_fixed_maximal_filling_with_the_recovered_actual_lapse_has_equicontinuous_original_stationary_heights
