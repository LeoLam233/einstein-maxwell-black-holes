import C30RTod5TheTrueFixedTemporalFillingClosesItsMaximalShiftFromItsOwnHeightBookR4
import C30RTod5TheTrueOldFilledConormalIsFutureAlongItsOwnPhysicalSplitPathsR5
import C30RTod5TheActualOldFillingShiftLengthHasOneCompactIntrinsicRatioR3
import C30RLead14PhysicalFillingHeightR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric MeasureTheory
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.SwitchedFlux
open scoped Topology ContDiff Manifold BoundedContinuousFunction
noncomputable section

variable {M S B : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [PseudoMetricSpace B] [ChartedSpace SpaceModel B] [T2Space B]
  [MeasurableSpace B] [BorelSpace B] [Nonempty B] [SecondCountableTopology B]
  [CompactSpace B] [PreconnectedSpace B] [IsManifold CutModel ∞ B]

/-- The compact causal tube, chosen before any receding filling,
requires only the actual retained copies, true outer bridge and
signed end bands. Their exact physical old ADM tensor generates
its own timelike travel sign and shift-size bound, hence the true
normalized smooth maximal zero through the whole old shift
homotopy. No maximal solution, lapse estimate or elliptic limit
is an extra assumption on the filling. -/
theorem c30rTod5_one_original_causal_core_and_the_true_physical_filling_geometry_produce_their_own_full_old_maximal_shift
    (H : ClassificationInput (M:=M) (S:=S)) (z : SpaceModel) (hz : H.R<‖z‖)
    (K : Set H.outside) (KC : IsCompact K) {I : Type*} [Fintype I] (Y : I→Type*) :
    ∃ (a b : ℝ) (L : Set M), IsCompact L ∧ L⊆H.outside ∧
      ∀ (A : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume] (D : ActualFillingNativeADMAtlas A)
        (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
        (hq : ∀ p,ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A.chart p) (A.chart p).source)
        (Lor : ∀ t p y,y∈(A.chart p).target→∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
          ∀ u v,actualFillingPair4 (D.metricAt t p (actualFillingNativeADMRead p y)) u v=
            graphMinkowskiPair (J u) (J v))
        (time : ∀ t p y,y∈(A.chart p).target→((D.metricAt t p (actualFillingNativeADMRead p y))⁻¹) 0 0<0)
        (cross : ∀ p y,y∈(A.chart p).target→∀ i : Ix3,
          ((D.metricAt 0 p (actualFillingNativeADMRead p y))⁻¹) i.succ 0=0)
        (x₀ x₁ : B),
        let α := c30rTod5ActualIntrinsicOldADMLapse A D
        let h := c30rTod5ActualIntrinsicOldADMSpatialMetric A D
        let Z := c30rTod5ActualIntrinsicOldADMShift A D
        ∀ (P₀ : C30RLead14RetainedPhysicalCopy H z a b L K α h Z x₀)
          (P₁ : C30RLead14RetainedPhysicalCopy H z a b L K α h Z x₁)
          (bridge : C30RLead14PhysicalOuterJoinLine α h Z x₀ x₁)
          (bands : ∀ i,C30RLead14FilledPhysicalBand α h Z (Y i)),
          let J := ((fun q : H.outside=>P₀.q q.val) '' K)∪((fun q : H.outside=>P₁.q q.val) '' K)
          (∀ (i : I) (p : Y i) (θ : ℝ),(bands i).point p (θ,0)∈J) →
          (∀ y,y∈J ∨ ∃ (i : I) (p : Y i) (θ r : ℝ),r∈Icc (0:ℝ) 1 ∧ (bands i).point p (θ,r)=y) →
          ∀ s∈Icc (0:ℝ) 1,C30RLead14SmoothActualFilledMaximalHeight A D x₀ s := by
  obtain ⟨a,b,L,LC,Lo,paths⟩ :=
    c30rLead14_original_core_and_one_physical_closed_double_pay_their_entire_height_bound
      (B:=B) H z hz K KC Y
  refine ⟨a,b,L,LC,Lo,?_⟩
  intro A inst D he hq Lor time cross x₀ x₁ α h Z P₀ P₁ bridge bands J attached cover
  letI : IsFiniteMeasure A.volume := inst
  obtain ⟨AP,HP,_⟩ := c30rTod5_the_same_true_filling_produces_its_actual_intrinsic_ADM_path_fields_and_exact_graph_pair
    A D he hq (Lor 0) (time 0) cross
  have Hp (p : B) (v : SpaceModel) : 0≤h p v v := by
    by_cases V : v=0
    · rw [V,map_zero]
    · exact (HP p v V).le
  obtain ⟨k,k0,shift⟩ :=
    c30rTod5_the_same_filled_ADM_pair_pays_its_one_finite_intrinsic_shift_size_for_the_actual_path_bound
      A D he hq Lor (time 0) cross
  obtain ⟨C,C0,hgt⟩ := paths α h Z x₀ x₁ P₀ P₁ bridge bands attached cover k k0 AP Hp shift
  let b₀ := 8*(1+k)*C
  have bpos : 0≤b₀ := by dsimp only [b₀]; positivity
  apply c30rTod5_the_actual_old_temporal_filling_closes_its_full_smooth_shift_continuation_with_only_its_true_causal_height_price
    A D he hq Lor (time 0) cross x₀ b₀ bpos
  intro t T u uS u0 P _
  exact hgt t T u (uS.of_le (by simp)) u0
    (c30rTod5_the_same_filled_graph_conormal_increases_on_its_actual_intrinsic_ADM_path_velocities
      A D he hq Lor time cross t u uS P)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_one_original_causal_core_and_the_true_physical_filling_geometry_produce_their_own_full_old_maximal_shift
