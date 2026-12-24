import C30RSeatSpin.OriginalPhysicalTheSameCompactMarkedRimReusesItsMeasuredAffineAngleForItsOneActualLateReferenceClockR3
import C30RSeatSpin.OriginalPhysicalTheSameMarkedCompactFillingContinuesFromOnlyItsTruePositiveRimMeasurementsR2

/-! One physical angular price per genuine original rim suffices.
The finite actual roster supplies one late bound on the entire
positive frontier. The late-reference angle in the continuation
principle is generated from the same solutions' absolute affine
measurements and the reference pressure already present in the
continuation, not a second assumption about those solutions. -/
namespace EMClassification.Tod4
open Set Function Filter Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci Tod3.StationaryTransform
open scoped Topology ContDiff Manifold BoundedContinuousFunction BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
variable {B I : Type*} [TopologicalSpace B] [ChartedSpace V B] [Fintype I]
  [T2Space B] [MeasurableSpace B] [BorelSpace B] [Nonempty B] [SecondCountableTopology B]
  [CompactSpace B] [PreconnectedSpace B] [IsManifold CutModel ∞ B]

private theorem c30rTod2_the_actual_finite_rim_union_has_one_late_absolute_measurement
    (K : I→Set B) (g : ℕ→B→ℝ)
    (measured : ∀ i,∃ (n : ℕ) (M : ℝ),1≤M ∧ ∀ j≥n,∀ p∈K i,|g j p|≤M) :
    ∃ (n : ℕ) (M : ℝ),1≤M ∧ ∀ j≥n,∀ p∈⋃ i,K i,|g j p|≤M := by
  classical
  choose n m low X using measured
  let N := Finset.univ.sup n
  let M := 1+∑ i,m i
  have nn : 0≤∑ i,m i := Finset.sum_nonneg (fun i _=>zero_le_one.trans (low i))
  refine ⟨N,M,by dsimp only [M]; linarith only [nn],?_⟩
  intro j lj p P
  obtain ⟨i,h⟩:=mem_iUnion.mp P
  have hj : n i≤j := (Finset.le_sup (f:=n) (Finset.mem_univ i)).trans lj
  have hi : m i≤∑ k,m k := Finset.single_le_sum (fun k _=>zero_le_one.trans (low k)) (Finset.mem_univ i)
  exact (X i j hj p h).trans (hi.trans (by dsimp only [M]; linarith))

theorem c30rTod2_the_actual_finite_original_positive_marked_frontier_pays_both_continuation_angles_from_its_same_roots_one_absolute_affine_observation_on_each_real_rim
    (A : ActualSpatialMetricAtlas B) (F : C30RTod5ActualSameFillingSharpFamily A)
    (δ : ℝ)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,V) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (joint : ∀ p a b,ContDiffOn ℝ ∞ (fun z : ℝ×V=>F.G z.1 p z.2 a b)
      (Icc δ (1:ℝ)×ˢ(A.chart p).target))
    (Lor : ∀ r∈Icc δ (1:ℝ),∀ p y,y∈(A.chart p).target→
      ∃ L : E≃L[ℝ]E,∀ a b,actualFillingPair4 (F.G r p y) a b=graphMinkowskiPair (L a) (L b))
    (x₀ : B) (KP : Set B) (K : I→Set B) :
    let Mark := ⋃ i,K i
    IsCompact Mark → Mark⊆KP →
    (∀ r∈Icc δ (1:ℝ),∀ x∈Mark,
      0<actualFillingCenteredNativePressure A (F.nativeSharp r) 0 x ((fun _=>0)∘(A.chart x).symm)) →
    (∀ (s : Icc δ (1:ℝ)) (t : ℕ→Icc δ (1:ℝ)) (u : ℕ→B→ᵇℝ),
      s.val<1→Tendsto t atTop (𝓝 s) →
      ∀ (U : ∀ n,C30RTod5ActualNormalizedSharpZero F x₀ (t n).val (u n)),
      let uc (n : ℕ) (p : B) : ContDiffOn ℝ 2 (u n∘(A.chart p).symm) (A.chart p).target :=
        (contMDiffOn_iff_contDiffOn.mp ((U n).1.comp_contMDiffOn (he p))).of_le
          (show (2:ℕ∞ω)≤∞ by simp)
      ∀ i,∃ (n₀ : ℕ) (m : ℝ),1≤m ∧ ∀ n≥n₀,∀ x∈K i,
        |((F.nativeSharp (t n).val).registerSameHeight 0 (u n) (uc n) (U n).2.2.1).writtenFixedComparisonAngle
          (fun _=>0) x (A.chart x x)|≤m) →
    C30RTod2TheActualPositiveMarkedSphereAnglePrices A F δ he x₀ KP Mark := by
  intro Mark compact sub P₀ measure
  unfold C30RTod2TheActualPositiveMarkedSphereAnglePrices
  intro s t u sl ts U uc angle
  let A₀ (n : ℕ) (x : B) := angle n (fun _=>0) x
  obtain ⟨N,m,mp,paid⟩ :=
    c30rTod2_the_actual_finite_rim_union_has_one_late_absolute_measurement K A₀ (measure s t u sl ts U)
  refine ⟨⟨N,m,mp,fun n late x X=>(le_abs_self _).trans (paid n late x X)⟩,?_⟩
  intro j ε k near kp lower
  have εp : 0<ε := (abs_nonneg _).trans_lt near
  exact c30rTod2_the_same_absolute_affine_price_on_a_true_compact_marked_rim_controls_the_actual_late_reference_without_a_second_measured_normal
    A F δ joint Lor Mark compact (u j) (uc j) s t ts u uc (fun n=>(U n).2.2.1)
    ε εp P₀ (fun r R rr x X=>kp.trans_le (lower r R rr x (sub X))) N m mp paid

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod2_the_actual_finite_original_positive_marked_frontier_pays_both_continuation_angles_from_its_same_roots_one_absolute_affine_observation_on_each_real_rim
