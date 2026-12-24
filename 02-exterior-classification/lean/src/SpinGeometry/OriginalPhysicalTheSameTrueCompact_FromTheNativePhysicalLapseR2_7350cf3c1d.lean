import C30RSeatSpin.OriginalPhysicalTheSameCompactMeasuredComparisonRimPaysOneTrueNativePressureFloorFromItsOwnBaseLapseBound
import C30RSeatSpin.OriginalPhysicalTheTrueFixedOuterRimPaysTheMeasuredAngleOfItsChosenLateTemporalClock
import C30RTod5TheFixedActualComparisonHeightReadsTheSameTemporalPressureInEveryPhysicalChartR2

/-! The real sufficiently far timelike rim uses its own stationary
generator as the unit observer. The uniform physical comparison
lapse gives a native moving-graph pressure floor; the true
reference pressure supplies the other floor. Thus both AF
comparison angle fields need no separate material regraph. -/
namespace EMClassification.Tod4
open Set Function Filter Matrix
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SwitchedFlux
open scoped Topology ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false

variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
  [T2Space B] [MeasurableSpace B] [BorelSpace B] [Nonempty B] [SecondCountableTopology B]
  [CompactSpace B] [PreconnectedSpace B] [IsManifold CutModel ∞ B]

theorem c30rTod2_the_native_physical_lapse_at_the_same_true_compact_timelike_AF_rim_pays_every_comparison_angle_with_a_positive_reference_pressure
    (A : ActualSpatialMetricAtlas B) (F : C30RTod5ActualSameFillingSharpFamily A)
    (δ η : ℝ) (η₀ : 0≤η)
    (K : Set B) (Kc : IsCompact K) (L : ℝ→B→ℝ)
    (lc : ContinuousOn (fun z : ℝ×B=>L z.1 z.2) (Icc δ (1:ℝ)×ˢK))
    (lp : ∀ r∈Icc δ (1:ℝ),∀ x∈K,0<L r x)
    (x₀ : B)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (Lor : ∀ r∈Icc δ (1:ℝ),∀ p y,y∈(A.chart p).target→
      ∃ I : SpaceTimeModel≃L[ℝ]SpaceTimeModel,∀ a b,
        actualFillingPair4 (F.G r p y) a b=graphMinkowskiPair (I a) (I b))
    (β : ℝ) (βp : 0<β)
    (time : ∀ r∈Icc δ (1:ℝ),∀ x∈K,
      let z := actualFillingNativeADMRead x (A.chart x x)
      β≤ -chartB ((F.nativeSharp r).metricAt 0 x) z (eAxis 0) (eAxis 0))
    (lapse : ∀ r∈Icc δ (1:ℝ),∀ u : B→ᵇℝ,C30RTod5ActualNormalizedSharpZero F x₀ r u→
      ∀ x∈K,
        let P := actualFillingCenteredNativePressure A (F.nativeSharp r) 0 x (u∘(A.chart x).symm)
        let N_b := (L r x)^((1:ℝ)/3)/Real.sqrt P
        |N_b-(1+r)/2|≤η ∨ |N_b|≤η)
    (J : Set ℝ) (JB : J⊆Icc δ (1:ℝ)) (w : B→ℝ)
    (WC : ∀ p,ContDiffOn ℝ 2 (w∘(A.chart p).symm) (A.chart p).target)
    (c q : ℝ) (qp : 0<q)
    (center : ∀ r∈J,∀ x∈K,
      q≤actualFillingCenteredNativePressure A (F.nativeSharp r) 0 x (w∘(A.chart x).symm)) :
    ∃ m≥1,∀ r∈J,∀ u : B→ᵇℝ, ∀ (U : C30RTod5ActualNormalizedSharpZero F x₀ r u),∀ x∈K,
      let uc (p : B) : ContDiffOn ℝ 2 (u∘(A.chart p).symm) (A.chart p).target :=
        (contMDiffOn_iff_contDiffOn.mp (U.1.comp_contMDiffOn (he p))).of_le (by simp)
      ((F.nativeSharp r).registerSameHeight 0 u uc U.2.2.1).writtenFixedComparisonAngle w x (A.chart x x)∈Icc 1 m := by
  obtain ⟨k,kp,Pfloor⟩ :=
    c30rTod2_the_true_compact_native_comparison_rim_has_one_pressure_floor_from_its_actual_base_lapse_tolerances
      A F δ η η₀ K Kc L lc lp x₀ lapse
  let m := 2*(Real.sqrt k)⁻¹/(β*Real.sqrt q)
  refine ⟨max 1 m,le_max_left _ _,?_⟩
  intro r R u U x X uc
  let y := A.chart x x
  have Y : y∈(A.chart x).target := (A.chart x).map_source (A.memSource x)
  have yx : (A.chart x).symm y=x := (A.chart x).left_inv (A.memSource x)
  obtain ⟨I,H⟩ := Lor r (JB R) x y Y
  have h := c30rTod5_the_fixed_comparison_clocks_actual_pressure_is_the_same_centered_native_pressure_at_every_height_and_every_chart
      A (F.nativeSharp r) 0 w WC x y Y c 0
  rw [yx] at h
  have ref : q≤graphActualClockSquare ((F.nativeSharp r).metricAt 0 x)
      (c30rTod5TrueComparisonClock (w∘(A.chart x).symm) c) (actualFillingNativeADMRead x y) := by
    change q≤graphActualClockSquare ((F.nativeSharp r).metricAt 0 x)
      (c30rTod5TrueComparisonClock (w∘(A.chart x).symm) c) (actualAxisRepack.symm (0,y))
    rw [h]
    exact center r R x X
  have E := c30rTod2_the_same_fixed_stationary_outer_rim_pays_the_registered_late_comparison_angle_from_its_two_actual_pressures
    A F r (u : B→ℝ) w uc WC U.2.2.1 x y Y c β k q βp kp qp I H
    (time r (JB R) x X) (Pfloor r (JB R) u U x X) ref
  rw [yx] at E
  exact ⟨E.1,E.2.trans (le_max_right _ _)⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod2_the_native_physical_lapse_at_the_same_true_compact_timelike_AF_rim_pays_every_comparison_angle_with_a_positive_reference_pressure
