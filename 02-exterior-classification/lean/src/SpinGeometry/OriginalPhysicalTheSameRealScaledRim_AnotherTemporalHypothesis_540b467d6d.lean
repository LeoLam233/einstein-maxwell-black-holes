import C30RSeatSpin.OriginalPhysicalOneTrueCompactMaterialClockPaysItsOwnObserverColumnsAndTheWeightedAngleOfEveryActualRimNormal
import C30RTod5TheSameRegularTimeCovectorInheritsStrictPhysicalTemporalityFromTheScaledActualRoomR2

/-! A measured rim observer may live in the actual scaled Rindler metric
rather than the original stationary chart used by the core. A genuine
isometric four-frame (including the known positive physical unit)
and the true time covector identify the same observer angle. The original
material clock's positivity and its coordinate bounds are earned, rather
than added separately to the lifted solution. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

/-- Exact one-event data of a real scaled material observation and its
literal original clock read. No original temporal observer is a field. -/
structure C30RTod2ActualScaledRimObservationReader
    (B : Cov2) (β : SpaceTimeModel→ℝ) (p : SpaceTimeModel) where
  g : Cov2
  t : SpaceTimeModel→ℝ
  x : SpaceTimeModel
  I : SpaceTimeModel≃L[ℝ]SpaceTimeModel
  η : ℝ
  scalePos : 0<η
  inverse : IsUnit (g x).det
  timePos : 0<graphActualClockSquare g t x
  metric : ∀ a b,chartB g x a b=chartB B p (I a) (I b)
  sameClock : ∀ a,fderiv ℝ β p (I a)=η*fderiv ℝ t x a

theorem c30rTod2_the_very_same_scaled_measured_rim_readers_supply_the_original_temporal_angle_bound_on_the_full_compact_core_band
    (B : ℝ→Cov2) (β θ : SpaceTimeModel→ℝ)
    (K : Set (ℝ×SpaceTimeModel)) (Kc : IsCompact K)
    (W : Set (ℝ×SpaceTimeModel)) (KW : K⊆W)
    (O : Set SpaceTimeModel) (Oo : IsOpen O) (proj : MapsTo Prod.snd W O)
    (Bc : ∀ i j,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceTimeModel=>B z.1 z.2 i j) W)
    (Bd : ∀ z∈W,(B z.1 z.2).det≠0) (bc : ContDiffOn ℝ 2 β O)
    (sym : ∀ z∈K,(B z.1 z.2).transpose=B z.1 z.2)
    (Lor : ∀ z∈K,∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,chartB (B z.1) z.2 a b=graphMinkowskiPair (J a) (J b))
    (a b C L m : ℝ) (C₀ : 0≤C) (L₀ : 0<L) (m₀ : 0≤m)
    (R : ∀ z∈K,C30RLead14OriginalWeightedReserve (B z.1) θ z.2 a b C L)
    (source : ∀ z∈K,C30RTod2ActualScaledRimObservationReader (B z.1) β z.2) :
    ∃ T≥0,∀ z (Z : z∈K),∀ n : SpaceTimeModel,
      let A := source z Z
      chartB A.g A.x n n= -1 →
      -chartB A.g A.x n (graphActualTemporalObserver A.g A.t A.x)∈Ioc 0 m →
      |chartB (B z.1) z.2 (A.I n) (graphActualTemporalObserver (B z.1) θ z.2)|≤T := by
  have tr (z : ℝ×SpaceTimeModel) (Z : z∈K) :
      let A := source z Z
      0<graphActualClockSquare (B z.1) β z.2 ∧
      ∀ n,-chartB A.g A.x n (graphActualTemporalObserver A.g A.t A.x)=
        -chartB (B z.1) z.2 (A.I n) (graphActualTemporalObserver (B z.1) β z.2) := by
    intro A
    have d : IsUnit (B z.1 z.2).det := isUnit_iff_ne_zero.mpr (Bd z (KW Z))
    obtain ⟨P,_,angle⟩ :=
      c30rTod5_the_same_physical_comparison_clock_supplies_its_positive_regular_dual_square_and_measured_angle_without_a_second_temporality_assumption
        A.g (B z.1) A.t β A.x z.2 A.I A.η A.scalePos A.inverse d (sym z Z) A.timePos A.metric A.sameClock
    exact ⟨P,angle⟩
  obtain ⟨T,T₀,bound⟩ :=
    c30rTod2_the_fixed_compact_material_observer_price_transfers_every_same_rim_normal_to_the_original_weighted_clock
      B β θ K Kc W KW O Oo proj Bc Bd bc (fun z Z=>(tr z Z).1) sym Lor a b C L m C₀ L₀ m₀ R
  refine ⟨T,T₀,?_⟩
  intro z Z n A n₀ price
  have un : chartB (B z.1) z.2 (A.I n) (A.I n)= -1 := (A.metric n n).symm.trans n₀
  have read := (tr z Z).2 n
  change -chartB A.g A.x n (graphActualTemporalObserver A.g A.t A.x)=
    -chartB (B z.1) z.2 (A.I n) (graphActualTemporalObserver (B z.1) β z.2) at read
  exact bound z Z (A.I n) un (read ▸ price)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod2_the_very_same_scaled_measured_rim_readers_supply_the_original_temporal_angle_bound_on_the_full_compact_core_band

