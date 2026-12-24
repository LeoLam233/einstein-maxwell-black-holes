import C30RSeatSpin.OriginalPhysicalTheSameTrueCompactTimelikeOuterRimPaysAllItsActualComparisonAnglesDirectlyFromTheNativePhysicalLapseR2
import C30RTod5TheSameTemporalComparisonPressureOpensOneWholePhysicalBufferAtAllNearbyClosedParametersR2

/-! The AF mark uses the actual original timelike stationary
axis and the same measured physical base lapse. The native
constant comparison height needs no extra numeric pressure
reserve: its already temporal inverse slot and the compact
true marked sphere produce it. The output is precisely the
unsigned affine angle on that same native maximal root. -/
namespace EMClassification.Tod4
open Set Function Filter Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci Tod3.StationaryTransform
open scoped Topology ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
variable {B : Type*} [TopologicalSpace B] [ChartedSpace V B]
  [T2Space B] [MeasurableSpace B] [BorelSpace B] [Nonempty B] [SecondCountableTopology B]
  [CompactSpace B] [PreconnectedSpace B] [IsManifold CutModel ∞ B]

set_option maxHeartbeats 0 in
theorem c30rTod2_the_same_actual_compact_harmonic_positive_mark_gets_its_native_absolute_affine_observation_from_its_true_stationary_margin_and_physical_base_lapse
    (A : ActualSpatialMetricAtlas B) (F : C30RTod5ActualSameFillingSharpFamily A)
    (δ η : ℝ) (η₀ : 0≤η)
    (K : Set B) (Kc : IsCompact K) (L : ℝ→B→ℝ)
    (lc : ContinuousOn (fun z : ℝ×B=>L z.1 z.2) (Icc δ (1:ℝ)×ˢK))
    (lp : ∀ r∈Icc δ (1:ℝ),∀ x∈K,0<L r x)
    (x₀ : B)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,V) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (joint : ∀ p a b,ContDiffOn ℝ ∞ (fun z : ℝ×V=>F.G z.1 p z.2 a b)
      (Icc δ (1:ℝ)×ˢ(A.chart p).target))
    (Lor : ∀ r∈Icc δ (1:ℝ),∀ p y,y∈(A.chart p).target→
      ∃ I : E≃L[ℝ]E,∀ a b,actualFillingPair4 (F.G r p y) a b=graphMinkowskiPair (I a) (I b))
    (β : ℝ) (βp : 0<β)
    (time : ∀ r∈Icc δ (1:ℝ),∀ x∈K,
      let z := actualFillingNativeADMRead x (A.chart x x)
      β≤ -chartB ((F.nativeSharp r).metricAt 0 x) z (eAxis 0) (eAxis 0))
    (P₀ : ∀ r∈Icc δ (1:ℝ),∀ x∈K,
      0<actualFillingCenteredNativePressure A (F.nativeSharp r) 0 x ((fun _=>0)∘(A.chart x).symm))
    (lapse : ∀ r∈Icc δ (1:ℝ),∀ u : B→ᵇℝ,C30RTod5ActualNormalizedSharpZero F x₀ r u→
      ∀ x∈K,
        let P := actualFillingCenteredNativePressure A (F.nativeSharp r) 0 x (u∘(A.chart x).symm)
        let N_b := (L r x)^((1:ℝ)/3)/Real.sqrt P
        |N_b-(1+r)/2|≤η ∨ |N_b|≤η) :
    ∃ m≥1,∀ r∈Icc δ (1:ℝ),∀ u : B→ᵇℝ, ∀ (U : C30RTod5ActualNormalizedSharpZero F x₀ r u),∀ x∈K,
      let uc (p : B) : ContDiffOn ℝ 2 (u∘(A.chart p).symm) (A.chart p).target :=
        (contMDiffOn_iff_contDiffOn.mp (U.1.comp_contMDiffOn (he p))).of_le (by simp)
      |((F.nativeSharp r).registerSameHeight 0 u uc U.2.2.1).writtenFixedComparisonAngle
        (fun _=>0) x (A.chart x x)|≤m := by
  let I := Icc δ (1:ℝ)
  letI : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let S : Set (I×B) := univ×ˢK
  let w : B→ℝ := fun _=>0
  have wc : ∀ p,ContDiffOn ℝ 2 (w∘(A.chart p).symm) (A.chart p).target := fun _=>contDiffOn_const
  let P (z:I×B) := actualFillingCenteredNativePressure A (F.nativeSharp z.1.val) 0 z.2 (w∘(A.chart z.2).symm)
  have Pc : Continuous P :=
    c30rTod5_the_fixed_height_pressure_is_jointly_continuous_on_the_original_closed_parameter_and_orbit_base A F δ joint w wc
  have lower : ∃ q>0,∀ r∈Icc δ (1:ℝ),∀ x∈K,
      q≤actualFillingCenteredNativePressure A (F.nativeSharp r) 0 x (w∘(A.chart x).symm) := by
    by_cases n : S.Nonempty
    · have Sc : IsCompact S := isCompact_univ.prod Kc
      obtain ⟨z,Z,low⟩:=Sc.exists_isMinOn n Pc.continuousOn
      have hz : 0<P z := P₀ z.1.val z.1.property z.2 Z.2
      refine ⟨P z,hz,?_⟩
      intro r R x X
      let v : I×B := (⟨r,R⟩,x)
      have hv : v∈S := ⟨mem_univ _,X⟩
      change P z≤P v
      exact low hv
    · refine ⟨1,zero_lt_one,?_⟩
      intro r R x X
      let v : I×B := (⟨r,R⟩,x)
      have hv : v∈S := ⟨mem_univ _,X⟩
      exact (n ⟨v,hv⟩).elim
  obtain ⟨q,qp,price⟩:=lower
  obtain ⟨m,mp,bound⟩ :=
    c30rTod2_the_native_physical_lapse_at_the_same_true_compact_timelike_AF_rim_pays_every_comparison_angle_with_a_positive_reference_pressure
      A F δ η η₀ K Kc L lc lp x₀ he Lor β βp time lapse (Icc δ (1:ℝ)) (subset_refl _) w wc 0 q qp price
  refine ⟨m,mp,?_⟩
  intro r R u U x X uc
  have h:=bound r R u U x X
  change |((F.nativeSharp r).registerSameHeight 0 u uc U.2.2.1).writtenFixedComparisonAngle w x (A.chart x x)|≤m
  rw [abs_of_nonneg (zero_le_one.trans h.1)]
  exact h.2

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod2_the_same_actual_compact_harmonic_positive_mark_gets_its_native_absolute_affine_observation_from_its_true_stationary_margin_and_physical_base_lapse
