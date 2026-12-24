import C30RSeatSpin.OriginalPhysicalOneFixedTrueOldCoreAndItsActualRimsSupplyTheUniformMovingGraphAngleR3
import C30RSeatSpin.OriginalPhysicalTheSameNativeOldAngleOpensEveryTrueCofinalMaximalLimitRoomR2
import C30RSeatSpin.OriginalPhysicalTheMeasuredOldCoreAngleReadsTheSameOriginalHeightAndNormalInItsExactNativeGermR2
import C30RTod5TheActualCofinalFillingRoomsGiveOneGlobalSectionWithItsOwnOldPhysicalNormalR3

namespace EMClassification.Tod4
open Set Filter Function Metric Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.RestHarmonic Tod3.StationaryRicci Tod3.SpinClifford Tod3.SwitchedFlux
open scoped Topology Manifold ContDiff BoundedContinuousFunction
noncomputable section
set_option autoImplicit false

universe uD
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  {H : ClassificationInput (M := M) (S := S)} {τ : ℝ}

set_option maxHeartbeats 0 in
/-- The relative observer-room input of the faithful cofinal old-graph limit
now only needs one genuine cut with controlled real rim angles around each
point. The same finite fills, their true matched positive pages, and their
same quotient heights are used throughout. No angle of an interior graph
or separate atmosphere of extended finite fills is prescribed. -/
theorem c30rTod5_each_point_of_the_same_old_cofinal_sequence_has_its_original_maximal_limit_room_from_only_its_true_fixed_rim_angles
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Qe : ActualNormalizedErnstPotentials H)
    (T : M → ℝ) (Tread : ∀ p : H.actualOutsideOpen,
      D.product.symm p = (T p.val, H.actualOrbitProjection p))
    (Ts : ContMDiffOn STModel RModel ∞ T H.outside)
    (Tf : ∀ p ∈ H.outside, ∀ v : TVec p, FutureCausal H.g H.timeDirection p v →
      0 < actualStationaryRealTangent (mfderiv STModel RModel T p v))
    {I : Type*} [Fintype I] {Z : I → Type*} [∀ i, TopologicalSpace (Z i)]
    (e : ∀ i, OpenPartialHomeomorph (C30RBase H) (ℝ × Z i))
    (B : ℕ → Type uD) [∀ n, TopologicalSpace (B n)] [∀ n, T2Space (B n)]
    [∀ n, CompactSpace (B n)] [∀ n, PreconnectedSpace (B n)] [∀ n, Nonempty (B n)]
    [∀ n, ChartedSpace SpaceModel (B n)] [∀ n, IsManifold CutModel ∞ (B n)]
    (A : ∀ n, ActualSpatialMetricAtlas (B n)) (F : ∀ n, C30RTod5ActualSameFillingSharpFamily (A n))
    (C : ∀ n, C30RTod5PhysicalFutureAffineColumn (A n) (F n) 1)
    (h : ∀ n, B n →ᵇ ℝ) (base : ∀ n, B n)
    (zero : ∀ n, C30RTod5ActualNormalizedSharpZero (F n) (base n) 1 (h n))
    (AC : ∀ n p, ContMDiffOn 𝓘(ℝ, SpaceModel) CutModel ∞ ((A n).chart p).symm ((A n).chart p).target)
    (Lor : ∀ n p y, y ∈ ((A n).chart p).target → ∃ J : SpaceTimeModel ≃L[ℝ] SpaceTimeModel,
      ∀ a b, actualFillingPair4 ((F n).G 1 p y) a b = graphMinkowskiPair (J a) (J b))
    (initial : ∀ n, ∃ p : B n,
      let y := (A n).chart p p
      let G := ((F n).nativeSharp 1).metricAt 0 p
      let z := actualFillingNativeADMRead p y
      let W := actualAxisRepack.symm ((1 : ℝ), (C n).v p y)
      chartB G z (eAxis 0) (eAxis 0) < 0 ∧ chartB G z W (eAxis 0) < 0)
    (P : ∀ n, OpenPartialHomeomorph (C30RBase H) (B n))
    (retain : ∀ K : Set (C30RBase H), IsCompact K → ∀ᶠ n in atTop, K ⊆ (P n).source)
    (u : ℕ → C30RBase H → ℝ)
    (sameHeight : ∀ n q, q ∈ (P n).source → u n q = h n (P n q))
    (height : ∀ K : Set (C30RBase H), IsCompact K → ∃ H₀ : ℝ, ∀ᶠ n in atTop, ∀ q ∈ K, |u n q| ≤ H₀) :
    letI := H.actualOrbitChartedSpace
    letI := H.actualOrbitIsManifold
    let data := fun n => (F n).the_same_normalized_sharp_zero_pays_every_native_room_input (base n) 1 (h n) (AC n) (zero n)
    let R := fun n => ((F n).nativeSharp 1).registerSameHeight 0 (h n)
      (fun j => ((data n).2.1 j).of_le (by simp)) ((data n).2.2 0).1
    (∀ n p q, p ∈ (P n).source → q ∈ (P n).source → q ∈ (extChartAt CutModel p).source →
      let a := extChartAt CutModel p
      P n q ∈ ((A n).chart (P n p)).source ∧ (A n).chart (P n p) (P n q) = a q ∧
      ∀ t : ℝ, ((F n).nativeSharp 1).metricAt 0 (P n p) (actualAxisRepack.symm (t, a q)) =
        c30rGSharpFromOriginal D Qe p 1 (actualAxisRepack.symm (t, a q))) →
    (∀ p : C30RBase H, ∃ s : I → ℝ,
      let K := c30rTod5SameOriginalCut e s
      IsCompact K ∧ p ∈ interior K ∧
      (∀ i, IsClosed {q : C30RBase H | q ∈ (e i).source ∧ s i ≤ (e i q).1}) ∧
      ∃ rim : ℝ, 1 ≤ rim ∧ ∀ᶠ n in atTop, ∀ (i : I) (y : Z i),
        (s i, y) ∈ (e i).target → (e i).symm (s i, y) ∈ K →
        let q := P n ((e i).symm (s i, y))
        (R n).writtenFixedComparisonAngle (fun _ => 0) q ((A n).chart q q) ≤ rim) →
    ∀ p : C30RBase H, ∃ r > 0, ∃ n₀ : ℕ,
      let x := c30rModelCenter H p
      let V := ball x r
      closedBall x r ⊆ (extChartAt CutModel p).target ∧
      Nonempty (C30RTod5SharpCoreComparisonOrbitRoom
        (c30rGSharpFromOriginal D Qe p) (fun _ => 1) (fun n => c30rNativeHeight H (u n) p) 1 x V n₀) := by
  classical
  letI := H.actualOrbitChartedSpace
  letI := H.actualOrbitIsManifold
  intro data R register rims p
  obtain ⟨s, kc, pin, high, rim, rim₁, fixed⟩ := rims p
  let K := c30rTod5SameOriginalCut e s
  obtain ⟨L, LC, KL, bound⟩ :=
    c30rTod5_one_fixed_original_comparison_core_and_its_true_logarithmic_rims_pay_the_same_uniform_old_graph_angle_in_every_later_registered_positive_page
      D Qe T Tread H.actualOutside_isOpen Ts Tf e s high kc
  obtain ⟨H₀, hf⟩ := height L LC
  let H₁ := max 0 H₀
  obtain ⟨M₀, M₁, cap⟩ := bound H₁ rim (le_max_left _ _) rim₁
  let a := extChartAt CutModel p
  let x := c30rModelCenter H p
  let O : Set SpaceModel := a.target ∩ a.symm ⁻¹' interior K
  have Oo : IsOpen O := (continuousOn_extChartAt_symm (I := CutModel) p).isOpen_inter_preimage
    (isOpen_extChartAt_target (I := CutModel) p) isOpen_interior
  have px : p ∈ a.source := mem_extChartAt_source p
  have ax : x = a p := rfl
  have X : x ∈ O := by
    refine ⟨ax.symm ▸ a.map_source px, ?_⟩
    change a.symm x ∈ interior K
    rw [ax, a.left_inv px]
    exact pin
  obtain ⟨b, bp, br⟩ := Metric.isOpen_iff.mp Oo x X
  let r := b / 2
  have rp : 0 < r := half_pos bp
  have rsmall : r < b := by dsimp only [r]; linarith only [bp]
  have sub : closedBall x r ⊆ O := (closedBall_subset_ball rsmall).trans br
  let V := ball x r
  have VO : V ⊆ O := ball_subset_closedBall.trans sub
  have VT : V ⊆ a.target := fun y hy => (VO hy).1
  have vK (y : SpaceModel) (hy : y ∈ V) : a.symm y ∈ K := interior_subset (VO hy).2
  obtain ⟨n₀, keep⟩ := eventually_atTop.mp ((retain L LC).and (hf.and fixed))
  have all (n : ℕ) (hn : n₀ ≤ n) :
      (∀ y ∈ V, c30rNativeHeight H (u n) p y ∈ Icc (-H₁) H₁) ∧
      ∀ y ∈ V,
        let G := c30rGSharpFromOriginal D Qe p 1
        let w := c30rNativeHeight H (u n) p
        let z := actualGraphTiltedRepackImmersion w y
        let ν := stationaryGraphNormalCoord G (actualGraphVerticalPhysicalSlope w) z
        let θ := -chartB G z ν (graphActualTemporalObserver G (axisRead 0) z)
        0 < θ ∧ θ ≤ M₀ := by
    obtain ⟨LP, uheight, edge⟩ := keep n hn
    have up (q : C30RBase H) (hq : q ∈ L) : |h n (P n q)| ≤ H₁ := by
      rw [← sameHeight n q (LP hq)]
      exact (uheight q hq).trans (le_max_right _ _)
    have paid := cap (P n) LP (A n) (F n) (C n) (h n) (base n) (zero n) (AC n)
      (fun p q pp qq pq => register n p q (LP pp) (LP qq) pq) up (Lor n) (initial n) edge
    have pP : p ∈ (P n).source := LP (interior_subset (KL (interior_subset pin)))
    have qP (y : SpaceModel) (hy : y ∈ V) : a.symm y ∈ (P n).source :=
      LP (interior_subset (KL (vK y hy)))
    let chart := (A n).chart (P n p)
    have read (y : SpaceModel) (hy : y ∈ V) :
        P n (a.symm y) ∈ chart.source ∧ chart (P n (a.symm y)) = y ∧
        ∀ t : ℝ, ((F n).nativeSharp 1).metricAt 0 (P n p) (actualAxisRepack.symm (t, y)) =
          c30rGSharpFromOriginal D Qe p 1 (actualAxisRepack.symm (t, y)) := by
      have q := register n p (a.symm y) pP (qP y hy) (a.map_target (VT hy))
      change P n (a.symm y) ∈ chart.source ∧ chart (P n (a.symm y)) = a (a.symm y) ∧
        ∀ t : ℝ, ((F n).nativeSharp 1).metricAt 0 (P n p) (actualAxisRepack.symm (t, a (a.symm y))) =
          c30rGSharpFromOriginal D Qe p 1 (actualAxisRepack.symm (t, a (a.symm y))) at q
      rwa [a.right_inv (VT hy)] at q
    have tgt (y : SpaceModel) (hy : y ∈ V) : y ∈ chart.target :=
      (read y hy).2.1 ▸ chart.map_source (read y hy).1
    have inv (y : SpaceModel) (hy : y ∈ V) : chart.symm y = P n (a.symm y) :=
      (congrArg chart.symm (read y hy).2.1.symm).trans (chart.left_inv (read y hy).1)
    have same : EqOn (c30rNativeHeight H (u n) p) ((h n : B n → ℝ) ∘ chart.symm) V := by
      intro y hy
      change u n (a.symm y) = h n (chart.symm y)
      rw [inv y hy]
      exact sameHeight n (a.symm y) (qP y hy)
    refine ⟨?_, ?_⟩
    · intro y hy
      change u n (a.symm y) ∈ Icc (-H₁) H₁
      rw [sameHeight n (a.symm y) (qP y hy)]
      exact abs_le.mp (up (a.symm y) (interior_subset (KL (vK y hy))))
    · intro y hy
      have reads := c30rTod5_the_measured_old_core_angle_is_the_actual_original_moving_angle_on_the_exact_same_height_and_metric_germ
        (A n) (F n) 1 (h n) (fun j => ((data n).2.1 j).of_le (by simp)) ((data n).2.2 0).1
        (P n p) V isOpen_ball tgt (c30rNativeHeight H (u n) p) (c30rGSharpFromOriginal D Qe p 1)
        same (fun y hy => (read y hy).2.2) y hy
      have qpaid := paid (a.symm y) (vK y hy)
      change (R n).writtenFixedComparisonAngle (fun _ => 0) (chart.symm y) ((A n).chart (chart.symm y) (chart.symm y)) = _ at reads
      rw [inv y hy] at reads
      rw [reads] at qpaid
      exact ⟨zero_lt_one.trans_le qpaid.1, qpaid.2⟩
  refine ⟨r, rp, n₀, fun y hy => (sub hy).1, ?_⟩
  exact c30rTod5_the_old_original_uniform_height_and_time_angle_supply_the_actual_cofinal_comparison_room_without_a_new_parameter_family_of_graphs
    D Qe T Tread H.actualOutside_isOpen Ts Tf p u V isOpen_ball n₀ (-H₁) H₁ M₀ (zero_le_one.trans M₁)
    (mem_ball_self rp) VT (fun n hn => (all n hn).1) (fun n hn => (all n hn).2)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_each_point_of_the_same_old_cofinal_sequence_has_its_original_maximal_limit_room_from_only_its_true_fixed_rim_angles
