import C30RSeatSpin.OriginalPhysicalEveryLateOldPositivePageRetainsOnlyTheSameFixedLogarithmicFrontierLayersR2
import C30RTod5TheFixedOriginalRimItselfPaysOneUniformTrueAmbientReserveInEveryLaterActualOldNativeSolverAtlasR2
import C30RTod5TheTrueOldComparisonClockOnlyNeedsItsStrictPhysicalPressureAndFutureSignAtTheSameRetainedOrbitCenter
import C30RTod5EveryFixedTrueOldRimAndItsBufferAreCoveredByOneFiniteCollectionOfOriginalReceivingCentersAndCompactLargerNativeRoomsR2
import C30RTod5OneFixedTrueReceivingAtlasAtTheOldRimPaysTheSameInteriorMaximalAngleWithoutCenteringEveryChartAtItsMovingTestPointR2
import C30RTod5TheSameActuallyNormalizedSharpZerosPayAllCofinalADMInputsWithoutChangingPhysicalShift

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
/-- On a fixed comparison cut of the original quotient, the actual matched
stationary time is temporal in the original metric. Choose one buffered
receiving cover and its ambient weights on that original physical compact,
before picking a late fill. Exact native chart registration then transports
these very weights into every retained positive page. The only graph angle
prices entering the estimate are those on the chosen genuine old rim layers. -/
theorem c30rTod5_one_fixed_original_comparison_core_and_its_true_logarithmic_rims_pay_the_same_uniform_old_graph_angle_in_every_later_registered_positive_page
    (N : RestActualOriginalPhysicalEndReceipt H τ) (Qe : ActualNormalizedErnstPotentials H)
    (T : M → ℝ) (Tread : ∀ p : H.actualOutsideOpen,
      N.product.symm p = (T p.val, H.actualOrbitProjection p))
    (out : IsOpen H.outside) (Ts : ContMDiffOn STModel RModel ∞ T H.outside)
    (Tf : ∀ p ∈ H.outside, ∀ v : TVec p, FutureCausal H.g H.timeDirection p v →
      0 < actualStationaryRealTangent (mfderiv STModel RModel T p v))
    {I : Type*} [Fintype I] {Y : I → Type*} [∀ i, TopologicalSpace (Y i)]
    (e : ∀ i, OpenPartialHomeomorph (C30RBase H) (ℝ × Y i)) (s : I → ℝ)
    (high : ∀ i, IsClosed {q : C30RBase H | q ∈ (e i).source ∧ s i ≤ (e i q).1})
    (compact : IsCompact (c30rTod5SameOriginalCut e s)) :
    letI := H.actualOrbitChartedSpace
    letI := H.actualOrbitIsManifold
    let K := c30rTod5SameOriginalCut e s
    ∃ B : Set (C30RBase H), IsCompact B ∧ K ⊆ interior B ∧
    ∀ h₀ rim : ℝ, 0 ≤ h₀ → 1 ≤ rim → ∃ A₀ : ℝ, 1 ≤ A₀ ∧
    ∀ {D : Type uD} [TopologicalSpace D] [T2Space D] [CompactSpace D]
      [PreconnectedSpace D] [Nonempty D] [ChartedSpace SpaceModel D] [IsManifold CutModel ∞ D],
    ∀ (P : OpenPartialHomeomorph (C30RBase H) D) (BP : B ⊆ P.source)
      (A : ActualSpatialMetricAtlas D) (F : C30RTod5ActualSameFillingSharpFamily A)
      (C : C30RTod5PhysicalFutureAffineColumn A F 1) (u : D →ᵇ ℝ) (base : D)
      (zero : C30RTod5ActualNormalizedSharpZero F base 1 u)
      (AC : ∀ p, ContMDiffOn 𝓘(ℝ, SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
      (register : ∀ p q, p ∈ B → q ∈ B → q ∈ (extChartAt CutModel p).source →
        let a := extChartAt CutModel p
        P q ∈ (A.chart (P p)).source ∧ A.chart (P p) (P q) = a q ∧
        ∀ t : ℝ, (F.nativeSharp 1).metricAt 0 (P p) (actualAxisRepack.symm (t, a q)) =
          c30rGSharpFromOriginal N Qe p 1 (actualAxisRepack.symm (t, a q)))
      (height : ∀ q ∈ B, |u (P q)| ≤ h₀)
      (Lor : ∀ p y, y ∈ (A.chart p).target → ∃ J : SpaceTimeModel ≃L[ℝ] SpaceTimeModel,
        ∀ a b, actualFillingPair4 (F.G 1 p y) a b = graphMinkowskiPair (J a) (J b))
      (initial : ∃ p : D,
        let y := A.chart p p
        let G := (F.nativeSharp 1).metricAt 0 p
        let z := actualFillingNativeADMRead p y
        let W := actualAxisRepack.symm ((1 : ℝ), C.v p y)
        chartB G z (eAxis 0) (eAxis 0) < 0 ∧ chartB G z W (eAxis 0) < 0),
      let uc := (F.the_same_normalized_sharp_zero_pays_every_native_room_input base 1 u AC zero).2.1
      let hp := (F.the_same_normalized_sharp_zero_pays_every_native_room_input base 1 u AC zero).2.2 0
      let R := (F.nativeSharp 1).registerSameHeight 0 u (fun j => (uc j).of_le (by simp)) hp.1
      (∀ (i : I) (y : Y i), (s i, y) ∈ (e i).target → (e i).symm (s i, y) ∈ K →
        let p := P ((e i).symm (s i, y))
        R.writtenFixedComparisonAngle (fun _ => 0) p (A.chart p p) ≤ rim) →
      ∀ q ∈ K, R.writtenFixedComparisonAngle (fun _ => 0) (P q) (A.chart (P q) (P q)) ∈ Icc 1 A₀ := by
  classical
  letI := H.actualOrbitChartedSpace
  letI := H.actualOrbitIsManifold
  intro K
  let Q := C30RBase H
  obtain ⟨J, r, B, BC, _, _, rp, buf, cover⟩ :=
    c30rTod5_every_fixed_old_rim_has_one_finite_original_receiving_atlas_whose_entire_larger_buffers_lie_in_one_original_compact
      K (univ : Set Q) compact isOpen_univ (subset_univ _)
  let j := ↥J
  let center : j → Q := fun i => i.val.val
  let a (i : j) := extChartAt CutModel (center i)
  let room (i : j) := ball (a i (center i)) (2 * r i.val)
  let box (i : j) := closedBall (a i (center i)) (r i.val)
  have roomData (i : j) (y : SpaceModel) (h : y ∈ room i) :
      y ∈ (a i).target ∧ (a i).symm y ∈ B := by
    have hc : y ∈ closedBall (a i (center i)) (2 * r i.val) := ball_subset_closedBall h
    exact ⟨(buf i.val i.property).1 hc, (buf i.val i.property).2 ⟨y, hc, rfl⟩⟩
  have boxIn (i : j) : box i ⊆ room i :=
    closedBall_subset_ball (by linarith only [rp i.val])
  have KB : K ⊆ interior B := by
    intro q hq
    obtain ⟨k, kj, qs, y⟩ := cover q hq
    let i : j := ⟨k, kj⟩
    let V := (a i).source ∩ (a i) ⁻¹' room i
    have Vo : IsOpen V := (continuousOn_extChartAt (I := CutModel) (center i)).isOpen_inter_preimage
      (isOpen_extChartAt_source (I := CutModel) (center i)) isOpen_ball
    have VB : V ⊆ B := by
      intro z hz
      have zB := (roomData i (a i z) hz.2).2
      rwa [(a i).left_inv hz.1] at zB
    have qV : q ∈ V := ⟨qs, boxIn i (ball_subset_closedBall y)⟩
    exact interior_maximal VB Vo qV
  refine ⟨B, BC, KB, ?_⟩
  intro h₀ rim hh rim₁
  let c : ℝ := h₀ + 1
  let sigma : M → ℝ := fun x => T x + c
  have sg : ContMDiffOn STModel RModel ∞ sigma H.outside := Ts.add contMDiffOn_const
  have sf : ∀ x ∈ H.outside, ∀ v : TVec x, FutureCausal H.g H.timeDirection x v →
      0 < actualStationaryRealTangent (mfderiv STModel RModel sigma x v) := by
    intro x hx v hv
    have dx := (Ts.contMDiffAt (out.mem_nhds hx)).mdifferentiableAt (by simp)
    let shift : ℝ → ℝ := fun a => a + c
    have hs : HasFDerivAt shift (ContinuousLinearMap.id ℝ ℝ) (T x) := (hasFDerivAt_id (T x)).add_const c
    have equal := mfderiv_comp_apply (I := STModel) (I' := RModel) (I'' := RModel) x
      hs.differentiableAt.mdifferentiableAt dx v
    rw [hs.hasMFDerivAt.mfderiv] at equal
    change mfderiv STModel RModel sigma x v = mfderiv STModel RModel T x v at equal
    rw [equal]
    exact Tf x hx v hv
  let θ := c30rTod5TrueComparisonClock (fun _ : SpaceModel => 0) c
  have θsame (q : Q) : sigma ∘ c30rSourceRoom N q = θ := by
    funext z
    change T (c30rSourceRoom N q z) + c = axisRead 0 z - 0 + c
    rw [c30rTod5_the_same_matched_original_product_reads_its_own_true_affine_time_in_each_unchanged_four_dimensional_room N T Tread q z, sub_zero]
  have stay (q : Q) (z : SpaceTimeModel) : c30rSourceRoom N q z ∈ H.outside :=
    (N.product ((actualAxisRepack z).1, (extChartAt CutModel q).symm (actualAxisRepack z).2)).property
  have localData (i : j) (y : SpaceModel) (hy : y ∈ box i) (t : ℝ) (_ : t ∈ Icc (-h₀) h₀) :
      let z := actualAxisRepack.symm (t, y)
      c30rInsideSource H (center i) z ∧ c30rSourceRoom N (center i) z ∈ H.outside := by
    dsimp only
    refine ⟨?_, stay (center i) _⟩
    change (actualAxisRepack (actualAxisRepack.symm (t, y))).2 ∈ (a i).target
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact (roomData i y (boxIn i hy)).1
  obtain ⟨ka, kb, E, L, ap, bp, ep, lp, reserve⟩ :=
    c30rTod5_one_actual_fixed_original_stationary_rim_produces_the_full_weighted_reserve_for_all_its_later_registered_solver_germs
      N Qe center box (fun _ => isCompact_closedBall _ _) H.outside out sigma sg sf h₀ localData
  let U := 2 * h₀ + 1
  let cost := c30rLead14OriginalWeightedConstant ka kb E L * (U^2 + U)
  let denom := (3 / 32 : ℝ) * (L^((1/2 : ℝ)))^2
  let β := 8 + (cost + 1) / denom
  have U₁ : 1 ≤ U := by dsimp only [U]; linarith only [hh]
  have dp : 0 < denom := mul_pos (by norm_num) (sq_pos_of_pos (Real.rpow_pos_of_pos lp _))
  have co : 0 ≤ cost := mul_nonneg
    (c30rLead14_original_graph_universal_weight_constant_nonnegative ka kb E L ap bp ep lp)
    (add_nonneg (sq_nonneg _) (zero_le_one.trans U₁))
  have β₈ : 8 ≤ β := le_add_of_nonneg_right (div_nonneg (add_nonneg co zero_le_one) dp.le)
  have consume : cost < (3/32 : ℝ) * β * (L^((1/2 : ℝ)))^2 := by
    have t : denom * β = denom * 8 + cost + 1 := by dsimp only [β]; field_simp [dp.ne'] <;> ring
    rw [show (3/32 : ℝ) * β * (L^((1/2 : ℝ)))^2 = denom * β by dsimp only [denom]; ring, t]
    linarith only [dp]
  let A₀ := Real.exp (Real.log (max 2 rim) + β * (Real.log U - Real.log 1))
  have A₁ : 1 ≤ A₀ := by
    apply Real.one_le_exp
    rw [Real.log_one, sub_zero]
    exact add_nonneg (Real.log_nonneg (rim₁.trans (le_max_right _ _)))
      (mul_nonneg ((show (0 : ℝ) ≤ 8 by norm_num).trans β₈) (Real.log_nonneg U₁))
  refine ⟨A₀, A₁, ?_⟩
  intro D _ _ _ _ _ _ _ P BP A F C u base zero AC register height Lor initial uc hp R paid
  let K' : Set D := P '' K
  let V' : Set D := P '' interior B
  have K'V' : K' ⊆ V' := image_mono KB
  have V'o : IsOpen V' := P.isOpen_image_of_subset_source isOpen_interior (interior_subset.trans BP)
  obtain ⟨K'c, _, atRim⟩ :=
    c30rTod5_the_actual_retained_positive_page_has_no_comparison_frontier_except_its_own_original_fixed_logarithmic_layers
      e s high P compact (KB.trans (interior_subset.trans BP))
  have boundRim (p : D) (hp : p ∈ K' \ interior K') :
      R.writtenFixedComparisonAngle (fun _ => 0) p (A.chart p p) ≤ rim := by
    have pF : p ∈ frontier K' := ⟨subset_closure hp.1, hp.2⟩
    obtain ⟨i, y, hy, hyK, same⟩ := atRim p pF
    rw [same]
    exact paid i y hy hyK
  let w : D → ℝ := fun _ => 0
  have wc (p : D) : ContDiffOn ℝ ∞ (w ∘ (A.chart p).symm) (A.chart p).target := contDiffOn_const
  have clockCenter : ∀ p ∈ V',
      let y := A.chart p p
      let z := actualFillingNativeADMRead p y
      let G := (F.nativeSharp 1).metricAt 0 p
      let θ' := c30rTod5TrueComparisonClock (w ∘ (A.chart p).symm) c
      0 < graphActualClockSquare G θ' z ∧
        0 < fderiv ℝ θ' z (actualAxisRepack.symm (1, C.v p y)) := by
    rintro p ⟨q, hq, rfl⟩
    let y := A.chart (P q) (P q)
    let z := actualFillingNativeADMRead (P q) y
    let G := (F.nativeSharp 1).metricAt 0 (P q)
    have qB := interior_subset hq
    obtain ⟨_, read, gt⟩ := register q q qB qB (mem_extChartAt_source q)
    have yread : y = (extChartAt CutModel q) q := read
    have matchG : G z = c30rGSharpFromOriginal N Qe q 1 z := by
      simpa only [z, yread, actualFillingNativeADMRead] using gt 0
    have zz : c30rInsideSource H q z := by
      change (actualAxisRepack z).2 ∈ (extChartAt CutModel q).target
      rw [show (actualAxisRepack z).2 = y from congrArg Prod.snd (actualAxisRepack.apply_symm_apply (0, y)), yread]
      exact (extChartAt CutModel q).map_source (mem_extChartAt_source q)
    have orig := c30rTod5_the_unchanged_actual_rim_room_supplies_its_real_smooth_metric_and_strict_clock_pressure_on_its_whole_original_open_buffer
      N Qe q H.outside out sigma sg sf
    have pos := (orig.2.2.2.1 z ⟨zz, stay q z⟩).2.2
    rw [θsame q] at pos
    constructor
    · change 0 < graphActualClockSquare G θ z
      unfold graphActualClockSquare graphActualClockGradient at pos ⊢
      rw [matchG]
      exact pos
    · change 0 < fderiv ℝ θ z (actualAxisRepack.symm (1, C.v (P q) y))
      have f : θ = fun x => axisRead (0 : Ix4) x + c := by
        funext x
        simp only [θ, c30rTod5TrueComparisonClock, sub_zero]
      rw [f, ((axisRead (0 : Ix4)).hasFDerivAt.add_const c).fderiv]
      change 0 < (actualAxisRepack (actualAxisRepack.symm (1, C.v (P q) y))).1
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact zero_lt_one
  have time := c30rTod5_a_true_comparison_clock_keeps_its_positive_pressure_and_future_sign_in_every_old_native_solver_chart_if_paid_at_its_same_center
    A F 1 c C w wc V' clockCenter
  have ambient : ∀ p ∈ interior K', ∃ p₀ : D, p ∈ (A.chart p₀).source ∧
      let y := A.chart p₀ p
      let G := (F.nativeSharp 1).metricAt 0 p₀
      let θ' := c30rTod5TrueComparisonClock (w ∘ (A.chart p₀).symm) c
      let v := (u : D → ℝ) ∘ (A.chart p₀).symm
      C30RLead14OriginalWeightedReserve G θ' (actualGraphTiltedRepackImmersion v y) ka kb E L := by
    intro x hx
    obtain ⟨q, qK, rfl⟩ := interior_subset hx
    obtain ⟨k, kj, qS, qr⟩ := cover q qK
    let i : j := ⟨k, kj⟩
    let y := a i q
    have qB : q ∈ B := interior_subset (KB qK)
    have pB : center i ∈ B := interior_subset (KB i.val.property)
    obtain ⟨su, read, _⟩ := register (center i) q pB qB qS
    have ybox : y ∈ box i := ball_subset_closedBall qr
    let O : Set SpaceTimeModel := {z | (actualAxisRepack z).2 ∈ room i}
    have Oo : IsOpen O := isOpen_ball.preimage (continuous_snd.comp actualAxisRepack.continuous)
    let z := actualAxisRepack.symm (u (P q), y)
    have zo : z ∈ O := by
      change (actualAxisRepack (actualAxisRepack.symm (u (P q), y))).2 ∈ room i
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact boxIn i ybox
    let G := (F.nativeSharp 1).metricAt 0 (P (center i))
    have matchG : EqOn (c30rGSharpFromOriginal N Qe (center i) 1) G O := by
      intro z hz
      let v := (actualAxisRepack z).2
      let b := (a i).symm v
      have vb := roomData i v hz
      have got := (register (center i) b pB vb.2 ((a i).map_target vb.1)).2.2 (actualAxisRepack z).1
      change G (actualAxisRepack.symm ((actualAxisRepack z).1, a i b)) =
        c30rGSharpFromOriginal N Qe (center i) 1 (actualAxisRepack.symm ((actualAxisRepack z).1, a i b)) at got
      rwa [show a i b = v from (a i).right_inv vb.1, show ((actualAxisRepack z).1, v) = actualAxisRepack z from Prod.eta _, ContinuousLinearEquiv.symm_apply_apply, eq_comm] at got
    have eqclock : EqOn (sigma ∘ c30rSourceRoom N (center i)) θ O := fun _ _ => congrFun (θsame _) _
    have est := reserve i y ybox (u (P q)) (abs_le.mp (height q qB)) G θ O Oo zo matchG eqclock
    have column : A.chart (P (center i)) (P q) = y := read
    have readY : (A.chart (P (center i))).symm y = P q :=
      (congrArg (A.chart (P (center i))).symm column.symm).trans ((A.chart (P (center i))).left_inv su)
    refine ⟨P (center i), su, ?_⟩
    change C30RLead14OriginalWeightedReserve G θ
      (actualGraphTiltedRepackImmersion ((u : D → ℝ) ∘ (A.chart (P (center i))).symm)
        (A.chart (P (center i)) (P q))) ka kb E L
    rw [column]
    change C30RLead14OriginalWeightedReserve G θ
      (actualAxisRepack.symm (u ((A.chart (P (center i))).symm y), y)) ka kb E L
    rw [readY]
    exact est
  have top : ∀ p ∈ K', u p - w p + c ≤ U := by
    rintro p ⟨q, hq, rfl⟩
    have hh := (abs_le.mp (height q (interior_subset (KB hq)))).2
    change u (P q) - 0 + (h₀ + 1) ≤ 2 * h₀ + 1
    linarith only [hh]
  have cap := c30rTod5_the_actual_sharp_maximal_graph_uses_its_own_rim_and_a_fixed_receiving_atlas_to_pay_its_interior_measured_angle
    A F 1 C u w continuous_const uc wc hp.1 hp.2 Lor initial
    K' V' K'c V'o K'V' c ka kb E L U β 1 rim ap bp ep lp β₈ zero_lt_one rim₁ consume time
    top (fun p hp _ => boundRim p hp) ambient
  intro q qK
  apply cap (P q) ⟨q, qK, rfl⟩
  have hh := (abs_le.mp (height q (interior_subset (KB qK)))).1
  change 1 ≤ u (P q) - 0 + (h₀ + 1)
  linarith only [hh]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_one_fixed_original_comparison_core_and_its_true_logarithmic_rims_pay_the_same_uniform_old_graph_angle_in_every_later_registered_positive_page
