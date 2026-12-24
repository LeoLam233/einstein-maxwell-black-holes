import C30RTod5ActualOriginalSharpOpenRoomHasEveryWrittenLorentzColumn
import C30RTod5TheActualJoinedTemporalCapUsesItsOwnOriginalClockForTheMovingLimitR3
import C30RTod5TheOriginalUnchangedStationaryRimPullbackPaysItsExactSmoothMetricItsTrueComparisonPressureAndTheAffineRightTime

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.RestHarmonic Tod3.StationaryRicci Tod3.StationaryTransform
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  {H : ClassificationInput (M := M) (S := S)} {τ : ℝ}

private theorem c30rTod5_original_old_tube_reads_every_time_from_its_literal_zero_spatial_row
    (y : SpaceModel) (h : ℝ) :
    actualAxisRepack.symm (0, y) + h • eAxis 0 = actualAxisRepack.symm (h, y) := by
  apply actualAxisRepack.injective
  rw [map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply, actual_axisRepack_axis0]
  exact Prod.ext (by simp) (by simp)

set_option maxHeartbeats 0 in
/-- Once the true old finite graphs carry uniform height and angle on one
original room, they meet exactly the observer-room input of the original
cofinal maximal limit. The open parameter body is the genuine sharp
denominator room on the same old spacetime, not an extension of the finite
solvers. Only those solvers' value at the true old parameter 1 is used. -/
theorem c30rTod5_the_old_original_uniform_height_and_time_angle_supply_the_actual_cofinal_comparison_room_without_a_new_parameter_family_of_graphs
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Qe : ActualNormalizedErnstPotentials H)
    (T : M → ℝ) (Tread : ∀ p : H.actualOutsideOpen,
      D.product.symm p = (T p.val, H.actualOrbitProjection p))
    (out : IsOpen H.outside) (Ts : ContMDiffOn STModel RModel ∞ T H.outside)
    (Tf : ∀ p ∈ H.outside, ∀ v : TVec p, FutureCausal H.g H.timeDirection p v →
      0 < actualStationaryRealTangent (mfderiv STModel RModel T p v))
    (p : C30RBase H) (u : ℕ → (C30RBase H) → ℝ) (V : Set SpaceModel) (Vo : IsOpen V)
    (N : ℕ) (lo hi A₀ : ℝ) (A₀p : 0 ≤ A₀) :
    letI := H.actualOrbitChartedSpace
    let x := c30rModelCenter H p
    let w := fun n => c30rNativeHeight H (u n) p
    let G := fun s => c30rGSharpFromOriginal D Qe p s
    x ∈ V → V ⊆ (extChartAt CutModel p).target →
    (∀ n ≥ N, ∀ y ∈ V, w n y ∈ Icc lo hi) →
    (∀ n ≥ N, ∀ y ∈ V,
      let z := actualGraphTiltedRepackImmersion (w n) y
      let ν := stationaryGraphNormalCoord (G 1) (actualGraphVerticalPhysicalSlope (w n)) z
      let a := -chartB (G 1) z ν (graphActualTemporalObserver (G 1) (axisRead 0) z)
      0 < a ∧ a ≤ A₀) →
    Nonempty (C30RTod5SharpCoreComparisonOrbitRoom G (fun _ => 1) w 1 x V N) := by
  letI := H.actualOrbitChartedSpace
  letI := H.actualOrbitIsManifold
  intro x w G xV Vt height angle
  let Raw := c30rTod5ActualOpenRawSharpRoom D Qe p
  let F : ℝ × SpaceModel → ℝ × SpaceTimeModel := fun q => (q.1, actualAxisRepack.symm (0, q.2))
  let U := (Prod.snd ⁻¹' V) ∩ F ⁻¹' Raw
  have fc : Continuous F := continuous_fst.prodMk (actualAxisRepack.symm.continuous.comp
    (continuous_const.prodMk continuous_snd))
  obtain ⟨ro, js, real⟩ := c30rTod5_the_original_open_sharp_parameter_room_is_one_full_native_Lorentz_chart_family D Qe p
  have Uo : IsOpen U := (Vo.preimage continuous_snd).inter (ro.preimage fc)
  have atOne : (1, x) ∈ U := by
    refine ⟨xV, ?_⟩
    change c30rInsideSource H p (actualAxisRepack.symm (0, x)) ∧ (1 : ℝ) + 1 ≠ 0 ∧
        0 < c30rDataDen (1, c30rOldData D Qe p (actualAxisRepack.symm (0, x))) ∧
        0 < c30rDataRealD (1, c30rOldData D Qe p (actualAxisRepack.symm (0, x)))
    refine ⟨?_, by norm_num, by simp [c30rDataDen, c30rSourceLambda], by simp [c30rDataRealD]⟩
    change (actualAxisRepack (actualAxisRepack.symm (0, x))).2 ∈ (extChartAt CutModel p).target
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact Vt xV
  have atSpace (y : SpaceModel) (hy : y ∈ V) : c30rInsideSource H p (actualAxisRepack.symm (0, y)) := by
    change (actualAxisRepack (actualAxisRepack.symm (0, y))).2 ∈ (extChartAt CutModel p).target
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact Vt hy
  have se (y : SpaceModel) (hy : y ∈ V) (h : ℝ) :
      c30rOldData D Qe p (actualAxisRepack.symm (h, y)) =
        c30rOldData D Qe p (actualAxisRepack.symm (0, y)) := by
    let z := actualAxisRepack.symm ((0 : ℝ), y)
    let m := c30rSourceRoom D p z
    have hz : c30rInsideSource H p z := atSpace y hy
    have hm : m ∈ H.outside := (D.product (_, _)).property
    rw [← c30rTod5_original_old_tube_reads_every_time_from_its_literal_zero_spatial_row y h]
    unfold c30rOldData
    rw [c30rSourceMetricFlow D p z hz h, c30rSourceRoomFlow D p z h,
      Qe.aFlow m hm h, Qe.bFlow m hm h, Qe.twistFlow m hm h]
  let C : Set (ℝ × SpaceTimeModel) := (fun z : ℝ × SpaceTimeModel => (z.1, (actualAxisRepack z.2).2)) ⁻¹' U
  have take : C ⊆ Raw := by
    rintro ⟨s, z⟩ hu
    let y := (actualAxisRepack z).2
    have hy : y ∈ V := hu.1
    have h₀ : (s, actualAxisRepack.symm (0, y)) ∈ Raw := hu.2
    have shift : z = actualAxisRepack.symm ((actualAxisRepack z).1, y) := (actualAxisRepack.symm_apply_apply z).symm
    change c30rInsideSource H p z ∧ 1 + s ≠ 0 ∧
       0 < c30rDataDen (s, c30rOldData D Qe p z) ∧ 0 < c30rDataRealD (s, c30rOldData D Qe p z)
    rw [show c30rOldData D Qe p z = c30rOldData D Qe p (actualAxisRepack.symm (0, y)) from
      (congrArg (c30rOldData D Qe p) shift).trans (se y hy _)]
    exact ⟨Vt hy, h₀.2.1, h₀.2.2⟩
  have symStat : ∀ q ∈ U, ∀ h : ℝ,
      G q.1 (actualAxisRepack.symm (0, q.2)) = G q.1 (actualAxisRepack.symm (h, q.2)) := by
    intro q hq h
    let z := actualAxisRepack.symm ((0 : ℝ), q.2)
    have e := (c30rTrueSourceScalarFlow D Qe p z (atSpace q.2 hq.1) h q.1).2
    rw [← c30rTod5_original_old_tube_reads_every_time_from_its_literal_zero_spatial_row q.2 h]
    exact e.symm
  let z₀ := actualAxisRepack.symm ((0 : ℝ), x)
  have zx : c30rInsideSource H p z₀ := atSpace x xV
  have xo : c30rSourceRoom D p z₀ ∈ H.outside := (D.product (_, _)).property
  have phys := c30rTod5_the_unchanged_actual_rim_room_supplies_its_real_smooth_metric_and_strict_clock_pressure_on_its_whole_original_open_buffer
    D Qe p H.outside out T Ts Tf
  have sq := (phys.2.2.2.1 z₀ ⟨zx, xo⟩).2.2
  have tr : T ∘ c30rSourceRoom D p = axisRead (0 : Ix4) :=
    funext (c30rTod5_the_same_matched_original_product_reads_its_own_true_affine_time_in_each_unchanged_four_dimensional_room D T Tread p)
  rw [tr, c30rLead14_written_time_axis_square_is_the_true_inverse_slot] at sq
  exact c30rTod5_the_true_joined_temporal_cap_and_its_own_weighted_angles_produce_the_original_native_observer_room
    G (fun _ => 1) w 1 x V V Vo (by intro y hy; exact hy) N U Uo atOne
    (fun _ h => h.1) 0 lo hi A₀ A₀p (fun i j => (js i j).mono take)
    (fun z h => by
      obtain ⟨det, sym, J, jr⟩ := real z (take h)
      refine ⟨det, sym, J, ?_⟩
      intro a b
      have swap : graphMinkowskiPair (J a) (J b) = graphMinkowskiPair (J b) (J a) := by
        unfold graphMinkowskiPair
        simp only [mul_comm]
      rw [swap, ← jr b a, chartB_eval]
      unfold actualFillingPair4
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring) symStat (neg_pos.mp sq) height
    (fun n hn y hy => angle n hn y hy.1)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_old_original_uniform_height_and_time_angle_supply_the_actual_cofinal_comparison_room_without_a_new_parameter_family_of_graphs
