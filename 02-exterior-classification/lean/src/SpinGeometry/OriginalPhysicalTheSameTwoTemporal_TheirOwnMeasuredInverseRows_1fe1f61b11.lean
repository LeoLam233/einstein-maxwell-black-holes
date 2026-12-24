import C30RSeatSpin.OriginalPhysicalTheTrueCoreAngleUsesTheFiniteReceivingRoomsThatActuallyPayItsFixedClockReserve
import C30RSeatSpin.OriginalPhysicalTheTrueFixedOuterRimPaysTheMeasuredAngleOfItsChosenLateTemporalClock

/-! The fixed annular and fixed core comparison clocks are measured
in the same real chart. Their compact weighted reserves give the
cross observer price directly, even when the Killing leg is spacelike.
This is a change of the observer of the same graph, not a change of
the graph, parameter, or physical rim. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SwitchedFlux
open scoped Topology ContDiff Manifold BoundedContinuousFunction BigOperators
noncomputable section
set_option autoImplicit false

private theorem c30rTod2_abs_true_four_slot_sum_at_most_four_times_their_common_price
    (f : Ix4→ℝ) (C : ℝ) (h : ∀ i,|f i|≤C) :
    |∑ i,f i|≤4*C := by
  calc
    _ ≤ ∑ i : Ix4, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Ix4, C := Finset.sum_le_sum (fun i _=>h i)
    _ = 4*C := by simp [Finset.sum_const,nsmul_eq_mul]

private theorem c30rTod2_true_inverse_clock_pressure_is_controlled_by_its_own_strict_floor
    (p L : ℝ) (L₀ : 0<L) (pl : L≤p) : p^(-(1/2):ℝ)≤(Real.sqrt L)⁻¹ := by
  have p₀ := L₀.trans_le pl
  rw [Real.rpow_neg p₀.le,←Real.sqrt_eq_rpow]
  exact (inv_le_inv₀ (Real.sqrt_pos.mpr p₀) (Real.sqrt_pos.mpr L₀)).mpr (Real.sqrt_le_sqrt pl)

/-- The two actual temporal covectors and their own normalized
gradient observers use only the sixteen inverse slots of the very
same tensor. The derivative parts of the reserves are not consumed. -/
theorem c30rTod2_two_true_clock_reserves_in_the_same_physical_metric_bound_the_absolute_pairing_of_their_original_unit_observers
    (G : Cov2) (z : SpaceTimeModel) (θ φ : SpaceTimeModel→ℝ)
    (a b C L a' b' C' L' : ℝ)
    (A : C30RLead14OriginalWeightedReserve G θ z a b C L)
    (A' : C30RLead14OriginalWeightedReserve G φ z a' b' C' L')
    (D : IsUnit (G z).det) :
    |chartB G z (graphActualTemporalObserver G φ z) (graphActualTemporalObserver G θ z)|≤
      16*b*C*C'/(Real.sqrt L*Real.sqrt L') := by
  let P := graphActualClockSquare G θ z
  let Q := graphActualClockSquare G φ z
  let W := graphActualTemporalObserver G φ z
  let V := graphActualTemporalObserver G θ z
  have p₀ : 0<P := A.L0.trans_le A.hL
  have q₀ : 0<Q := A'.L0.trans_le A'.hL
  have Ls := Real.sqrt_pos.mpr A.L0
  have L's := Real.sqrt_pos.mpr A'.L0
  have θp := c30rTod2_true_inverse_clock_pressure_is_controlled_by_its_own_strict_floor P L A.L0 A.hL
  have φp := c30rTod2_true_inverse_clock_pressure_is_controlled_by_its_own_strict_floor Q L' A'.L0 A'.hL
  have grad (i : Ix4) : |graphActualClockGradient G φ z i|≤4*(b*C') := by
    change |∑ j : Ix4,(G z)⁻¹ i j*graphActualClockCovector φ z j|≤_
    refine c30rTod2_abs_true_four_slot_sum_at_most_four_times_their_common_price _ _ (fun j=>?_ )
    rw [abs_mul]
    exact mul_le_mul (A.invVal i j) (A'.clockVal j) (abs_nonneg _) A.b0
  have ws (i : Ix4) : |W i|≤(Real.sqrt L')⁻¹*(4*(b*C')) := by
    change |(-Q^(-(1/2):ℝ))*graphActualClockGradient G φ z i|≤_
    rw [abs_mul,abs_neg,abs_of_nonneg (Real.rpow_nonneg q₀.le _)]
    exact mul_le_mul φp (grad i) (abs_nonneg _) (inv_nonneg.mpr L's.le)
  have f : fderiv ℝ θ z W = ∑ i : Ix4,W i*graphActualClockCovector θ z i := by
    conv_lhs => rw [←sum_smul_eAxis W]
    simp only [map_sum,map_smul,smul_eq_mul] <;> rfl
  have df : |fderiv ℝ θ z W|≤4*((Real.sqrt L')⁻¹*(4*(b*C'))*C) := by
    rw [f]
    refine c30rTod2_abs_true_four_slot_sum_at_most_four_times_their_common_price _ _ (fun i=>?_ )
    rw [abs_mul]
    exact mul_le_mul (ws i) (A.clockVal i) (abs_nonneg _)
      (mul_nonneg (inv_nonneg.mpr L's.le) (mul_nonneg (by norm_num) (mul_nonneg A.b0 A'.C0)))
  have pair := c30rLead14_actual_clock_observer_pairs_with_the_original_clock G θ z W D
  change chartB G z W V= -P^(-(1/2):ℝ)*fderiv ℝ θ z W at pair
  change |chartB G z W V|≤_
  rw [pair,abs_mul,abs_neg,abs_of_nonneg (Real.rpow_nonneg p₀.le _)]
  calc
    _ ≤ (Real.sqrt L)⁻¹*(4*((Real.sqrt L')⁻¹*(4*(b*C'))*C)) :=
      mul_le_mul θp df (abs_nonneg _) (inv_nonneg.mpr Ls.le)
    _ = _ := by field_simp [Ls.ne',L's.ne'] <;> ring

/-- A graph's true measured original rim angle transfers to the
fixed comparison clock using only its own two compact clock reserves.
The bound even holds before checking the new observer sign; the same
future orientation, when required, is provided by the original clock. -/
theorem c30rTod2_the_same_original_maximal_graph_limits_its_new_actual_rim_angle_by_the_two_compact_clock_reserves
    (G : Cov2) (z n : SpaceTimeModel) (θ φ : SpaceTimeModel→ℝ)
    (a b C L a' b' C' L' m : ℝ)
    (A : C30RLead14OriginalWeightedReserve G θ z a b C L)
    (A' : C30RLead14OriginalWeightedReserve G φ z a' b' C' L')
    (D : IsUnit (G z).det) (S : (G z).transpose=G z)
    (J : SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (F : ∀ a b,chartB G z a b=graphMinkowskiPair (J a) (J b))
    (nn : chartB G z n n= -1)
    (m₀ : 0≤m)
    (rim : -chartB G z n (graphActualTemporalObserver G φ z)∈Ioc 0 m) :
    -chartB G z n (graphActualTemporalObserver G θ z)≤
      2*m*(16*b*C*C'/(Real.sqrt L*Real.sqrt L')) := by
  let W := graphActualTemporalObserver G φ z
  let V := graphActualTemporalObserver G θ z
  let g := chartB G z
  let E := 16*b*C*C'/(Real.sqrt L*Real.sqrt L')
  have sym (a b : SpaceTimeModel) : g a b=g b a :=
    c30rLead14_written_symm_of_same_matrix G z a b
      (fun i k=>(congrArg (fun X : Matrix Ix4 Ix4 ℝ=>X i k) S).symm)
  have wU : g W W= -1 := actualGraph_temporalObserver_unit G φ z D (A'.L0.trans_le A'.hL)
  have vU : g V V= -1 := actualGraph_temporalObserver_unit G θ z D (A.L0.trans_le A.hL)
  have bnd : |g W V|≤E :=
    c30rTod2_two_true_clock_reserves_in_the_same_physical_metric_bound_the_absolute_pairing_of_their_original_unit_observers
      G z θ φ a b C L a' b' C' L' A A' D
  have ep : 0≤E := (abs_nonneg _).trans bnd
  have NZ : -g V W≠0 := by
    intro H'
    have A₁ : graphMinkowskiPair (J V) (J V)<0 := by rw [←F,vU]; norm_num
    have A₂ : graphMinkowskiPair (J W) (J W)<0 := by rw [←F,wU]; norm_num
    have o : graphMinkowskiPair (J V) (J W)=0 := by
      rw [←F]
      linarith only [H']
    exact c30rTod5_written_timelike_pair_does_not_vanish (J V) (J W) A₁ A₂ o
  by_cases vW : 0< -g V W
  · have hb : -g V W≤E := by
      have h : g W V≤0 := by rw [sym W V]; linarith only [vW]
      rw [sym V W,←abs_of_nonpos h]
      exact bnd
    exact (c30rTod5_the_same_original_unit_graph_normal_transfers_its_native_rim_angle_to_the_fixed_future_observer
      G z n W V S J F nn wU vU rim.1 vW).2.trans
      (mul_le_mul (mul_le_mul_of_nonneg_left rim.2 (by norm_num)) hb vW.le (mul_nonneg (by norm_num) m₀))
  · have vw' : 0< -g (-V) W := by
      simp only [map_neg,_root_.neg_apply,neg_neg]
      exact lt_of_le_of_ne (by linarith only [not_lt.mp vW]) (fun Z=>NZ (by linarith only [Z]))
    have vU' : g (-V) (-V)= -1 := by simpa only [map_neg,_root_.neg_apply,neg_neg] using vU
    have h := (c30rTod5_the_same_original_unit_graph_normal_transfers_its_native_rim_angle_to_the_fixed_future_observer
      G z n W (-V) S J F nn wU vU' rim.1 vw').1
    change 1≤ -g n (-V) at h
    rw [map_neg,neg_neg] at h
    change -g n V≤2*m*E
    exact (show -g n V≤0 by linarith only [h]).trans (mul_nonneg (mul_nonneg (by norm_num) m₀) ep)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod2_two_true_clock_reserves_in_the_same_physical_metric_bound_the_absolute_pairing_of_their_original_unit_observers
#print axioms EMClassification.Tod4.c30rTod2_the_same_original_maximal_graph_limits_its_new_actual_rim_angle_by_the_two_compact_clock_reserves
