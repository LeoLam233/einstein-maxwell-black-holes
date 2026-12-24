import C30RSeatSpin.OriginalPhysicalTheTwoSameTrueTemporalClocksOnTheFixedCompactRimDirectlyBoundItsMeasuredNormalWithoutExtraJetReserve

/-! The actual finite-end time hand is a reversal of the very same
affine clock, not an additional measured time function. Its normalized
observer has the identical absolute pairing. This absolute pairing
already controls the other genuine reference clock on the physical
compact window, with no extra choice of the unit normal's sign. -/
namespace EMClassification.Tod4
open Set Function Filter Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel

theorem c30rTod2_the_true_unit_time_hand_of_the_original_clock_changes_only_the_sign_of_its_observer_and_not_the_actual_measured_angle
    (G : Cov2) (α : E→ℝ) (z n : E) (s : ℝ) (hα : DifferentiableAt ℝ α z) (ss : s^2=1) :
    let β := fun a=>s*α a
    graphActualClockSquare G β z=graphActualClockSquare G α z ∧
    graphActualTemporalObserver G β z=s • graphActualTemporalObserver G α z ∧
    |chartB G z n (graphActualTemporalObserver G β z)|=|chartB G z n (graphActualTemporalObserver G α z)| := by
  intro β
  have cov (i : Ix4) : graphActualClockCovector β z i=s*graphActualClockCovector α z i := by
    change fderiv ℝ β z (eAxis i)=s*fderiv ℝ α z (eAxis i)
    rw [(hα.hasFDerivAt.const_mul s).fderiv]
    rfl
  have grad : graphActualClockGradient G β z=s • graphActualClockGradient G α z := by
    ext i
    change (∑ j : Ix4,((G z)⁻¹) i j *graphActualClockCovector β z j)=
      s*(∑ j : Ix4,((G z)⁻¹) i j *graphActualClockCovector α z j)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _=>?_ )
    rw [cov]
    ring
  have square : graphActualClockSquare G β z=graphActualClockSquare G α z := by
    unfold graphActualClockSquare
    apply congrArg Neg.neg
    refine Finset.sum_congr rfl (fun i _=>?_ )
    rw [cov,grad]
    change (s*graphActualClockCovector α z i)*(s*(graphActualClockGradient G α z) i)=
      graphActualClockCovector α z i*(graphActualClockGradient G α z) i
    calc
      _=s^2*(graphActualClockCovector α z i*(graphActualClockGradient G α z) i) := by ring
      _=_ := by rw [ss,one_mul]
  have g : graphActualTemporalObserver G β z=s • graphActualTemporalObserver G α z := by
    unfold graphActualTemporalObserver
    rw [square,grad,smul_comm]
  have p : |s|=1 := by
    have sq : |s|^2=1 := (sq_abs s).trans ss
    rcases mul_eq_zero.mp (show (|s|-1)*(|s|+1)=0 by nlinarith only [sq]) with h|h
    · linarith only [h]
    · linarith only [h,abs_nonneg s]
  refine ⟨square,g,?_⟩
  rw [g,map_smul,smul_eq_mul,abs_mul,p,one_mul]

theorem c30rTod2_the_actual_compact_bridge_of_two_real_temporal_clocks_consumes_the_unsigned_native_angle_on_the_same_unit_normal
    (B : ℝ→Cov2) (β θ : E→ℝ)
    (K : Set (ℝ×E)) (Kc : IsCompact K) (W : Set (ℝ×E)) (KW : K⊆W)
    (O : Set E) (Oo : IsOpen O) (proj : MapsTo Prod.snd W O)
    (Bc : ∀ i j,ContDiffOn ℝ ∞ (fun z : ℝ×E=>B z.1 z.2 i j) W)
    (Bd : ∀ z∈W,(B z.1 z.2).det≠0)
    (bc : ContDiffOn ℝ 2 β O) (tc : ContDiffOn ℝ 2 θ O)
    (sym : ∀ z∈K,(B z.1 z.2).transpose=B z.1 z.2)
    (Lor : ∀ z∈K,∃ J : E≃L[ℝ]E,∀ a b,chartB (B z.1) z.2 a b=graphMinkowskiPair (J a) (J b))
    (bp : ∀ z∈K,0<graphActualClockSquare (B z.1) β z.2)
    (tp : ∀ z∈K,0<graphActualClockSquare (B z.1) θ z.2)
    (m : ℝ) (m₀ : 0≤m) :
    ∃ T≥0,∀ z∈K,∀ n : E,
      chartB (B z.1) z.2 n n= -1 →
      |chartB (B z.1) z.2 n (graphActualTemporalObserver (B z.1) β z.2)|≤m →
      |chartB (B z.1) z.2 n (graphActualTemporalObserver (B z.1) θ z.2)|≤T := by
  obtain ⟨T,T₀,bound⟩ :=
    c30rTod2_the_same_two_actual_temporal_clock_fields_on_a_compact_true_room_bound_the_moving_normal_angle_without_a_weighted_jet_reserve
      B β θ K Kc W KW O Oo proj Bc Bd bc tc sym Lor bp tp m m₀
  refine ⟨T,T₀,?_⟩
  intro z Z n nn cap
  let o := graphActualTemporalObserver (B z.1) β z.2
  let g := chartB (B z.1) z.2
  have unit : g o o = -1 :=
    actualGraph_temporalObserver_unit _ _ _ (isUnit_iff_ne_zero.mpr (Bd z (KW Z))) (bp z Z)
  obtain ⟨I,metric⟩ := Lor z Z
  have hn : graphMinkowskiPair (I n) (I n)<0 := by rw [←metric,nn]; norm_num
  have ho : graphMinkowskiPair (I o) (I o)<0 := by rw [←metric,unit]; norm_num
  have nz : g n o≠0 := by
    intro zero
    exact c30rTod5_written_timelike_pair_does_not_vanish (I n) (I o) hn ho ((metric n o).symm.trans zero)
  change |g n o|≤m at cap
  rcases lt_or_gt_of_ne nz with neg|pos
  · exact bound z Z n nn ⟨neg_pos.mpr neg,(abs_of_neg neg) ▸ cap⟩
  · have opp : g (-n) (-n)= -1 := by simpa only [map_neg,_root_.neg_apply,neg_neg] using nn
    have pr : -g (-n) o∈Ioc 0 m := by
      simp only [map_neg,_root_.neg_apply,neg_neg]
      exact ⟨pos,(abs_of_pos pos) ▸ cap⟩
    simpa only [map_neg,_root_.neg_apply,abs_neg] using bound z Z (-n) opp pr

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod2_the_true_unit_time_hand_of_the_original_clock_changes_only_the_sign_of_its_observer_and_not_the_actual_measured_angle
#print axioms EMClassification.Tod4.c30rTod2_the_actual_compact_bridge_of_two_real_temporal_clocks_consumes_the_unsigned_native_angle_on_the_same_unit_normal
