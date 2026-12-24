import C30RSeatSpin.OriginalPhysicalTheSameRealScaledRimTimeTransfersTheMeasuredNormalsToTheCoreUniformAngleWithoutAnotherTemporalHypothesis

/-! On a fixed physical rim no weighted PDE reserve is needed to
move the measured normal between two genuine temporal clocks. Their
actual inverse norms, on the same compact physical parameter/time/
space window, bound their two unit observers. This is only an upper
angle bound; it does not presuppose the positive sign of the late
reference at the pending parameter. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SwitchedFlux
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

private theorem c30rTod2_abs_unit_pairs_only_need_the_actual_two_lorentz_angles
    (G : Cov2) (z n W V : SpaceTimeModel) (m E : ℝ) (mp : 0≤m)
    (S : (G z).transpose=G z) (J : SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (read : ∀ a b,chartB G z a b=graphMinkowskiPair (J a) (J b))
    (nn : chartB G z n n= -1) (ww : chartB G z W W= -1) (vv : chartB G z V V= -1)
    (old : -chartB G z n W∈Ioc 0 m) (cross : |chartB G z W V|≤E) :
    |chartB G z n V|≤2*m*E := by
  let g := chartB G z
  have sym (a b : SpaceTimeModel) : g a b=g b a :=
    c30rLead14_written_symm_of_same_matrix G z a b
      (fun i k=>(congrArg (fun X : Matrix Ix4 Ix4 ℝ=>X i k) S).symm)
  have no : -g V W≠0 := by
    intro z0
    have v0 : graphMinkowskiPair (J V) (J V)<0 := by rw [←read,vv]; norm_num
    have w0 : graphMinkowskiPair (J W) (J W)<0 := by rw [←read,ww]; norm_num
    have pair0 : graphMinkowskiPair (J V) (J W)=0 := by rw [←read]; linarith only [z0]
    exact c30rTod5_written_timelike_pair_does_not_vanish (J V) (J W) v0 w0 pair0
  have est (U : SpaceTimeModel) (uu : g U U= -1) (nU : 0< -g U W) (B : -g U W≤E) :
      |g n U|≤2*m*E := by
    obtain ⟨hp,h⟩ := c30rTod5_the_same_original_unit_graph_normal_transfers_its_native_rim_angle_to_the_fixed_future_observer
      G z n W U S J read nn ww uu old.1 nU
    change |g n U|≤_
    rw [abs_of_nonpos (by linarith only [hp])]
    exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_left old.2 (by norm_num)) B nU.le (mul_nonneg (by norm_num) mp))
  by_cases pos : 0< -g V W
  · apply est V vv pos
    rw [sym V W,←abs_of_nonpos (by rw [sym W V]; linarith only [pos] : g W V≤0)]
    exact cross
  · have vneg : 0< -g (-V) W := by
      simp only [map_neg,_root_.neg_apply,neg_neg]
      exact lt_of_le_of_ne (by linarith only [not_lt.mp pos]) (fun H=>no (by linarith only [H]))
    have vunit : g (-V) (-V)= -1 := by simpa only [map_neg,_root_.neg_apply,neg_neg] using vv
    have bnd : -g (-V) W≤E := by
      simp only [map_neg,_root_.neg_apply,neg_neg]
      rw [sym V W,←abs_of_nonneg (by rw [sym W V]; linarith only [not_lt.mp pos] : 0≤g W V)]
      exact cross
    simpa only [map_neg,abs_neg] using est (-V) vunit vneg bnd

/-- Both actual normalized observers are evaluated in the very same
true written metric and room. Compactness of the physical window
pays the metric and observer columns; no bound on the spatial or
time derivatives of the moving maximal graphs is asked for here. -/
theorem c30rTod2_the_same_two_actual_temporal_clock_fields_on_a_compact_true_room_bound_the_moving_normal_angle_without_a_weighted_jet_reserve
    (B : ℝ→Cov2) (β θ : SpaceTimeModel→ℝ)
    (K : Set (ℝ×SpaceTimeModel)) (Kc : IsCompact K)
    (W : Set (ℝ×SpaceTimeModel)) (KW : K⊆W)
    (O : Set SpaceTimeModel) (Oo : IsOpen O) (proj : MapsTo Prod.snd W O)
    (Bc : ∀ i j,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceTimeModel=>B z.1 z.2 i j) W)
    (Bd : ∀ z∈W,(B z.1 z.2).det≠0)
    (bc : ContDiffOn ℝ 2 β O) (tc : ContDiffOn ℝ 2 θ O)
    (sym : ∀ z∈K,(B z.1 z.2).transpose=B z.1 z.2)
    (Lor : ∀ z∈K,∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,chartB (B z.1) z.2 a b=graphMinkowskiPair (J a) (J b))
    (bp : ∀ z∈K,0<graphActualClockSquare (B z.1) β z.2)
    (tp : ∀ z∈K,0<graphActualClockSquare (B z.1) θ z.2)
    (m : ℝ) (m₀ : 0≤m) :
    ∃ T≥0,∀ z∈K,∀ n : SpaceTimeModel,
      chartB (B z.1) z.2 n n= -1 →
      -chartB (B z.1) z.2 n (graphActualTemporalObserver (B z.1) β z.2)∈Ioc 0 m →
      |chartB (B z.1) z.2 n (graphActualTemporalObserver (B z.1) θ z.2)|≤T := by
  let E (z : ℝ×SpaceTimeModel) := ∑ i : Ix4,∑ j : Ix4,|B z.1 z.2 i j|
  have Ec : ContinuousOn E K :=
    continuousOn_finsetSum _ (fun i _=>continuousOn_finsetSum _ (fun j _=>((Bc i j).continuousOn.mono KW).abs))
  obtain ⟨D,Db⟩ := (Kc.image_of_continuousOn Ec).bddAbove
  let d := max 0 D
  have dp : 0≤d := le_max_left _ _
  have g (z : ℝ×SpaceTimeModel) (Z : z∈K) (i j : Ix4) : |B z.1 z.2 i j|≤d := by
    have J : |B z.1 z.2 i j|≤∑ k : Ix4,|B z.1 z.2 i k| :=
      Finset.single_le_sum (fun k _=>abs_nonneg (B z.1 z.2 i k)) (Finset.mem_univ j)
    have I : (∑ k : Ix4,|B z.1 z.2 i k|)≤E z :=
      Finset.single_le_sum (fun l _=>Finset.sum_nonneg (fun k _=>abs_nonneg (B z.1 z.2 l k))) (Finset.mem_univ i)
    exact J.trans (I.trans ((Db (mem_image_of_mem E Z)).trans (le_max_right _ _)))
  obtain ⟨A,A₀,AC⟩ := c30rTod2_the_actual_measured_material_clock_has_one_bound_on_its_own_observer_columns_throughout_a_true_compact_parameter_room
    B β K Kc W KW O Oo proj Bc Bd bc bp
  obtain ⟨C,C₀,CC⟩ := c30rTod2_the_actual_measured_material_clock_has_one_bound_on_its_own_observer_columns_throughout_a_true_compact_parameter_room
    B θ K Kc W KW O Oo proj Bc Bd tc tp
  let cross := 16*(d*(A*C))
  have cross₀ : 0≤cross := by dsimp only [cross]; positivity
  refine ⟨2*m*cross,by positivity,?_⟩
  intro z Z n unit old
  let U := graphActualTemporalObserver (B z.1) β z.2
  let V := graphActualTemporalObserver (B z.1) θ z.2
  have a (i : Ix4) : |U i|≤A := AC z Z i
  have b (i : Ix4) : |V i|≤C := CC z Z i
  have pair : |chartB (B z.1) z.2 U V|≤cross := by
    rw [chartB_eval]
    calc
      _ ≤ ∑ i : Ix4,|∑ j : Ix4,B z.1 z.2 i j*((axisRead i) U*(axisRead j) V)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Ix4,∑ _j : Ix4,d*(A*C) := by
        apply Finset.sum_le_sum
        intro i _
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _=>?_))
        rw [abs_mul,abs_mul]
        exact mul_le_mul (g z Z i j)
          (mul_le_mul (a i) (b j) (abs_nonneg _) A₀) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) dp
      _ = cross := by simp [cross,Finset.sum_const,nsmul_eq_mul]; ring
  have dd : IsUnit (B z.1 z.2).det := isUnit_iff_ne_zero.mpr (Bd z (KW Z))
  have uu : chartB (B z.1) z.2 U U= -1 := actualGraph_temporalObserver_unit _ _ _ dd (bp z Z)
  have vv : chartB (B z.1) z.2 V V= -1 := actualGraph_temporalObserver_unit _ _ _ dd (tp z Z)
  obtain ⟨J,read⟩ := Lor z Z
  exact c30rTod2_abs_unit_pairs_only_need_the_actual_two_lorentz_angles
    (B z.1) z.2 n U V m cross m₀ (sym z Z) J read unit uu vv old pair

/-- The scaled material room itself pays the first temporal square
and the measured angle of the very same native unit normal. The
second clock is the true late reference whose centered pressure
is already positive. -/
theorem c30rTod2_the_actual_scaled_rim_and_its_same_late_reference_clock_control_the_native_angle_using_only_the_two_temporal_pressures
    (B : ℝ→Cov2) (β θ : SpaceTimeModel→ℝ)
    (K : Set (ℝ×SpaceTimeModel)) (Kc : IsCompact K)
    (W : Set (ℝ×SpaceTimeModel)) (KW : K⊆W)
    (O : Set SpaceTimeModel) (Oo : IsOpen O) (proj : MapsTo Prod.snd W O)
    (Bc : ∀ i j,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceTimeModel=>B z.1 z.2 i j) W)
    (Bd : ∀ z∈W,(B z.1 z.2).det≠0)
    (bc : ContDiffOn ℝ 2 β O) (tc : ContDiffOn ℝ 2 θ O)
    (sym : ∀ z∈K,(B z.1 z.2).transpose=B z.1 z.2)
    (Lor : ∀ z∈K,∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,chartB (B z.1) z.2 a b=graphMinkowskiPair (J a) (J b))
    (tp : ∀ z∈K,0<graphActualClockSquare (B z.1) θ z.2)
    (m : ℝ) (m₀ : 0≤m)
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
    c30rTod2_the_same_two_actual_temporal_clock_fields_on_a_compact_true_room_bound_the_moving_normal_angle_without_a_weighted_jet_reserve
      B β θ K Kc W KW O Oo proj Bc Bd bc tc sym Lor (fun z Z=>(tr z Z).1) tp m m₀
  refine ⟨T,T₀,?_⟩
  intro z Z n A n₀ price
  exact bound z Z (A.I n) ((A.metric n n).symm.trans n₀) ((tr z Z).2 n ▸ price)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod2_the_same_two_actual_temporal_clock_fields_on_a_compact_true_room_bound_the_moving_normal_angle_without_a_weighted_jet_reserve
#print axioms EMClassification.Tod4.c30rTod2_the_actual_scaled_rim_and_its_same_late_reference_clock_control_the_native_angle_using_only_the_two_temporal_pressures

