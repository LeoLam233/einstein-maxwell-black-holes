import TOD4_S1_ACTUAL_FINITE_ORIGINAL_NATIVE_COVER_ONE_AUXILIARY_CLOCK_R3
import TOD4_S1_ACTUAL_ROUGH_LIMIT_NATIVE_AUX_LENGTH_DENSITY_BOUNDS_R2

open Set Filter Function MeasureTheory Metric
open scoped Topology Manifold Interval
namespace EMClassification.Tod4
noncomputable section

/-- One fixed native clock covector per physical room and two-sided
auxiliary comparison give a common a.e. density price. Local clock
chords need not cross between disconnected components of the same room. -/
theorem actualS1_native_return_room_local_chords_pay_a_e_positive_auxiliary_speed
    (A : SpaceTimeModel→ChartBilinear) (b : ℝ→SpaceTimeModel)
    (U : Set ℝ) (Uo : IsOpen U) (K : NNReal) (L : LipschitzOnWith K b U)
    (ell : SpaceTimeModel→L[ℝ]ℝ) (m α β : ℝ) (m0 : 0<m) (α0 : 0<α) (β0 : 0<β)
    (clock : ∀ t∈U,∃ r>0, ∀ s∈ball t r,∀ q∈ball t r,s≤q→m*(q-s)≤ell (b q-b s))
    (cmp : ∀ t∈U,∀ u : SpaceTimeModel,α*‖u‖^2≤A (b t) u u ∧ A (b t) u u≤β*‖u‖^2) :
    ∃ c>0,∃ C≥0,∀ᵐ t ∂(volume : Measure ℝ),t∈U→
      c≤Real.sqrt (A (b t) (deriv b t) (deriv b t)) ∧
      Real.sqrt (A (b t) (deriv b t) (deriv b t))≤C := by
  let q := m/(‖ell‖+1)
  have q0 : 0<q := div_pos m0 (add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one)
  refine ⟨Real.sqrt α*q,mul_pos (Real.sqrt_pos.mpr α0) q0,
    Real.sqrt β*(K:ℝ),by positivity,?_⟩
  filter_upwards [actualS1_same_native_chart_return_times_ae_differentiable b U Uo K L] with t D T
  obtain ⟨δ,δ0,W⟩ := Metric.mem_nhds_iff.mp (Uo.mem_nhds T)
  obtain ⟨r,r0,clock₀⟩ := clock t T
  let d := min δ r
  have d0 : 0<d := lt_min δ0 r0
  have join (e : ℝ) : Ioo (t-e) (t+e)⊆ball t e := by
    intro s S
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith only [S.1,S.2]
  have J : Ioo (t-d) (t+d)⊆U := (join d).trans ((ball_subset_ball (min_le_left δ r)).trans W)
  have R : Ioo (t-d) (t+d)⊆ball t r := (join d).trans (ball_subset_ball (min_le_right δ r))
  have tI : t∈Ioo (t-d) (t+d) := ⟨by linarith only [d0],by linarith only [d0]⟩
  have low : q≤‖deriv b t‖ :=
    actualS1_same_limit_derivative_has_exact_clock_lower_speed b ell (t-d) (t+d) t m tI m0 (D T)
      (fun s S p P sp=>clock₀ s (R S) p (R P) sp)
  have high : ‖deriv b t‖≤K :=
    actualS1_same_limit_derivative_has_native_local_lipschitz_upper_speed b (t-d) (t+d) t tI K (L.mono J) (D T)
  have P := cmp t T (deriv b t)
  have A₁ := Real.sqrt_le_sqrt P.1
  have A₂ := Real.sqrt_le_sqrt P.2
  rw [Real.sqrt_mul α0.le,Real.sqrt_sq (norm_nonneg _)] at A₁
  rw [Real.sqrt_mul β0.le,Real.sqrt_sq (norm_nonneg _)] at A₂
  exact ⟨(mul_le_mul_of_nonneg_left low (Real.sqrt_nonneg _)).trans A₁,
    A₂.trans (mul_le_mul_of_nonneg_left high (Real.sqrt_nonneg _))⟩

/-- Finitely many true chart prices can be used in the same integral
clock without narrowing the time cover and without requiring any
preexisting globally unit-speed parametrization. -/
theorem actualS1_finite_native_rooms_have_one_common_a_e_arclength_price
    {I : Type*} [Fintype I] (U : I→Set ℝ) (v : I→ℝ→ℝ)
    (W : ∀ i,∃ c>0,∃ C≥0,∀ᵐ t ∂(volume : Measure ℝ),t∈U i→c≤v i t ∧ v i t≤C) :
    ∃ c>0,∃ C≥c,∀ᵐ t ∂(volume : Measure ℝ),∀ i,t∈U i→c≤v i t ∧ v i t≤C := by
  classical
  choose c c0 C C0 P using W
  have H (s : Finset I) : ∃ d>0,∀ i∈s,d≤c i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,zero_lt_one,by simp⟩
    | @insert i s n IH =>
      obtain ⟨d,d0,Q⟩ := IH
      exact ⟨min (c i) d,lt_min (c0 i) d0,fun j J=>by
        rcases Finset.mem_insert.mp J with E|E
        · subst j
          exact min_le_left _ _
        · exact (min_le_right _ _).trans (Q j E)⟩
  obtain ⟨d,d0,Q⟩ := H Finset.univ
  let K := d+∑ i : I,C i
  refine ⟨d,d0,K,le_add_of_nonneg_right (Finset.sum_nonneg fun i _=>C0 i),?_⟩
  filter_upwards [ae_all_iff.mpr P] with t T i I
  have F : C i≤K :=
    (Finset.single_le_sum (fun j _=>C0 j) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left d0.le)
  exact ⟨(Q i (Finset.mem_univ i)).trans (T i I).1,(T i I).2.trans F⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_native_return_room_local_chords_pay_a_e_positive_auxiliary_speed
#print axioms EMClassification.Tod4.actualS1_finite_native_rooms_have_one_common_a_e_arclength_price
