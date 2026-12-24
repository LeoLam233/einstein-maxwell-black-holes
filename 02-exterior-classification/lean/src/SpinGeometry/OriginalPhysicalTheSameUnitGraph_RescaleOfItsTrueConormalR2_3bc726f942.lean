import integration_tod3.RestActualNativeSameClockNormal

namespace EMClassification.Tod3.RestHarmonic
open Function Matrix ContinuousLinearMap Tod4 ChartCovariance StationaryRicci SpinClifford
open scoped ContDiff
noncomputable section
set_option autoImplicit false

/-- A true coordinate change whose pullback multiplies the graph conormal
by a positive scalar preserves the actual unit normal. The scalar is the
positive change from the original clock to the same ADM-normalized clock;
there is no change to the physical hypersurface or its normal direction. -/
theorem the_same_written_unit_normal_is_transported_by_a_positive_rescaling_of_its_true_conormal
    (G H : Cov2) (x y : SpaceTimeModel) (J : SpaceTimeModel →L[ℝ] SpaceTimeModel)
    (onto : Function.Surjective J) (iso : ∀ a b, chartB H y (J a) (J b) = chartB G x a b)
    (sym : ∀ a b, chartB H y a b = chartB H y b a)
    (nondegenerate : IsUnit (H y).det)
    (α β : SpaceTimeModel →L[ℝ] ℝ) (c N N' : ℝ) (cp : 0 < c) (Np : 0 < N) (N'p : 0 < N')
    (conormal : ∀ v, β (J v) = c * α v)
    (n n' : SpaceTimeModel) (unit : chartB G x n n = -1) (unit' : chartB H y n' n' = -1)
    (lower : ∀ v, chartB G x n v = -N * α v)
    (lower' : ∀ v, chartB H y n' v = -N' * β v) :
    J n = n' ∧ N' = N / c := by
  have lowers (w : SpaceTimeModel) : chartB H y (J n) w = -(N / c) * β w := by
    obtain ⟨v, rfl⟩ := onto w
    rw [iso, lower, conormal]
    field_simp [cp.ne'] <;> ring
  let k : ℝ := (N / c) / N'
  have kp : 0 < k := div_pos (div_pos Np cp) N'p
  have scale : k * N' = N / c := div_mul_cancel₀ _ N'p.ne'
  have relation : J n = k • n' := by
    apply rest_mass_actual_written_metric_right_slot_nondegenerate H y _ _ nondegenerate
    intro w
    rw [sym w (J n), sym w (k • n'), lowers, map_smul, ContinuousLinearMap.smul_apply, lower', smul_eq_mul]
    calc
      -(N / c) * β w = -(k * N') * β w := by rw [scale]
      _ = k * (-N' * β w) := by ring
  have un : chartB H y (J n) (J n) = -1 := (iso n n).trans unit
  rw [relation] at un
  simp only [map_smul, _root_.smul_apply, smul_eq_mul, unit'] at un
  have k2 : (k - 1) * (k + 1) = 0 := by nlinarith only [un]
  have k1 : k = 1 := by
    rcases mul_eq_zero.mp k2 with h | h
    · exact sub_eq_zero.mp h
    · linarith only [h, kp]
  rw [k1, one_smul] at relation
  exact ⟨relation, by simpa only [k1, one_mul] using scale⟩

end
end EMClassification.Tod3.RestHarmonic

#print axioms EMClassification.Tod3.RestHarmonic.the_same_written_unit_normal_is_transported_by_a_positive_rescaling_of_its_true_conormal
