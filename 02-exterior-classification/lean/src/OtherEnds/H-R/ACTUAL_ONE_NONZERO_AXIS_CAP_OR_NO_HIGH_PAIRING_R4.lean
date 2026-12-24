import TOD6_OTHER_END_ACTUAL_FIXED_PROJECTION_NATIVE_CARTESIAN_PRODUCT
import TOD6_OTHER_END_ACTUAL_FIXED_LIMIT_AXIS_CAP_PRESSURE_R2
open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section

/-- Same-field inward pressure: if the uniform limiting field is too
small, all sufficiently far signed pairings are below the threshold.
Otherwise one fixed nonzero open cap works for all high labels and
every active normal, including two-sheet labels. -/
theorem other_end_actual_one_nonzero_axis_cap_or_no_far_high_pairing
    {A : Type*} (pos : A → SpaceModel) (u : A → SpaceModel) (u₀ : SpaceModel)
    (ν : A → Set SpaceModel)
    (h : A → SpaceModel →ₗ[ℝ] SpaceModel →ₗ[ℝ] ℝ) (f : A → ℝ)
    (a C : ℝ) (ha : 0 < a) (hC : 0 < C)
    (hN : ∀ l : A, (ν l).Nonempty)
    (hF : ∀ l n, n ∈ ν l → f l = h l (u l) n)
    (hOp : ∀ l w n, n ∈ ν l → |h l w n| ≤ C*‖w‖)
    (R : ℝ) (hU : ∀ l, R < ‖pos l‖ → ‖u l-u₀‖ ≤ a/(4*C)) :
    (∀ l, R < ‖pos l‖ → f l < a) ∨
      ∃ U : Set SpaceModel, IsOpen U ∧ U.Nonempty ∧
        (∀ e ∈ U, e ≠ 0) ∧
        (∀ e ∈ U, ∀ l, R < ‖pos l‖ → a ≤ f l →
          ∀ n ∈ ν l, a/2 ≤ h l e n) := by
  by_cases hz : ‖u₀‖ < a/(2*C)
  · left
    intro l hl
    obtain ⟨n,hn⟩ := hN l
    have hTri := norm_add_le (u l-u₀) u₀
    rw [sub_add_cancel] at hTri
    have hA := hOp l (u l) n hn
    have hF' : f l ≤ C*‖u l‖ := by
      rw [hF l n hn]
      exact (le_abs_self _).trans hA
    have hG := mul_le_mul_of_nonneg_left hTri hC.le
    have hD := mul_le_mul_of_nonneg_left (hU l hl) hC.le
    have hZ := mul_lt_mul_of_pos_left hz hC
    have hQ : C * (a/(4*C)) = a/4 := by field_simp
    have hQ' : C * (a/(2*C)) = a/2 := by field_simp
    nlinarith only [hF',hG,hD,hZ,hQ,hQ',ha]
  · right
    let U := ball u₀ (a/(4*C))
    have hR : 0 < a/(4*C) := by positivity
    have hZ : a/(4*C) < ‖u₀‖ := by
      have hh : a/(4*C) = (a/(2*C))/2 := by field_simp; norm_num
      rw [hh]
      exact (half_lt_self (div_pos ha (by positivity))).trans_le (le_of_not_gt hz)
    refine ⟨U,isOpen_ball,⟨u₀,mem_ball_self hR⟩,?_ ,?_⟩
    · intro e he h
      subst e
      exact (not_lt_of_ge hZ.le) (by simpa [U,dist_zero_left] using he)
    · intro e he l hl hf n hn
      have h := other_end_actual_fixed_limit_axis_cap_retains_true_inward_pressure
        (h l) (u l) u₀ e a 1 C ha zero_lt_one hC (ν l)
        (fun j hj => (hF l j hj) ▸ hf) (fun w j hj => hOp l w j hj)
        (hU l hl) (by simpa [U] using he) n hn
      simpa using h

end
end EMClassification
#print axioms EMClassification.other_end_actual_one_nonzero_axis_cap_or_no_far_high_pairing