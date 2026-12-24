import TOD2_ANY_END_KID_COMMON_SLOPES_PHYSICAL_READ_R3
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The original native Killing two-form and its first ordinary
derivative are bounded and decay to the common fixed matrix at the
weights needed by the actual inward pairing construction. -/
theorem OriginalKIDEndContext.other_end_actual_native_skew_uniform_values_and_derivative
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) :
    ∃ R > max Q.R 1, ∃ C > 0, ∃ A : Ix4 × Ix4 → ℝ,
      ∀ x : SpaceModel, R < ‖x‖ →
        ContDiffAt ℝ 1 Q.normOriginalKIDSkewVec x ∧
        ‖Q.normOriginalKIDSkewVec x‖ ≤ C ∧
        ‖Q.normOriginalKIDSkewVec x-A‖ ≤ C*‖x‖^(-Q.selectedEnd.exponent) ∧
        ‖fderiv ℝ Q.normOriginalKIDSkewVec x‖ ≤ C*‖x‖^(-1-Q.selectedEnd.exponent) := by
  obtain ⟨r,hr,B,hB,A,hRate,_⟩ := Q.original_arbitrary_end_has_common_skew_and_actual_radial_slopes
  obtain ⟨R,hR,K,hK,hDer⟩ := Q.norm_original_KID_vector_producer
  let C := B+2*K*B
  refine ⟨max r R,hr.trans_le (le_max_left _ _),C,by dsimp [C]; positivity,A,?_⟩
  intro x hx
  have hxr := (le_max_left r R).trans_lt hx
  have hxR := (le_max_right r R).trans_lt hx
  have hrad : 0 < ‖x‖ := zero_lt_one.trans ((le_max_right Q.R 1).trans_lt (hr.trans hxr))
  have hG := hRate x hxr.le
  have hD := hDer x hxR
  have hL : ‖Q.normOriginalKIDSkewVec x‖ ≤ B :=
    (le_add_of_nonneg_left (div_nonneg (norm_nonneg _) hrad.le)).trans hG.1
  have hT : ‖Q.normOriginalKIDValueVec x‖ ≤ B*‖x‖ := by
    apply (div_le_iff₀ hrad).mp
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans hG.1
  have hBC : B ≤ C := by dsimp [C]; linarith [mul_pos hK hB]
  refine ⟨hD.1.2,hL.trans hBC, hG.2.trans (mul_le_mul_of_nonneg_right hBC (Real.rpow_nonneg hrad.le _)),?_⟩
  have hW : ‖x‖^(-2-Q.selectedEnd.exponent:ℝ)*‖x‖ = ‖x‖^(-1-Q.selectedEnd.exponent:ℝ) := by
    calc
      _ = ‖x‖^(-2-Q.selectedEnd.exponent:ℝ) * ‖x‖^(1:ℝ) := by rw [Real.rpow_one]
      _ = ‖x‖^(-1-Q.selectedEnd.exponent:ℝ) := by
        rw [←Real.rpow_add hrad]
        congr 1
        ring
  refine hD.2.2.1.trans ?_
  calc
    _ ≤ K*‖x‖^(-2-Q.selectedEnd.exponent:ℝ)*(B*‖x‖) +
        K*‖x‖^(-1-Q.selectedEnd.exponent:ℝ)*B :=
      add_le_add (mul_le_mul_of_nonneg_left hT (mul_nonneg hK.le (Real.rpow_nonneg hrad.le _)))
        (mul_le_mul_of_nonneg_left hL (mul_nonneg hK.le (Real.rpow_nonneg hrad.le _)))
    _ = (2*K*B)*‖x‖^(-1-Q.selectedEnd.exponent:ℝ) := by
      rw [show K*‖x‖^(-2-Q.selectedEnd.exponent:ℝ)*(B*‖x‖) =
        K*B*(‖x‖^(-2-Q.selectedEnd.exponent:ℝ)*‖x‖) by ring,hW]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [hB]) (Real.rpow_nonneg hrad.le _)

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_native_skew_uniform_values_and_derivative