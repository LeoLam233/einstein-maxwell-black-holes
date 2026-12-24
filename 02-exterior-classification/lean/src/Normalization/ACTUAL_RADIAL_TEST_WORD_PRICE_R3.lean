import TOD2_NORM_ACTUAL_RADIAL_COEFFICIENT_PRICE_R2
import TOD2_NORM_TRANSVERSE_TRUE_HEIGHT_SMALLNESS
import TOD2_NORM_SAME_PLANE_D_R5

/-! C30R L577–579, now for the same smooth radial multiplier
which entered the exact polar and divergence computations.
Both sizes are uniform in the height, including the origin. -/
namespace EMClassification
open Set Filter Function
open scoped Topology
noncomputable section
set_option maxRecDepth 4300
set_option maxHeartbeats 2250000

theorem norm_radial_actual_first_cartesian_read
    (Z δ : ℝ) (hZ : 0<Z) (x w : NormPlane) (hx : x≠0) :
    let S := normNullEuclideanSquare x
    let a := normActualRadialCoefficient Z δ S
    let D := deriv (normNullRadialCoefficient Z δ) S
    fderiv ℝ (normActualRadialVector Z δ) x w=
      a • w+(2*D*normDot x w) • x := by
  intro S a D
  have su : 0<S := norm_radial_Euclidean_square_pos x hx
  have localEq : normActualRadialCoefficient Z δ=ᶠ[𝓝 S] normNullRadialCoefficient Z δ := by
    filter_upwards [isOpen_Ioi.mem_nhds su] with y hy
    exact norm_actual_radial_coefficient_eq_offzero Z δ y (ne_of_gt hy)
  have d := ((norm_null_radial_first_derivative_book (δ:=δ) hZ su).1.hasDerivAt.congr_of_eventuallyEq localEq).comp_hasFDerivAt x (norm_radial_euclidean_square_hasFDerivAt x)
  have d' : HasFDerivAt (fun y:NormPlane=>normActualRadialCoefficient Z δ (normNullEuclideanSquare y)) _ x :=
    d
  have M : HasFDerivAt (normActualRadialVector Z δ) _ x := d'.smul (hasFDerivAt_id x)
  have r₁ : (ContinuousLinearMap.fst ℝ ℝ ℝ) w=w.1 := rfl
  have r₂ : (ContinuousLinearMap.snd ℝ ℝ ℝ) w=w.2 := rfl
  rw [M.fderiv]
  apply Prod.ext <;>
    simp [smul_apply,add_apply,ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply,normDot,S,a,D,r₁,r₂] <;> ring <;> simp

theorem norm_actual_radial_multiplier_uniform_cartesian_price
    (Z δ : ℝ) (hZ : 0<Z) (δ0 : 0≤δ) (δ1 : δ≤2) (x : NormPlane) :
    let R := normTransverseRadius Z x
    ‖normActualRadialVector Z δ x‖≤R⁻¹ ∧
      ‖fderiv ℝ (normActualRadialVector Z δ) x‖≤9*(R^2)⁻¹ := by
  intro R
  let S := normNullEuclideanSquare x
  let a := normActualRadialCoefficient Z δ S
  let D := deriv (normNullRadialCoefficient Z δ) S
  have R0 : 0<R := norm_transverse_physical_radius_pos Z hZ x
  have s0 : 0≤S := by unfold S normNullEuclideanSquare;positivity
  have R2 : R^2=Z^2+S := by
    unfold R S normTransverseRadius normNullEuclideanSquare
    rw [Real.sq_sqrt (by positivity)]
    ring
  obtain ⟨pa,qa,H⟩ := norm_original_radial_coefficient_uniform_price Z δ S hZ δ0 δ1 s0
  have X : ‖x‖≤R := (norm_original_transverse_radius_covers_both_coordinates Z x).2
  refine ⟨?_,?_⟩
  · change ‖a • x‖≤R⁻¹
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg pa]
    calc
      _ ≤ (Z^2+S)⁻¹*R := mul_le_mul qa X (norm_nonneg _) (inv_nonneg.mpr (by positivity))
      _ = _ := by rw [←R2];field_simp [R0.ne']
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  by_cases hx : x=0
  · subst x
    have z := (norm_actual_radial_vector_hasFDerivAt_origin Z δ hZ).fderiv
    rw [z,smul_apply,ContinuousLinearMap.id_apply,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0≤δ/(2*Z^2))]
    have e : a=δ/(2*Z^2) := by
      unfold a S
      have Z₀ : normNullEuclideanSquare (0:NormPlane)=0 := by simp [normNullEuclideanSquare]
      rw [Z₀,norm_actual_radial_center_coefficient Z δ hZ]
    rw [←e]
    have J : a≤(R^2)⁻¹ := by rw [R2]; exact qa
    have I : (R^2)⁻¹≤9*(R^2)⁻¹ := by
      have h : 0≤(R^2)⁻¹ := by positivity
      linarith only [h]
    exact mul_le_mul_of_nonneg_right (J.trans I) (norm_nonneg _)
  have sp : 0<S := norm_radial_Euclidean_square_pos x hx
  have E : S*|D|≤2*(Z^2+S)⁻¹ := (H sp).2
  have Q : ‖x‖^2≤S := by
    rw [Prod.norm_def]
    rcases le_total ‖x.1‖ ‖x.2‖ with q|q
    · rw [max_eq_right q,Real.norm_eq_abs,sq_abs]
      unfold S normNullEuclideanSquare
      linarith only [sq_nonneg x.1]
    · rw [max_eq_left q,Real.norm_eq_abs,sq_abs]
      unfold S normNullEuclideanSquare
      linarith only [sq_nonneg x.2]
  rw [norm_radial_actual_first_cartesian_read Z δ hZ x w hx]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg pa]
  have K₁ : |2*D*normDot x w| * ‖x‖≤4*(|D| * ‖x‖^2)*‖w‖ := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    have P := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (norm_planeDot_sup_price x w) (by positivity : 0≤2*|D|))
      (norm_nonneg x)
    exact P.trans_eq (by ring)
  have K₂ : |D| * ‖x‖^2≤2*(Z^2+S)⁻¹ :=
    (mul_le_mul_of_nonneg_left Q (abs_nonneg _)).trans (by simpa only [mul_comm] using E)
  rw [R2]
  have H₁ := mul_le_mul_of_nonneg_right qa (norm_nonneg w)
  have H₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left K₂ (by norm_num : (0:ℝ)≤4))
    (norm_nonneg w)
  nlinarith only [H₁,K₁,H₂]

end
end EMClassification
#print axioms EMClassification.norm_radial_actual_first_cartesian_read
#print axioms EMClassification.norm_actual_radial_multiplier_uniform_cartesian_price

