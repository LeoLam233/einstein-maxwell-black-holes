import TOD6_HORIZON_MOSER_ACTUAL_LOG_VECTOR_TEST_R3
import TOD6_HORIZON_MOSER_LOG_SOURCE_COERCIVE_R2

open Set Function
open scoped BigOperators RealInnerProductSpace
namespace EMClassification
noncomputable section

theorem horizon_written_vector_norm_le_three_of_axis_bound
    (u : SpaceModel) {B : ℝ} (hB : 0 ≤ B) (hu : ∀ i, |u i| ≤ B) :
    ‖u‖ ≤ 3*B := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) u]
  simp only [Fin.sum_univ_three,Real.norm_eq_abs]
  have h (i : Fin 3) := pow_le_pow_left₀ (abs_nonneg (u i)) (hu i) 2
  nlinarith only [h 0,h 1,h 2,sq_nonneg B]

theorem horizon_written_actual_A_operator_bound
    (A : Fin 3 → Fin 3 → ℝ) (D : SpaceModel →L[ℝ] ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hA : ∀ i j, |A i j| ≤ M) :
    ‖horizonWrittenAD A D‖ ≤ 9*M*‖D‖ := by
  have hb (j : Fin 3) : |D (horizonWrittenBasis j)| ≤ ‖D‖ := by
    rw [← Real.norm_eq_abs]
    exact ((D.le_opNorm _).trans_eq (by
      rw [show ‖horizonWrittenBasis j‖ = 1 from
        (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.norm_eq_one j,mul_one]))
  have hN : ∀ i : Fin 3, |horizonWrittenAD A D i| ≤ 3*M*‖D‖ := by
    intro i
    change |∑ j : Fin 3, A i j*D (horizonWrittenBasis j)| ≤ _
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ ∑ j : Fin 3, ‖A i j*D (horizonWrittenBasis j)‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin 3, M*‖D‖ := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
        exact mul_le_mul (hA i j) (hb j) (abs_nonneg _) hM
      _ = _ := by simp only [Fin.sum_univ_three]; ring
  exact (horizon_written_vector_norm_le_three_of_axis_bound _ (by positivity) hN).trans_eq (by ring)

theorem horizon_written_log_J_norm_bound
    (b : Fin 3 → ℝ) {v τ B : ℝ} (hv : 0 ≤ v) (hτ : 0 < τ) (hB : 0 ≤ B)
    (hb : ∀ i, |b i| ≤ B) :
    ‖horizonWrittenJ b v τ‖ ≤ 3*B := by
  apply horizon_written_vector_norm_le_three_of_axis_bound _ hB
  intro i
  change |-(b i*v)/(v+τ)| ≤ B
  have hDen : 0 < v+τ := add_pos_of_nonneg_of_pos hv hτ
  rw [show -(b i*v)/(v+τ) = (-b i)*(v/(v+τ)) by ring,abs_mul,abs_neg,
    abs_of_nonneg (div_nonneg hv hDen.le)]
  exact (mul_le_mul_of_nonneg_right (hb i) (div_nonneg hv hDen.le)).trans
    (mul_le_of_le_one_right hB ((div_le_one hDen).mpr (le_add_of_nonneg_right hτ.le)))

theorem horizon_written_actual_log_coercive_vectors
    (A : Fin 3 → Fin 3 → ℝ) (b c : Fin 3 → ℝ) (d : ℝ)
    (v : SpaceModel → ℝ) {x : SpaceModel} (hv : DifferentiableAt ℝ v x)
    {τ m c₀ B J D : ℝ} (hV : 0 ≤ v x) (hτ : 0 < τ) (hm : 0 < m)
    (hc₀ : 0 < c₀) (hB : 0 ≤ B) (hJ : 0 ≤ J)
    (hb : ∀ i, |b i| ≤ B) (hc : ∀ i, |c i| ≤ J) (hd : |d| ≤ D)
    (hA : ∀ a : SpaceModel, c₀*‖a‖^2 ≤ ∑ i : Fin 3, (∑ j : Fin 3, A i j*a j)*a i) :
    let z := fun y => Real.log ((m+τ)/(v y+τ))
    let Dz := fderiv ℝ z x
    let AD := horizonWrittenAD A Dz
    let P := AD+horizonWrittenJ b (v x) τ
    0 ≤ inner ℝ AD (horizonWrittenDualVector Dz) ∧
      (c₀/2)*‖Dz‖^2-(3*(B+J)^2/(2*c₀)+D) ≤
        (∑ i, (P i+c i)*Dz (horizonWrittenBasis i))-d*v x/(v x+τ) := by
  dsimp only
  let z := fun y => Real.log ((m+τ)/(v y+τ))
  let Z := fderiv ℝ z x
  let Az := horizonWrittenAD A Z
  let P := Az+horizonWrittenJ b (v x) τ
  have hN := add_pos_of_nonneg_of_pos hV hτ
  have hM := add_pos hm hτ
  have hz (i : Fin 3) : Z (horizonWrittenBasis i) = -fderiv ℝ v x (horizonWrittenBasis i)/(v x+τ) :=
    horizon_log_gradient hv hN hM _
  have hp (i : Fin 3) : P i =
      -((∑ j, A i j*fderiv ℝ v x (horizonWrittenBasis j))+b i*v x)/(v x+τ) :=
    horizon_moser_actual_log_flux_coordinate A b v hv hN hM i
  have hE := hA (horizonWrittenDualVector Z)
  rw [horizon_written_dual_vector_norm] at hE
  have hRead : c₀*‖Z‖^2 ≤ ∑ i : Fin 3,
      (∑ j : Fin 3, A i j * Z (horizonWrittenBasis j))*Z (horizonWrittenBasis i) := hE
  constructor
  · rw [horizon_written_dual_inner_read]
    exact (mul_nonneg hc₀.le (sq_nonneg _)).trans hRead
  · have h := horizon_moser_log_source_coercive A (fun i => fderiv ℝ v x (horizonWrittenBasis i))
      b c hV hτ hc₀ hB hJ hb hc hd
    have hG : c₀*(∑ i : Fin 3, (-fderiv ℝ v x (horizonWrittenBasis i)/(v x+τ))^2) ≤
        ∑ i, (∑ j, A i j*(-fderiv ℝ v x (horizonWrittenBasis j)/(v x+τ)))*
          (-fderiv ℝ v x (horizonWrittenBasis i)/(v x+τ)) := by
      rw [horizon_written_dual_euclidean_square] at hRead
      have hz' (i : Fin 3) : Z ((EuclideanSpace.basisFun (Fin 3) ℝ) i) = _ := hz i
      simpa only [hz,hz'] using hRead
    change c₀/2*‖Z‖^2-(3*(B+J)^2/(2*c₀)+D) ≤
      (∑ i, (P i+c i)*Z (horizonWrittenBasis i))-d*v x/(v x+τ)
    rw [show ‖Z‖^2 = _ from horizon_written_dual_euclidean_square Z]
    have hz' (i : Fin 3) : Z ((EuclideanSpace.basisFun (Fin 3) ℝ) i) = _ := hz i
    simpa only [hz,hz',hp,Fintype.card_fin,Nat.cast_ofNat] using h hG

end
end EMClassification
#print axioms EMClassification.horizon_written_vector_norm_le_three_of_axis_bound
#print axioms EMClassification.horizon_written_actual_A_operator_bound
#print axioms EMClassification.horizon_written_log_J_norm_bound
#print axioms EMClassification.horizon_written_actual_log_coercive_vectors