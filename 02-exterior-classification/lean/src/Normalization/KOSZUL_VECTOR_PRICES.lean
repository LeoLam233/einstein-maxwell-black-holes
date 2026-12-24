import TOD2_NORM_INTRINSIC_CURVATURE_PRICE_R3
import TOD2_NORM_FAR_INVERSE_PRICE_R2

/-! Pay the intrinsic Christoffel symbols in arbitrary tangent
directions of the original chart, so the same estimates also hold
in the physical orthonormal frame without derivative-of-frame loss. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped BigOperators ContDiff Matrix Topology Manifold
noncomputable section
set_option maxRecDepth 4120
set_option maxHeartbeats 2700000
local notation "E" => SpaceModel

theorem norm_cut_Koszul_cov_physical_price (h : SpatialCov2) (x U V : E) (A : ℝ)
    (d : ∀a b,‖fderiv ℝ (fun y=>h y a b) x‖≤A) (i : Ix3) :
    |normCutKoszulCov h x U V i|≤(27/2)*A*‖U‖*‖V‖ := by
  let e := endUnitAxis i
  have en : ‖e‖=1 := norm_original_end_axis_unit i
  have p₁ := endMatrixDiff_bound d U V e
  have p₂ := endMatrixDiff_bound d V U e
  have p₃ := endMatrixDiff_bound d e U V
  rw [en,mul_one] at p₁ p₂
  rw [en,mul_one] at p₃
  unfold normCutKoszulCov
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  have h₁ := abs_sub (endMatrixPair (endMatrixDiff h x U) V e+
    endMatrixPair (endMatrixDiff h x V) U e) (endMatrixPair (endMatrixDiff h x e) U V)
  have h₂ := abs_add_le (endMatrixPair (endMatrixDiff h x U) V e)
    (endMatrixPair (endMatrixDiff h x V) U e)
  nlinarith only [p₁,p₂,p₃,h₁,h₂]

theorem norm_cut_intrinsic_gamma_arbitrary_slots_price (h : SpatialCov2) (x U V : E) (H A : ℝ)
    (hH : 0≤H) (inv : ∀a b,|((h x)⁻¹) a b|≤H)
    (d : ∀a b,‖fderiv ℝ (fun y=>h y a b) x‖≤A) (k : Ix3) :
    |normCutIntrinsicGamma h x U V k|≤(81/2)*H*A*‖U‖*‖V‖ := by
  change |∑i,((h x)⁻¹) k i*normCutKoszulCov h x U V i|≤_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤∑_i:Ix3,H*((27/2)*A*‖U‖*‖V‖) := Finset.sum_le_sum (fun i _=>by
      rw [abs_mul]; exact mul_le_mul (inv k i) (norm_cut_Koszul_cov_physical_price h x U V A d i)
        (abs_nonneg _) hH)
    _ = _ := by simp; ring

theorem norm_original_vector_by_three_actual_slots (V : E) (C : ℝ)
    (price : ∀i,|V i|≤C) : ‖V‖≤3*C := by
  conv_lhs => rw [←sum_smul_endUnitAxis V]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑_i:Ix3,C := Finset.sum_le_sum (fun i _=>by
      rw [norm_smul,Real.norm_eq_abs,norm_original_end_axis_unit,mul_one]
      exact price i)
    _ = _ := by simp

theorem norm_original_gamma_tangent_vector_price (h : SpatialCov2) (x U V : E) (H A : ℝ)
    (hH : 0≤H) (inv : ∀a b,|((h x)⁻¹) a b|≤H)
    (d : ∀a b,‖fderiv ℝ (fun y=>h y a b) x‖≤A) :
    ‖normCutIntrinsicGamma h x U V‖≤(243/2)*H*A*‖U‖*‖V‖ :=
  (norm_original_vector_by_three_actual_slots _ _
     (norm_cut_intrinsic_gamma_arbitrary_slots_price h x U V H A hH inv d)).trans_eq (by ring)

end
end EMClassification
#print axioms EMClassification.norm_cut_Koszul_cov_physical_price
#print axioms EMClassification.norm_cut_intrinsic_gamma_arbitrary_slots_price
#print axioms EMClassification.norm_original_gamma_tangent_vector_price
