import TOD6_OTHER_END_ACTUAL_SCALAR_SLOTS_TANGENT_HESSIAN_NORMAL_PRICE_R5
import TOD2_NORM_KOSZUL_VECTOR_PRICES
open Set Filter Function
open scoped Topology Matrix ContDiff
namespace EMClassification
noncomputable section

/-- The original spatial Christoffel, K and metric slots pay the
ordinary first derivative of the same physical unit normal, at a
one-sided continued sheet's true center. The bound is in the genuine
Cartesian norm of the marked end. -/
theorem other_end_actual_native_unit_normal_price_from_same_three_cut_terms
    (h K : SpatialCov2) (v : SpaceModel → SpaceModel) (s f : SpaceModel → ℝ)
    (x w : SpaceModel) (n A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hh : ∀ i j, ContDiffAt ℝ 1 (fun y => h y i j) x)
    (hv : DifferentiableAt ℝ v x) (hs : DifferentiableAt ℝ s x) (hf : ContDiffAt ℝ (1+1) f x)
    (hS : 0 < s x) (hN : |n| = s x)
    (hH : ∀ i j, |h x i j| ≤ 2) (hI : ∀ i j, |(h x)⁻¹ i j| ≤ 2)
    (hK : ∀ i j, |K x i j| ≤ B)
    (hD : ∀ i j, ‖fderiv ℝ (fun y => h y i j) x‖ ≤ A)
    (hFloor : ∀ u, (1/2:ℝ)*‖u‖^2 ≤ endMatrixPair (h x) u u)
    (hSym : ∀ a b, endMatrixPair (h x) a b = endMatrixPair (h x) b a)
    (hUnit : ∀ᶠ y in 𝓝 x, endMatrixPair (h y) (v y) (v y) = 1)
    (hRow : ∀ u, ∀ᶠ y in 𝓝 x, fderiv ℝ f y u = s y * endMatrixPair (h y) (v y) u)
    (hTG : ∀ u, endMatrixPair (h x) (v x) u = 0 →
      fderiv ℝ (fderiv ℝ f) x w u -
        fderiv ℝ f x (normCutIntrinsicGamma h x w u) = endMatrixPair (K x) w u*n) :
    ‖fderiv ℝ v x w‖ ≤ 18000*(A+B)*‖w‖ := by
  let dh : Matrix Ix3 Ix3 ℝ := fun i j => fderiv ℝ (fun y => h y i j) x w
  have hVel : ‖v x‖ ≤ 2 := by
    have he := hFloor (v x)
    rw [hUnit.self_of_nhds] at he
    nlinarith only [he,norm_nonneg (v x)]
  have hHder (u : SpaceModel) :
      |endMatrixPair dh (v x) u| ≤ 18*A*‖w‖*‖u‖ := by
    have hb := endMatrixDiff_bound hD w (v x) u
    have h0 : 0 ≤ 9*(A*‖w‖) := by positivity
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hVel h0) (norm_nonneg u)
    exact hb.trans (by nlinarith only [h1])
  have hG (u : SpaceModel) : |endMatrixPair (h x) (v x) (normCutIntrinsicGamma h x w u)| ≤ (8748*A*‖w‖)*‖u‖ := by
    have he := endMatrixPair_bound hH (v x) (normCutIntrinsicGamma h x w u)
    have hm := norm_original_gamma_tangent_vector_price h x w u 2 A (by norm_num) hI hD
    apply he.trans
    calc
      _ ≤ (9*2*2) * ((243/2)*2*A*‖w‖*‖u‖) := mul_le_mul
        (mul_le_mul_of_nonneg_left hVel (by norm_num)) hm (norm_nonneg _) (by norm_num)
      _ = _ := by ring
  have hHin : |endMatrixPair dh (v x) (v x)| ≤ (2:ℝ)*(18*A*‖w‖) :=
    by
      have h0 : 0 ≤ 18*A*‖w‖ := by positivity
      have h1 := mul_le_mul_of_nonneg_left hVel h0
      exact (hHder (v x)).trans (by nlinarith only [h1])
  have hM := other_end_actual_scalar_slots_tangent_hessian_pays_same_unit_normal_derivative
    h v s f x w (normCutIntrinsicGamma h x w) (endMatrixPair (K x) w) n
    (fun i j => (hh i j).differentiableAt (by simp)) hv hs hf hS hN hUnit hRow hTG
    (1/2) (18*A*‖w‖) (8748*A*‖w‖) (9*B*‖w‖) (18*A*‖w‖) 2
    (by norm_num) (by positivity) (by positivity) (by positivity) (by positivity)
    hFloor hSym hVel hG (fun u => endMatrixPair_bound hK w u) dh rfl hHder hHin
  apply hM.trans
  have hnon : 0 ≤ A * ‖w‖ := mul_nonneg hA (norm_nonneg w)
  have hnon' : 0 ≤ B * ‖w‖ := mul_nonneg hB (norm_nonneg w)
  nlinarith only [hnon,hnon']

end
end EMClassification
#print axioms EMClassification.other_end_actual_native_unit_normal_price_from_same_three_cut_terms
