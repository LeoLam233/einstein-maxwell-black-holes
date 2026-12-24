import TOD6_OTHER_END_ACTUAL_WRITTEN_NORMAL_DERIVATIVES_NATIVE_SLOTS_R5
import TOD6_OTHER_END_ACTUAL_CUT_BILINEAR_SAME_POINT_READ
import TOD6_OTHER_END_ACTUAL_NORMAL_DERIVATIVE_TANGENT_UNIT_PRICES
open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section


/-- Tangential Hessian data from the same original null graph and the
differentiated metric-unit constraint together control the full
Cartesian normal derivative along that sheet, without assigning a
derivative to the max of the two physical continuations. -/
theorem other_end_actual_scalar_slots_tangent_hessian_pays_same_unit_normal_derivative
    (h : SpatialCov2) (v : SpaceModel → SpaceModel) (s f : SpaceModel → ℝ)
    (x w : SpaceModel) (γ : SpaceModel → SpaceModel) (K : SpaceModel → ℝ) (n : ℝ)
    (hh : ∀ i j, DifferentiableAt ℝ (fun y => h y i j) x) (hv : DifferentiableAt ℝ v x)
    (hs : DifferentiableAt ℝ s x) (hf : ContDiffAt ℝ (1+1) f x)
    (hS : 0 < s x) (hN : |n| = s x)
    (hUnit : ∀ᶠ y in 𝓝 x, endMatrixPair (h y) (v y) (v y) = 1)
    (hRow : ∀ u, ∀ᶠ y in 𝓝 x, fderiv ℝ f y u = s y * endMatrixPair (h y) (v y) u)
    (hTG : ∀ u, endMatrixPair (h x) (v x) u = 0 →
      fderiv ℝ (fderiv ℝ f) x w u-fderiv ℝ f x (γ u) = K u * n)
    (c C DG DK DN M : ℝ) (hc : 0 < c)
    (hC : 0 ≤ C) (hDG : 0 ≤ DG) (hDK : 0 ≤ DK) (hDN : 0 ≤ DN)
    (hFloor : ∀ u, c*‖u‖^2 ≤ endMatrixPair (h x) u u) (hSym : ∀ a b, endMatrixPair (h x) a b = endMatrixPair (h x) b a)
    (hV : ‖v x‖ ≤ M)
    (hG : ∀ u, |endMatrixPair (h x) (v x) (γ u)| ≤ DG * ‖u‖)
    (hK : ∀ u, |K u| ≤ DK * ‖u‖)
    (dh : Matrix Ix3 Ix3 ℝ) (hdh : dh = fun i j => fderiv ℝ (fun y => h y i j) x w)
    (hH : ∀ u, |endMatrixPair dh (v x) u| ≤ C * ‖u‖)
    (hDH : |endMatrixPair dh (v x) (v x)| ≤ 2*DN) :
    ‖fderiv ℝ v x w‖ ≤ ((DG+DK+C)/c)+DN*M := by
  subst dh
  let A := otherEndCutBilinearWritten (h x)
  let B : SpaceModel →ₗ[ℝ] SpaceModel →ₗ[ℝ] ℝ := {
    toFun := fun a => (A a).toLinearMap
    map_add' := by intro a b; ext z; exact congrArg (fun l : SpaceModel →L[ℝ] ℝ => l z) (map_add A a b)
    map_smul' := by intro a b; ext z; exact congrArg (fun l : SpaceModel →L[ℝ] ℝ => l z) (map_smul A a b) }
  have hRead (a b : SpaceModel) : B a b = endMatrixPair (h x) a b :=
    other_end_actual_cut_bilinear_written_reads_matrix _ _ _
  refine other_end_actual_normal_derivative_from_tangential_and_unit_prices
    B (v x) (fderiv ℝ v x w) c (DG+DK+C) DN M hc (by positivity) hDN
    (fun u => by rw [hRead]; exact hFloor u) (fun a b => by rw [hRead,hRead]; exact hSym a b)
    (by rw [hRead]; exact hUnit.self_of_nhds) hV ?_ ?_
  · intro u hu
    rw [hRead] at hu
    rw [hRead]
    have h1 := other_end_actual_written_row_derivative_from_native_slots h v s f x w u hh hv hs hf (hRow u)
    have h2 := (hRow (γ u)).self_of_nhds
    have h3 := hTG u hu
    rw [h1,h2,hu,mul_zero,zero_add] at h3
    have hRead : s x*endMatrixPair (h x) (fderiv ℝ v x w) u =
        s x*endMatrixPair (h x) (v x) (γ u)+K u*n - s x*endMatrixPair (fun i j => fderiv ℝ (fun y => h y i j) x w) (v x) u := by
      linarith only [h3]
    apply (le_of_mul_le_mul_left ?_ hS)
    rw [←abs_of_pos hS,←abs_mul,hRead,abs_of_pos hS]
    calc
      _ ≤ |s x * endMatrixPair (h x) (v x) (γ u)| + |K u*n| +
          |s x * endMatrixPair (fun i j => fderiv ℝ (fun y => h y i j) x w) (v x) u| := by
        exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ (s x)*(DG*‖u‖)+(DK*‖u‖)*(s x)+(s x)*(C*‖u‖) := by
        simp only [abs_mul,hN,abs_of_pos hS]
        exact add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left (hG u) hS.le)
          (mul_le_mul_of_nonneg_right (hK u) hS.le))
          (mul_le_mul_of_nonneg_left (hH u) hS.le)
      _ = _ := by ring
  · rw [hRead]
    rw [other_end_actual_written_unit_derivative_from_native_slots h v x w hh hv hUnit hSym,
      abs_div,abs_neg,show |(2:ℝ)| = 2 by norm_num]
    exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr (by simpa only [mul_comm DN] using hDH)

end
end EMClassification
#print axioms EMClassification.other_end_actual_scalar_slots_tangent_hessian_pays_same_unit_normal_derivative
