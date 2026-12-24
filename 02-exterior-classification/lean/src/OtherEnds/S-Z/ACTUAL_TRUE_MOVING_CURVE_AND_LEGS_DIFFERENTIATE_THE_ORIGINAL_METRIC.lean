import TOD6_OTHER_END_ACTUAL_WRITTEN_PAIRING_PRICE_FROM_JETS
open Set Filter Function
open scoped Topology BigOperators Matrix
namespace EMClassification
noncomputable section

/-- Differentiate the actual cut metric along a non-affine parametrized
curve and two independently moving native tangent vectors. -/
theorem other_end_actual_true_moving_curve_metric_derivative_in_all_slots
    (h : SpatialCov2) (r u v : ℝ → SpaceModel) (t₀ : ℝ) (dr du dv : SpaceModel)
    (hR : HasDerivAt r dr t₀) (hU : HasDerivAt u du t₀) (hV : HasDerivAt v dv t₀)
    (hh : ∀ i j, DifferentiableAt ℝ (fun y => h y i j) (r t₀)) :
    HasDerivAt (fun t => endMatrixPair (h (r t)) (u t) (v t))
      (endMatrixPair (endMatrixDiff h (r t₀) dr) (u t₀) (v t₀) +
        endMatrixPair (h (r t₀)) du (v t₀) + endMatrixPair (h (r t₀)) (u t₀) dv) t₀ := by
  let dh := endMatrixDiff h (r t₀) dr
  let hP (i : Ix3) : SpaceModel →L[ℝ] ℝ := EuclideanSpace.proj i
  have huI (i : Ix3) : HasDerivAt (fun t => u t i) (du i) t₀ := by
    exact (hP i).hasFDerivAt.comp_hasDerivAt t₀ hU
  have hvI (i : Ix3) : HasDerivAt (fun t => v t i) (dv i) t₀ := by
    exact (hP i).hasFDerivAt.comp_hasDerivAt t₀ hV
  have hF (i j : Ix3) : HasDerivAt (fun t => h (r t) i j) (dh i j) t₀ :=
    (hh i j).hasFDerivAt.comp_hasDerivAt t₀ hR
  have hW (i j : Ix3) :
      HasDerivAt (fun t => h (r t) i j * u t i * v t j)
        ((dh i j*u t₀ i+h (r t₀) i j*du i)*v t₀ j+(h (r t₀) i j*u t₀ i)*dv j) t₀ := by
    have he := ((hF i j).mul (huI i)).mul (hvI j)
    have hEq :
        (((fun t => h (r t) i j) * (fun t => u t i)) * (fun t => v t j)) =
          (fun t => h (r t) i j * u t i * v t j) := rfl
    rw [hEq] at he
    simpa only [Pi.mul_apply] using he
  have hJ : HasDerivAt (fun t =>
      ∑ i : Ix3, ∑ j : Ix3, h (r t) i j * u t i * v t j)
      (∑ i : Ix3, ∑ j : Ix3,
        ((dh i j*u t₀ i+h (r t₀) i j*du i)*v t₀ j+(h (r t₀) i j*u t₀ i)*dv j)) t₀ := by
    exact HasDerivAt.fun_sum (fun i _ => HasDerivAt.fun_sum (fun j _ => hW i j))
  have he : (∑ i : Ix3, ∑ j : Ix3,
     ((dh i j*u t₀ i+h (r t₀) i j*du i)*v t₀ j+(h (r t₀) i j*u t₀ i)*dv j)) =
    endMatrixPair dh (u t₀) (v t₀) + endMatrixPair (h (r t₀)) du (v t₀) +
      endMatrixPair (h (r t₀)) (u t₀) dv := by
    simp only [endMatrixPair,add_mul,Finset.sum_add_distrib]
  unfold endMatrixPair at *
  rw [←he]
  exact hJ


end
end EMClassification
#print axioms EMClassification.other_end_actual_true_moving_curve_metric_derivative_in_all_slots
