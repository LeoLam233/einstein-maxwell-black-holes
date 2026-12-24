import TOD6_OTHER_END_ACTUAL_WRITTEN_PAIRING_PRICE_FROM_JETS
open Set Filter Function
open scoped Topology BigOperators Matrix
namespace EMClassification
noncomputable section

/-- Differentiate the written spatial metric with moving legs along the
actual affine line, directly from the nine scalar metric jets. -/
theorem other_end_actual_written_metric_line_all_three_typed_terms
    (h : SpatialCov2) (u v : SpaceModel → SpaceModel) (x w : SpaceModel)
    (hh : ∀ i j, DifferentiableAt ℝ (fun y => h y i j) x)
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    let r := normCutLine x w
    let dh : Matrix Ix3 Ix3 ℝ := fun i j => fderiv ℝ (fun y => h y i j) x w
    let du := fderiv ℝ u x w
    let dv := fderiv ℝ v x w
    HasDerivAt (fun t => endMatrixPair (h (r t)) (u (r t)) (v (r t)))
      (endMatrixPair dh (u x) (v x) + endMatrixPair (h x) du (v x) +
        endMatrixPair (h x) (u x) dv) 0 := by
  intro r dh du dv
  have hx : r 0 = x := by simp [r,normCutLine]
  have hu' : HasDerivAt (u ∘ r) du 0 := norm_cut_line_derivative u (x:=x) (A:=w) hu
  have hv' : HasDerivAt (v ∘ r) dv 0 := norm_cut_line_derivative v (x:=x) (A:=w) hv
  let hP (i : Ix3) : SpaceModel →L[ℝ] ℝ := EuclideanSpace.proj i
  have huI (i : Ix3) : HasDerivAt (fun t => u (r t) i) (du i) 0 := by
    exact (hP i).hasFDerivAt.comp_hasDerivAt 0 hu'
  have hvI (i : Ix3) : HasDerivAt (fun t => v (r t) i) (dv i) 0 := by
    exact (hP i).hasFDerivAt.comp_hasDerivAt 0 hv'
  have hF (i j : Ix3) : HasDerivAt (fun t => h (r t) i j) (dh i j) 0 :=
    norm_cut_line_derivative (fun y => h y i j) (x:=x) (A:=w) (hh i j)
  have hW (i j : Ix3) :
      HasDerivAt (fun t => h (r t) i j * u (r t) i * v (r t) j)
        ((dh i j*u x i+h x i j*du i)*v x j+(h x i j*u x i)*dv j) 0 := by
    have he := ((hF i j).mul (huI i)).mul (hvI j)
    have hEq :
        (((fun t => h (r t) i j) * (fun t => u (r t) i)) * (fun t => v (r t) j)) =
          (fun t => h (r t) i j * u (r t) i * v (r t) j) := rfl
    rw [hEq] at he
    simpa only [Pi.mul_apply,hx] using he
  have hJ : HasDerivAt (fun t =>
      ∑ i : Ix3, ∑ j : Ix3, h (r t) i j * u (r t) i * v (r t) j)
      (∑ i : Ix3, ∑ j : Ix3,
        ((dh i j*u x i+h x i j*du i)*v x j+(h x i j*u x i)*dv j)) 0 := by
    exact HasDerivAt.fun_sum (fun i _ => HasDerivAt.fun_sum (fun j _ => hW i j))
  have he : (∑ i : Ix3, ∑ j : Ix3,
     ((dh i j*u x i+h x i j*du i)*v x j+(h x i j*u x i)*dv j)) =
    endMatrixPair dh (u x) (v x) + endMatrixPair (h x) du (v x) +
      endMatrixPair (h x) (u x) dv := by
    simp only [endMatrixPair,add_mul,Finset.sum_add_distrib]
  unfold endMatrixPair at *
  rw [←he]
  simpa only [hx] using hJ

end
end EMClassification
#print axioms EMClassification.other_end_actual_written_metric_line_all_three_typed_terms
