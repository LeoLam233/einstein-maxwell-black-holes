import TOD6_OTHER_END_ACTUAL_SAME_RAISED_CONORMAL_UNIT_METRIC_R3
open Set Filter Matrix
open scoped Topology Matrix BigOperators
namespace EMClassification
noncomputable section

/-- The denominator of the spatial normal is exactly the absolute
normal derivative of the same ambient null defining scalar. This
bridge keeps both possible ambient signs. -/
theorem other_end_actual_written_scale_is_absolute_same_ambient_normal
    (h : Matrix Ix3 Ix3 ℝ) (I : SpaceModel → Matrix Ix3 Ix3 ℝ)
    (f : SpaceModel → ℝ) (x v : SpaceModel) (c n : ℝ)
    (hDet : IsUnit h.det) (hI : I x = h⁻¹)
    (hUnit : endMatrixPair h v v = 1)
    (hRow : ∀ w, fderiv ℝ f x w = c * endMatrixPair h w v)
    (hN : |n| = |c|) :
    otherEndWrittenConormalLength I f x = |n| := by
  let d := fderiv ℝ f x
  let V : Ix3 → ℝ := fun i => v i
  let D : Ix3 → ℝ := fun i => d (endUnitAxis i)
  have hD : D = fun i => c * (h *ᵥ V) i := by
    funext i
    change d (endUnitAxis i) = _
    rw [hRow]
    congr 1
    unfold endMatrixPair Matrix.mulVec dotProduct
    simp [endUnitAxis,V]
  have hV : h⁻¹ *ᵥ (h *ᵥ V) = V := by
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul h hDet,Matrix.one_mulVec]
  have hQ : otherEndWrittenRaisedConormal I f x = c • v := by
    ext i
    change (I x *ᵥ D) i = c * V i
    rw [hI,hD]
    have hEq := congrArg (fun z : Ix3 → ℝ => c*z i) hV
    rw [←hEq]
    change (∑ j : Ix3, h⁻¹ i j * (c*((h *ᵥ V) j))) = _
    rw [Matrix.mulVec,dotProduct,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  unfold otherEndWrittenConormalLength
  rw [hQ,show fderiv ℝ f x (c • v) = c * fderiv ℝ f x v by rw [map_smul,smul_eq_mul],
    hRow,hUnit,mul_one,hN]
  simpa only [pow_two] using (Real.sqrt_sq_eq_abs c)

end
end EMClassification
#print axioms EMClassification.other_end_actual_written_scale_is_absolute_same_ambient_normal
