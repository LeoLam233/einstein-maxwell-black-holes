import TOD6_OTHER_END_ACTUAL_WRITTEN_SCALE_ABS_AMBIENT_NORMAL
open Set Filter Matrix
open scoped Topology Matrix BigOperators
namespace EMClassification
noncomputable section

/-- Raising the genuine cooriented row and normalizing it recovers the same
spatial unit vector, not just its pairing with a chosen test field. -/
theorem other_end_actual_native_written_unit_conormal_is_the_same_cooriented_physical_vector
    (h : Matrix Ix3 Ix3 ℝ) (I : SpaceModel → Matrix Ix3 Ix3 ℝ)
    (f : SpaceModel → ℝ) (x v : SpaceModel) (c : ℝ) (hc : 0 < c)
    (hDet : IsUnit h.det) (hI : I x = h⁻¹) (hUnit : endMatrixPair h v v = 1)
    (hRow : ∀ w, fderiv ℝ f x w = c * endMatrixPair h w v) :
    otherEndWrittenUnitConormal I f x = v := by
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
  have hL := other_end_actual_written_scale_is_absolute_same_ambient_normal
    h I f x v c c hDet hI hUnit hRow rfl
  rw [abs_of_pos hc] at hL
  rw [otherEndWrittenUnitConormal,hL,hQ,smul_smul,inv_mul_cancel₀ hc.ne',one_smul]

end
end EMClassification
#print axioms EMClassification.other_end_actual_native_written_unit_conormal_is_the_same_cooriented_physical_vector
