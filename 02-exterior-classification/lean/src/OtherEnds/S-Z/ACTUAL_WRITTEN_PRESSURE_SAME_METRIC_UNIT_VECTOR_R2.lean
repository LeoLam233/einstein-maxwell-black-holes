import TOD6_OTHER_END_ACTUAL_WRITTEN_NORMALIZED_PAIRING
open Set Filter Function Matrix
open scoped Matrix BigOperators
namespace EMClassification
noncomputable section

/-- Same physical cooriented derivative and metric inverse determine
the actual normalized spatial pressure. Provides the full pointwise
bridge from the signed defining scalar to the two-form row identity. -/
theorem other_end_actual_written_pressure_reads_same_metric_unit_vector
    (h : Matrix Ix3 Ix3 ℝ) (I : SpaceModel → Matrix Ix3 Ix3 ℝ)
    (f : SpaceModel → ℝ) (U : SpaceModel → SpaceModel) (x v : SpaceModel)
    (κ : ℝ) (hκ : 0 < κ) (hh : IsUnit h.det) (hI : I x = h⁻¹)
    (hD : ∀ u : SpaceModel, fderiv ℝ f x u = κ * endMatrixPair h u v)
    (hU : endMatrixPair h v v = 1) :
    otherEndWrittenInwardPairing I f U x = endMatrixPair h (U x) v := by
  let d := fun i : Ix3 => fderiv ℝ f x (endUnitAxis i)
  let V : Ix3 → ℝ := fun i => v i
  have hd : d = fun i => κ*(h *ᵥ V) i := by
    funext i
    change fderiv ℝ f x (endUnitAxis i) = _
    rw [hD]
    congr 1
    unfold endMatrixPair Matrix.mulVec dotProduct
    simp [endUnitAxis,V]
  have hsum : (∑ i : Ix3, d i*v i) = κ := by
    rw [hd]
    simp_rw [mul_assoc]
    rw [←Finset.mul_sum]
    have hEq : (∑ i : Ix3, (h *ᵥ V) i * v i) = endMatrixPair h v v := by
      unfold Matrix.mulVec dotProduct endMatrixPair
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hEq,hU,mul_one]
  have hr (i : Ix3) : (∑ j : Ix3, I x i j * d j) = κ * v i := by
    have hv : h⁻¹ *ᵥ (h *ᵥ V) = V := by
      rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul h hh,Matrix.one_mulVec]
    rw [hI,hd]
    have hEq := congrArg (fun z : Ix3 → ℝ => κ * z i) hv
    rw [←hEq]
    change (∑ j : Ix3, h⁻¹ i j * (κ*((h *ᵥ V) j))) = _
    rw [Matrix.mulVec,dotProduct,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have ha : fderiv ℝ f x (U x) = κ * (∑ i : Ix3, ∑ j : Ix3, h i j * U x i * v j) := hD (U x)
  have hread := other_end_actual_written_normalized_pairing_has_no_scale h (I x) v (U x)
    d κ (fderiv ℝ f x (U x)) hκ hr hsum ha
  change (fderiv ℝ f x (U x)) / Real.sqrt (∑ i, d i * ∑ j, I x i j*d j) = _
  exact hread

end
end EMClassification
#print axioms EMClassification.other_end_actual_written_pressure_reads_same_metric_unit_vector