import TOD6_HORIZON_LORENTZ_ROWS_COLS_R2
import TOD6_HORIZON_LORENTZ_GRAM_CONTINUOUS_R7

open Set Function
open scoped BigOperators
namespace EMClassification
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Physical return columns are obtained by paired source dual
coordinates and target metric pairings. Thus the controlling
coefficient really is the time–time matrix element. -/
theorem horizon_lorentz_operator_norm_between_frames
    (hDim : Module.finrank ℝ E = 4) (B C : E →L[ℝ] E →L[ℝ] ℝ)
    (hC : ∀ x y, C x y = C y x)
    (p q : Fin 4 → E)
    (hp : ∀ i j, B (p i) (p j) = if i = j then horizonLorentzFrameSign i else 0)
    (hq : ∀ i j, C (q i) (q j) = if i = j then horizonLorentzFrameSign i else 0)
    (L : E ≃L[ℝ] E) (hL : ∀ x y, C (L x) (L y) = B x y)
    {D Q : ℝ} (hD : 0 ≤ D) (hQ : 0 ≤ Q)
    (hpB : ∀ j, ‖(horizonLorentzFrameSign j) • B (p j)‖ ≤ D)
    (hqB : ∀ i, ‖q i‖ ≤ Q) :
    ‖L.toContinuousLinearMap‖ ≤ (16*Q*D) * (|C (q 0) (L (p 0))|+1) := by
  let A := fun i j : Fin 4 => horizonLorentzFrameSign i * C (q i) (L (p j))
  let P := fun j => horizonLorentzFrameSign j • B (p j)
  let B' := horizonForgetBilinear B
  let C' := horizonForgetBilinear C
  obtain ⟨hR,hCols⟩ := horizon_lorentz_rows_columns_between hDim B' C' hC p q hp hq L.toLinearEquiv hL
  have hRead (x : E) : L x = ∑ i, (∑ j, A i j * P j x) • q i := by
    have hP := horizon_lorentz_frame_expansion hDim B' p horizonLorentzFrameSign
      horizonLorentzFrameSign_mul hp x
    have hQ' := horizon_lorentz_frame_expansion hDim C' q horizonLorentzFrameSign
      horizonLorentzFrameSign_mul hq (L x)
    calc
      _ = ∑ i, (horizonLorentzFrameSign i * C (q i) (L x)) • q i := hQ'.symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [show L x = L (∑ j : Fin 4, (horizonLorentzFrameSign j * B (p j) x) • p j) from congrArg L hP.symm]
        simp only [map_sum,map_smul,smul_eq_mul]
        rw [Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        change horizonLorentzFrameSign i * ((horizonLorentzFrameSign j * B (p j) x) * C (q i) (L (p j))) =
          (horizonLorentzFrameSign i * C (q i) (L (p j))) * (horizonLorentzFrameSign j * B (p j) x)
        ring
  have h := horizon_lorentz_matrix_norm_bound L.toContinuousLinearMap A q P hQ hD hqB hpB hRead hR hCols
  simpa [A,horizonLorentzFrameSign,abs_neg] using h

end
end EMClassification
#print axioms EMClassification.horizon_lorentz_operator_norm_between_frames

