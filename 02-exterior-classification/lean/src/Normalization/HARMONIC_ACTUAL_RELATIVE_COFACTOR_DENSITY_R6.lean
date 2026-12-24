import TOD2_NORM_HARMONIC_ACTUAL_RELATIVE_END_DET_R3
import TOD2_NORM_HARMONIC_ACTUAL_RELATIVE_TWO_JET_SQRT_R5
import TOD2_NORM_HARMONIC_ACTUAL_RELATIVE_TWO_JET_INVERSE_ONE
import TOD2_NORM_ACTUAL_HARMONIC_REST_MATRIX_LIMITS_R4

/-! The actual physical density is minus its true cofactor matrix
divided by √(-det g). This avoids an independent assumed inverse
jet. Each cofactor is the determinant of the same written matrix
with one row replaced by a literal constant unit row. -/
namespace EMClassification
open Set Filter Function
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem norm_actual_relative_end_adjugate_two_jet
    {I:Type*} [Fintype I] [DecidableEq I]
    (g:SpaceModel→Matrix I I ℝ) (g₀:Matrix I I ℝ) (O:Set SpaceModel) (δ:ℝ) (δ0:0≤δ)
    (W:∀i j,∃ A≥0,NormActualRelativeEndTwoJet (fun y=>g y i j) (g₀ i j) O δ A)
    (i j:I) :
    ∃B≥0,NormActualRelativeEndTwoJet (fun y=>(g y).adjugate i j) (g₀.adjugate i j) O δ B := by
  let V:=fun y=>(g y).updateRow j (Pi.single i 1)
  let V₀:=g₀.updateRow j (Pi.single i 1)
  have H (a b:I) : ∃ A≥0,NormActualRelativeEndTwoJet (fun y=>V y a b) (V₀ a b) O δ A := by
    by_cases B:a=j
    · subst a
      refine ⟨0,le_rfl,fun x _=>?_⟩
      let c:ℝ:=(Pi.single i (1:ℝ):I→ℝ) b
      have U : (fun y:SpaceModel=>V y j b)=(fun _=>c) := by
        funext y
        simp [V,Matrix.updateRow_apply,c]
      have L : V₀ j b=c := by simp [V₀,Matrix.updateRow_apply,c]
      rw [U,L]
      refine ⟨contDiffAt_const,by simp,fun k=>?_,fun k l=>?_⟩
      · simp [normActualOrdinaryPartial]
      · have E : normActualOrdinaryPartial (fun _:SpaceModel=>c) (endUnitAxis k)=(fun _=>0) := by
          funext y
          simp [normActualOrdinaryPartial]
        rw [E]
        simp [normActualOrdinaryPartial]
    · simpa [V,V₀,Matrix.updateRow_apply,B] using W a b
  simpa only [V,V₀,Matrix.adjugate_apply] using
    norm_actual_relative_end_determinant_two_jet V V₀ O δ δ0 H

def normActualWrittenLorentzDensity (g:SpaceModel→Matrix Ix4 Ix4 ℝ)
    (x:SpaceModel) (i j:Ix4) : ℝ:=
  -(Real.sqrt (-(g x).det))⁻¹ * (g x).adjugate i j

theorem norm_actual_written_Lorentz_density_is_original_inverse_times_volume
    (g:SpaceModel→Matrix Ix4 Ix4 ℝ) (x:SpaceModel) (i j:Ix4)
    (D:(g x).det<0) :
    normActualWrittenLorentzDensity g x i j= Real.sqrt |(g x).det| * ((g x)⁻¹) i j := by
  let s:=Real.sqrt (-(g x).det)
  have s0 : 0<s := Real.sqrt_pos.mpr (neg_pos.mpr D)
  have sq : s^2= -(g x).det := Real.sq_sqrt (neg_nonneg.mpr D.le)
  unfold normActualWrittenLorentzDensity
  rw [abs_of_neg D,Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  change -s⁻¹*(g x).adjugate i j=s*((g x).det⁻¹*(g x).adjugate i j)
  field_simp [s0.ne',D.ne]
  nlinarith only [congrArg (fun r:ℝ=>r*(g x).adjugate i j) sq]

theorem norm_actual_original_flat_adjugate_is_negative_metric (i j:Ix4) :
    originalRestFlatMetric.adjugate i j= -originalRestFlatMetric i j := by
  have D := congrArg (fun g:Matrix Ix4 Ix4 ℝ=>g i j) originalRestFlatMetric_inverse
  rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,
    originalRestFlatMetric_det] at D
  norm_num at D ⊢
  linarith only [D]

end
end EMClassification
#print axioms EMClassification.norm_actual_relative_end_adjugate_two_jet
#print axioms EMClassification.norm_actual_written_Lorentz_density_is_original_inverse_times_volume
#print axioms EMClassification.norm_actual_original_flat_adjugate_is_negative_metric
