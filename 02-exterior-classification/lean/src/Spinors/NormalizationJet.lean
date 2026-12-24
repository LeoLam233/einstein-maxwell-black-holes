import integration_tod3.SpinClifford
import integration_tod3.SpinRegularization
import Mathlib.Tactic.FieldSimp

/-! C30R L4985–4995: compute the actual (connection) first jet of
the normalized spinor in an orthonormal spin frame. This reuses the
same Clifford matrices as the unnormalized energy. -/
namespace EMClassification.Tod3.SpinClifford

open EMClassification.Tod3.SpinRegularization
noncomputable section

def normalizedSpin (f : ℝ) (z : Spin) : Spin := ((1/f : ℝ):ℂ) • z

def improvedJet (f : ℝ) (θ E : Tangent) (z : Spin) (dz : Fin 3→Spin) (i : Fin 3) : Spin :=
  normalizedSpin f (dz i-(θ i:ℂ) • z) + (1/2 : ℂ) • clV E (cl i (normalizedSpin f z))

theorem actual_improved_spin_connection (f : ℝ) (θ E : Tangent) (z : Spin) (dz : Fin 3→Spin)
    (i : Fin 3) :
    improvedJet f θ E z dz i =
      normalizedSpin f (dz i-energyCorrection θ z i)-
      clV (fun j => θ j-E j/2) (cl i (normalizedSpin f z)) := by
  unfold improvedJet normalizedSpin energyCorrection
  funext j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Complex.sub_re, Complex.sub_im] <;>
    spin_components

theorem actual_normalized_spin_sq (f : ℝ) (z : Spin) :
    sqSpin (normalizedSpin f z) = sqSpin z / f^2 := by
  by_cases hf : f=0
  · subst f
    simp [normalizedSpin,sqSpin,hRe]
  · unfold normalizedSpin
    simp [sqSpin,hRe,Pi.smul_apply,smul_eq_mul,Complex.mul_re,Complex.mul_im]
    field_simp [hf]

theorem actual_spin_normalization_error {τ : ℝ} (t : 0<τ) (z : Spin) :
    let U := sqSpin z
    let f₀ := f U τ
    0≤f₀^2-sqSpin (normalizedSpin f₀ z) ∧ f₀^2-sqSpin (normalizedSpin f₀ z)≤τ := by
  dsimp only
  have h : 0≤sqSpin z := by
    unfold sqSpin hRe
    nlinarith only [sq_nonneg (z 0).re,sq_nonneg (z 0).im,
      sq_nonneg (z 1).re,sq_nonneg (z 1).im]
  have B := (source_regularization_bounds h t).2.2.2
  rw [actual_normalized_spin_sq]
  exact B

#print axioms actual_improved_spin_connection
#print axioms actual_normalized_spin_sq
#print axioms actual_spin_normalization_error

end
end EMClassification.Tod3.SpinClifford
