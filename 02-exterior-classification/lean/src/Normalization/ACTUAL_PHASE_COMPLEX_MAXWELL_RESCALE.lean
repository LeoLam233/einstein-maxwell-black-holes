import TOD2_NORM_ACTUAL_NULL_COLLAR_POTENTIAL_C2
import TOD2_NORM_SAME_ORIENTATION_TWIST_TIME_RESCALE_R6

/-! Transport the same primitive, not just two independently
fitted gradient components. The Green term has exactly the
stationary twist's quadratic scaling and orientation sign. -/
namespace EMClassification
open Set Filter Function
open scoped Topology ContDiff ComplexConjugate
noncomputable section
set_option maxRecDepth 4490
set_option maxHeartbeats 2850000

def normActualPhaseMaxwellScalar (a s:ℝ) : ℂ→L[ℝ]ℂ :=
  a⁻¹ • (Complex.ofRealCLM.comp Complex.reCLM)+(s*a⁻¹) • (Complex.imCLM.smulRight Complex.I)

theorem norm_actual_phase_scalar_real_imaginary (a s:ℝ) (z:ℂ) :
    (normActualPhaseMaxwellScalar a s z).re=a⁻¹*z.re ∧
      (normActualPhaseMaxwellScalar a s z).im=(s*a⁻¹)*z.im := by
  simp [normActualPhaseMaxwellScalar,Complex.real_smul,Complex.mul_re,Complex.mul_im]

theorem norm_actual_phase_Maxwell_potential_and_same_Green_scale
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a s:ℝ) (φ:E→ℂ) (x:E) (P Q:E→ℝ) (d:DifferentiableAt ℝ φ x)
    (eq:∀u,fderiv ℝ φ x u=(P u:ℂ)+Complex.I*(Q u:ℂ)) :
    let ψ := normActualPhaseMaxwellScalar a s ∘ φ
    DifferentiableAt ℝ ψ x ∧
    (∀u,fderiv ℝ ψ x u=(a⁻¹*P u:ℝ)+Complex.I*((s*a⁻¹)*Q u:ℝ)) ∧
    ∀u v,((starRingEnd ℂ (fderiv ℝ ψ x u))*fderiv ℝ ψ x v).im=
      (s*(a⁻¹)^2)*((starRingEnd ℂ (fderiv ℝ φ x u))*fderiv ℝ φ x v).im := by
  intro ψ
  let L := normActualPhaseMaxwellScalar a s
  have D := L.hasFDerivAt.comp x d.hasFDerivAt
  have derivative (u:E) : fderiv ℝ ψ x u=L (fderiv ℝ φ x u) :=
    congrArg (fun T:E→L[ℝ]ℂ=>T u) D.fderiv
  refine ⟨D.differentiableAt,fun u=>?_,fun u v=>?_⟩
  · rw [derivative,eq]
    have j := norm_actual_phase_scalar_real_imaginary a s ((P u:ℂ)+Complex.I*(Q u:ℂ))
    apply Complex.ext
    · simpa [L,Complex.add_re,Complex.mul_re] using j.1
    · simpa [L,Complex.add_im,Complex.mul_im] using j.2
  · rw [derivative,derivative]
    have j := norm_actual_phase_scalar_real_imaginary a s (fderiv ℝ φ x u)
    have k := norm_actual_phase_scalar_real_imaginary a s (fderiv ℝ φ x v)
    simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im,L,j.1,j.2,k.1,k.2]
    ring

end
end EMClassification
#print axioms EMClassification.norm_actual_phase_scalar_real_imaginary
#print axioms EMClassification.norm_actual_phase_Maxwell_potential_and_same_Green_scale
