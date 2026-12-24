import TOD6_HORIZON_LOG_FLUX_COERCIVE_R6

open Set Filter Function MeasureTheory
open scoped Topology BigOperators
namespace EMClassification
noncomputable section
variable {X : Type*} [MeasurableSpace X]

/-- Integrate the true coercive logarithmic inequality without
differentiating its bounded drift; the two terms fed to Caccioppoli
are still the same physical flux and same energy. -/
theorem horizon_log_coercive_weak_integrated
    {ι : Type*} [Fintype ι] (μ : Measure X)
    (P Dz Dψ : X → ι → ℝ) (ψ : X → ℝ)
    {c C : ℝ}
    (hψ : Integrable ψ μ)
    (hψPos : ∀ᵐ x ∂μ, 0 ≤ ψ x)
    (hD : Integrable (fun x => ψ x * ∑ i, Dz x i^2) μ)
    (hFlux : Integrable (fun x => -(∑ i, P x i*Dψ x i)) μ)
    (hSrc : Integrable (fun x => ψ x*(∑ i, P x i*Dz x i)) μ)
    (hCoercive : ∀ᵐ x ∂μ, c*(∑ i, Dz x i^2)-C ≤ ∑ i, P x i*Dz x i)
    (hWeak : 0 ≤ ∫ x, -(∑ i, P x i*Dψ x i)-ψ x*(∑ i, P x i*Dz x i) ∂μ) :
    c*(∫ x, ψ x*(∑ i, Dz x i^2) ∂μ) ≤
      C*(∫ x, ψ x ∂μ)+(∫ x, -(∑ i, P x i*Dψ x i) ∂μ) := by
  let F := fun x => -(∑ i, P x i*Dψ x i)
  let E := fun x => ψ x*(∑ i, Dz x i^2)
  let W := fun x => F x-ψ x*(∑ i, P x i*Dz x i)
  let T := fun x => F x-(c*E x-C*ψ x)
  have hW : Integrable W μ := hFlux.sub hSrc
  have hE : Integrable (fun x => c*E x) μ := hD.const_mul _
  have hC : Integrable (fun x => C*ψ x) μ := hψ.const_mul _
  have hTar : Integrable (fun x => c*E x-C*ψ x) μ := hE.sub hC
  have hT : Integrable T μ := hFlux.sub hTar
  have hB : W ≤ᵐ[μ] T := by
    filter_upwards [hCoercive,hψPos] with x hcx hpx
    have h := mul_le_mul_of_nonneg_left hcx hpx
    dsimp only [W,T,E,F]
    nlinarith only [h]
  have hI : 0 ≤ ∫ x, T x ∂μ := hWeak.trans (integral_mono_ae hW hT hB)
  dsimp [T] at hI
  rw [integral_sub hFlux hTar,integral_sub hE hC,integral_const_mul,integral_const_mul] at hI
  dsimp [E,F] at hI
  linarith only [hI]

end
end EMClassification
#print axioms EMClassification.horizon_log_coercive_weak_integrated