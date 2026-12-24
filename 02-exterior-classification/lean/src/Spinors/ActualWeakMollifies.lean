import integration_tod3.SpinActualWeakDerivative
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! The true convolution of a weak coordinate derivative is the
classical coordinate derivative of the true convolution. This tests
the actual reflected, translated smooth compact bump, including its
minus sign. -/
namespace EMClassification.Tod3.SpinWeak

open Set Function MeasureTheory TopologicalSpace ContinuousLinearMap
open scoped ContDiff Convolution
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {μ : Measure E} [μ.IsAddHaarMeasure]

def realMollification (μ : Measure E) (ρ u : E→ℝ) : E→ℝ :=
  u ⋆[lsmul ℝ ℝ, μ] ρ

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem realMollification_read (ρ u : E→ℝ) (x : E) :
    realMollification μ ρ u x=∫ y,ρ (x-y)*u y ∂μ := by
  simp only [realMollification,convolution_def,lsmul_apply,smul_eq_mul,mul_comm]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem reflected_kernel_test (ρ : E→ℝ) (ρC : ContDiff ℝ ∞ ρ)
    (ρS : HasCompactSupport ρ) (x : E) :
    SmoothLocalTest ⊤ (fun y=>ρ (x-y)) := by
  let R : E→E := fun y=>x-y
  have RC : ContDiff ℝ ∞ R := contDiff_const.sub contDiff_id
  have K := ρS.isCompact.image RC.continuous
  have sub : tsupport (ρ ∘ R) ⊆ R '' tsupport ρ := by
    apply closure_minimal _ K.isClosed
    intro y hy
    exact ⟨R y,subset_tsupport ρ hy,sub_sub_cancel x y⟩
  exact ⟨ρC.comp RC,K.of_isClosed_subset (isClosed_tsupport _) sub,subset_univ _⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem reflected_kernel_directional (ρ : E→ℝ) (ρC : ContDiff ℝ ∞ ρ) (x y v : E) :
    chartDirectional v (fun z=>ρ (x-z)) y= -chartDirectional v ρ (x-y) := by
  have R : HasFDerivAt (fun z : E=>x-z) (-ContinuousLinearMap.id ℝ E) y := by
    change HasFDerivAt ((fun _ : E=>x) - id) _ y
    simpa only [zero_sub] using (hasFDerivAt_const x y).sub (hasFDerivAt_id y)
  have D := ((ρC.differentiable (by simp) (x-y)).hasFDerivAt.comp y R)
  change fderiv ℝ (ρ ∘ (fun z : E=>x-z)) y v= -(fderiv ℝ ρ (x-y) v)
  rw [D.fderiv]
  simp only [ContinuousLinearMap.comp_apply,neg_apply,ContinuousLinearMap.id_apply,map_neg]

theorem realMollification_directional_raw {ρ u : E→ℝ}
    (ρC : ContDiff ℝ ∞ ρ) (ρS : HasCompactSupport ρ) (u₁ : Integrable u μ) (x v : E) :
    chartDirectional v (realMollification μ ρ u) x =
      ∫ y,chartDirectional v ρ (x-y)*u y ∂μ := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := lsmul ℝ ℝ
  have D := ρS.hasFDerivAt_convolution_right L u₁.locallyIntegrable (ρC.of_le (by simp)) x
  have I : ConvolutionExistsAt u (fderiv ℝ ρ) x (L.precompR E) μ :=
    (ρS.fderiv ℝ).convolutionExists_right (L.precompR E) u₁.locallyIntegrable
      (ρC.continuous_fderiv (by simp)) x
  have V := ((ContinuousLinearMap.apply ℝ ℝ) v).integral_comp_comm I
  change fderiv ℝ (u ⋆[L,μ] ρ) x v=_
  rw [D.fderiv,convolution_def]
  have H : (∫ y,L.precompR E (u y) (fderiv ℝ ρ (x-y)) ∂μ) v =
      ∫ y,(L.precompR E (u y) (fderiv ℝ ρ (x-y))) v ∂μ := V.symm
  rw [H]
  congr 1
  funext y
  change u y*fderiv ℝ ρ (x-y) v=fderiv ℝ ρ (x-y) v*u y
  ring

theorem tested_derivative_mollifies {u g ρ : E→ℝ} (v : E)
    (u₁ : Integrable u μ) (ρC : ContDiff ℝ ∞ ρ) (ρS : HasCompactSupport ρ)
    (h : TestedWeakDerivative μ ⊤ v u g) (x : E) :
    chartDirectional v (realMollification μ ρ u) x=realMollification μ ρ g x := by
  have H := h _ (reflected_kernel_test ρ ρC ρS x)
  simp_rw [reflected_kernel_directional ρ ρC,neg_mul,integral_neg,neg_neg] at H
  rw [realMollification_directional_raw ρC ρS u₁,realMollification_read]
  exact H.symm

#print axioms reflected_kernel_test
#print axioms realMollification_directional_raw
#print axioms tested_derivative_mollifies
end
end EMClassification.Tod3.SpinWeak

