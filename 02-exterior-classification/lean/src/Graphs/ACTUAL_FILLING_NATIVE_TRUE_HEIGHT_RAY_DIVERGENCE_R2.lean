import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_TRUE_HEIGHT_RAY_COEFFICIENTS_R2
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_MIXED_FLUX_READS_SAME_LINEAR_CURRENT

/-! Differentiate the actual finite spatial divergence of the
same filled stationary graph flux along a C² height variation.
The supplied pointwise linear-current derivative is consumed
before taking the outer Cartesian derivatives. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace Metric Matrix
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

set_option maxHeartbeats 2000000 in
theorem actualFilling_directional_derivative_of_true_written_stationary_graph_divergence
    (G : Cov2) (p v : GraphSlopeField) (r : SpaceModel→SpaceTimeModel)
    (x : SpaceModel) (ρ : ℝ) (L : Ix3→SpaceModel→ℝ)
    (C₀ : ∀ i,DifferentiableAt ℝ (actualFillingNativeGraphNumerator G p r i) x)
    (C₁ : ∀ i,DifferentiableAt ℝ (actualFillingNativeNumeratorFirst G v r i) x)
    (D₀ : DifferentiableAt ℝ (fun y=>stationaryGraphPressure G p (r y)) x)
    (D₁ : DifferentiableAt ℝ (actualFillingNativePressureFirst G p v∘r) x)
    (D₂ : DifferentiableAt ℝ (actualFillingNativePressureSecond G v∘r) x)
    (Y : ∀ᶠ y in 𝓝 x,(G (r y)).det<0 ∧ ((G (r y))⁻¹).transpose=(G (r y))⁻¹ ∧
      0<stationaryGraphPressure G p (r y))
    (E : ∀ᶠ y in 𝓝 x,∀ i,HasDerivAt
      (fun t=>stationaryGraphSpatialFlux G (actualFillingSameWrittenSlopeRay p v t) (r y) i) (L i y) 0) :
    HasDerivAt (fun t=>
      (∑ i : Ix3,chartDirectional (endUnitAxis i)
        (fun y=>stationaryGraphSpatialFlux G (actualFillingSameWrittenSlopeRay p v t) (r y) i) x)/ρ)
      ((∑ i : Ix3,chartDirectional (endUnitAxis i) (L i) x)/ρ) 0 := by
  let p₀ := fun y=>stationaryGraphPressure G p (r y)
  let p₁ := actualFillingNativePressureFirst G p v∘r
  let p₂ := actualFillingNativePressureSecond G v∘r
  let Q := fun i t y=>actualFillingRayAffine (actualFillingNativeGraphNumerator G p r i)
    (actualFillingNativeNumeratorFirst G v r i) t y*
      actualFillingPressureRoot (actualFillingRayQuadratic p₀ p₁ p₂ t y)
  let A := fun i t y=>stationaryGraphSpatialFlux G (actualFillingSameWrittenSlopeRay p v t) (r y) i
  have S (i : Ix3) : ∀ᶠ y in 𝓝 x,∀ t,A i t y=Q i t y := by
    filter_upwards [Y] with y he t
    unfold A Q
    rw [stationaryGraphFlux_original_formula G _ (r y) i he.1,div_eq_mul_inv]
    change actualFillingNativeGraphNumerator G (actualFillingSameWrittenSlopeRay p v t) r i y*
      (Real.sqrt (stationaryGraphPressure G (actualFillingSameWrittenSlopeRay p v t) (r y)))⁻¹=_
    rw [actualFilling_height_ray_has_exact_written_affine_numerator G p v r i y t,
      actualFilling_height_ray_has_exact_written_quadratic_pressure G p v r y t he.2.1]
    rfl
  have W (i : Ix3) : ∀ᶠ y in 𝓝 x,HasDerivAt (fun t=>Q i t y) (L i y) 0 := by
    filter_upwards [S i,E] with y hy h
    have e : (fun t=>A i t y)=(fun t=>Q i t y) := funext hy
    have J : HasDerivAt (fun t=>A i t y) (L i y) 0 := h i
    rwa [e] at J
  have V (i : Ix3) : HasDerivAt (fun t=>chartDirectional (endUnitAxis i) (Q i t) x)
      (chartDirectional (endUnitAxis i) (L i) x) 0 :=
    actualFilling_mixed_flux_retains_original_pointwise_linear_current_on_axis
      (actualFillingNativeGraphNumerator G p r i) (actualFillingNativeNumeratorFirst G v r i)
      p₀ p₁ p₂ (L i) x i (C₀ i) (C₁ i) D₀ D₁ D₂ (Y.mono (fun _ h=>h.2.2)) (W i)
  have same (i : Ix3) (t : ℝ) :
      chartDirectional (endUnitAxis i) (A i t) x=chartDirectional (endUnitAxis i) (Q i t) x := by
    unfold chartDirectional
    have c : A i t=ᶠ[𝓝 x] Q i t := (S i).mono (fun y hy=>hy t)
    rw [c.fderiv_eq]
  have H := (HasDerivAt.fun_sum (u:=(Finset.univ : Finset Ix3)) (fun i _=>V i)).div_const ρ
  change HasDerivAt (fun t=>(∑ i : Ix3,chartDirectional (endUnitAxis i) (A i t) x)/ρ) _ 0
  simpa only [same] using H

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_directional_derivative_of_true_written_stationary_graph_divergence