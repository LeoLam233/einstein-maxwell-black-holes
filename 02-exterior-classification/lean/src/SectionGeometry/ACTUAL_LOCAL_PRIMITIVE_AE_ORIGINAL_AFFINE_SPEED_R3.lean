import TOD4_S1_ACTUAL_GLOBAL_ARCLENGTH_LOCAL_TRUE_AFFINE_INVERSE_R2
import TOD4_S1_ACTUAL_NATIVE_DERIVATIVE_LENGTH_MEASURABLE_GLOBAL_CLOCK
import TOD6_HORIZON_ACTUAL_AFFINE_AUX_DENSITY_CLIP_CLOCK

open Set Filter Function MeasureTheory Metric
open scoped Topology Interval
namespace EMClassification.Tod4
noncomputable section

/-- Changing from the very same oriented affine arc to auxiliary
arclength differentiates to the original chart speed. The bilinear
form is not frozen and the rough affine clock is differentiated a.e. -/
theorem actualS1_same_true_affine_arc_local_primitive_reads_native_speed
    (A : SpaceTimeModel→ChartBilinear)
    (x v b : ℝ→SpaceTimeModel) (τ Len E ρ : ℝ→ℝ)
    (O : Set ℝ) (Oo : IsOpen O) (J : Set ℝ)
    (read : EqOn b (x∘τ) O) (into : MapsTo τ O J)
    (vx : ∀ s∈J,HasDerivAt x (v s) s)
    (LenD : ∀ s,HasDerivAt Len (E s) s)
    (EqE : ∀ s∈J,E s=Real.sqrt (A (x s) (v s) (v s)))
    (pace : ∀ᵐ s ∂(volume : Measure ℝ),s∈O→
      ∃ d≥0,HasDerivAt τ d s)
    (realρ : ∀ᵐ s ∂(volume : Measure ℝ),s∈O→
      ρ s=Real.sqrt (A (b s) (deriv b s) (deriv b s))) :
    ∀ᵐ s ∂(volume : Measure ℝ),s∈O→HasDerivAt (Len∘τ) (ρ s) s := by
  filter_upwards [pace,realρ] with s P D S
  obtain ⟨d,d0,dτ⟩ := P S
  have actual := (vx (τ s) (into S)).scomp s dτ
  have eq : b=ᶠ[𝓝 s](x∘τ) := (show ∀ᶠ t in 𝓝 s,t∈O from Oo.mem_nhds S).mono (fun t T=>read T)
  have native : HasDerivAt b (d • v (τ s)) s := actual.congr_of_eventuallyEq eq
  have accel := (LenD (τ s)).scomp s dτ
  have ρD : ρ s=d*E (τ s) := by
    rw [D S,native.deriv,read S,Function.comp_apply,EqE _ (into S)]
    have B : A (x (τ s)) (d • v (τ s)) (d • v (τ s))=
        d^2*A (x (τ s)) (v (τ s)) (v (τ s)) := by
      simp only [map_smul,_root_.smul_apply,smul_eq_mul]
      ring
    rw [B,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq d0]
  simpa only [ρD,smul_eq_mul] using accel

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_true_affine_arc_local_primitive_reads_native_speed
