import TOD4_S1_ACTUAL_FINITE_MEASURABLE_NATIVE_ARCLENGTH_DENSITY
import TOD4_S1_ACTUAL_ROUGH_ARCLENGTH_CLOCK_GLOBAL_INVERSE_R2
import TOD6_HORIZON_ACTUAL_AUXILIARY_OBSERVER_FORM_R3
import Mathlib.Analysis.Calculus.FDeriv.Measurable

open Set Filter Function MeasureTheory
open scoped Topology Interval
namespace EMClassification.Tod4
noncomputable section

/-- The actual derivative speed of a true native rough chart trajectory
is measurable without assuming a globally continuous chart extension.
The written auxiliary bilinear form may also be only measurable outside
the one original chart window in which its values are used. -/
theorem actualS1_native_auxiliary_derivative_speed_measurable
    (A : ℝ→ChartBilinear) (b : ℝ→SpaceTimeModel) (AM : Measurable A) :
    Measurable (fun s=>Real.sqrt (A s (deriv b s) (deriv b s))) := by
  have D := measurable_deriv b
  have C : Continuous (fun q : ChartBilinear×SpaceTimeModel=>q.1 q.2 q.2) :=
    (continuous_fst.clm_apply continuous_snd).clm_apply continuous_snd
  exact Real.continuous_sqrt.measurable.comp (C.measurable.comp (AM.prodMk D))

/-- Uniform positive/bounded original local arclength densities glued a.e.
give a true integral clock on every signed time interval; the resulting
inverse still belongs to the same physical parameter line. -/
theorem actualS1_finite_native_speeds_produce_actual_global_arclength_clock
    {I : Type*} [Fintype I] (U : I→Set ℝ) (v : I→ℝ→ℝ)
    (Um : ∀ i,MeasurableSet (U i)) (VM : ∀ i,Measurable (v i))
    (c C : ℝ) (c0 : 0<c) (cC : c≤C)
    (glue : ∀ᵐ t ∂(volume : Measure ℝ),∀ i j,t∈U i→t∈U j→v i t=v j t)
    (cap : ∀ᵐ t ∂(volume : Measure ℝ),∀ i,t∈U i→c≤v i t ∧ v i t≤C) :
    ∃ ρ:ℝ→ℝ,Measurable ρ ∧
      (∀ᵐ t ∂(volume : Measure ℝ),∀ i,t∈U i→ρ t=v i t) ∧
      (∀ a b,IntervalIntegrable ρ volume a b) ∧
      let F := fun t=>∫ s in (0:ℝ)..t,ρ s
      F 0=0 ∧ StrictMono F ∧ ∃ ψ : ℝ→ℝ,
        LipschitzWith ⟨c⁻¹,inv_nonneg.mpr c0.le⟩ ψ ∧
        (∀ t,ψ (F t)=t) ∧ (∀ t,F (ψ t)=t) ∧
        (∀ t,0≤ψ t↔0≤t) := by
  obtain ⟨ρ,ρM,A⟩ := actualS1_finite_measurable_native_speeds_patch_same_density U v Um VM c C cC glue cap
  have bounds : ∀ᵐ t ∂(volume : Measure ℝ),c≤ρ t ∧ ρ t≤C := A.mono (fun _ H=>⟨H.1,H.2.1⟩)
  have int (a b : ℝ) : IntervalIntegrable ρ volume a b := by
    rw [intervalIntegrable_iff]
    have K : IntegrableOn (fun _ : ℝ=>C) (Ι a b) volume :=
      (intervalIntegrable_const (c:=C) (a:=a) (b:=b)).def'
    exact K.mono' ρM.aestronglyMeasurable (ae_restrict_of_ae (bounds.mono (fun _ H=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (c0.le.trans H.1)]
      exact H.2)))
  obtain ⟨zero,SM,_,_,ψ,PL,L,R,P⟩ :=
    actualS1_positive_ae_density_has_exact_biLipschitz_arclength_clock ρ c C c0 (c0.le.trans cC) int bounds
  exact ⟨ρ,ρM,A.mono (fun _ H=>H.2.2),int,zero,SM,ψ,PL,L,R,P⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_native_auxiliary_derivative_speed_measurable
#print axioms EMClassification.Tod4.actualS1_finite_native_speeds_produce_actual_global_arclength_clock
