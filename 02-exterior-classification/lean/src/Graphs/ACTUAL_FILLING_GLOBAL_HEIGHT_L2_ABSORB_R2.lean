import TOD4_GRAPH_ACTUAL_POINT_BOUND_FROM_LOCAL_L2_R2
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! The global pointwise term in the compact Schauder inverse
is absorbed with the actual physical L² mass. The uniform
oscillation input will be supplied by the same fixed physical
chart buffers and the speed bound from the Hessian estimate. -/
namespace EMClassification.Tod4
open Set Function Filter MeasureTheory
open scoped Topology ENNReal BoundedContinuousFunction
noncomputable section

theorem actualFilling_absorb_global_height_using_same_L2
    {B : Type*} [TopologicalSpace B] [MeasurableSpace B]
    (μ : Measure B) [IsFiniteMeasure μ] (u : B→ᵇℝ)
    (I : Integrable (fun x=>(u x)^2) μ) (c F : ℝ) (c₀ : 0<c) (F₀ : 0≤F)
    (patch : ∀ x : B,∃ K : Set B,MeasurableSet K ∧ c≤(μ K).toReal ∧
      ∀ y∈K,|u x-u y|≤(‖u‖+F)/2) :
    ‖u‖≤F+2*Real.sqrt ((∫ y,(u y)^2 ∂μ)/c) := by
  let E := ∫ y,(u y)^2 ∂μ
  let A := Real.sqrt (E/c)
  have E₀ : 0≤E := integral_nonneg (fun y=>sq_nonneg _)
  have A₀ : 0≤A := Real.sqrt_nonneg _
  have M : 0≤(‖u‖+F)/2+A := by positivity
  have p : ‖u‖≤(‖u‖+F)/2+A := by
    apply (BoundedContinuousFunction.norm_le M).2
    intro x
    obtain ⟨K,Km,Kp,Kosc⟩ := patch x
    have K₀ : 0<(μ K).toReal := c₀.trans_le Kp
    have KP : 0<μ K := pos_iff_ne_zero.mpr (fun z=>by rw [z,ENNReal.toReal_zero] at K₀; exact (lt_irrefl _ K₀))
    have Kf := measure_lt_top μ K
    have C := actualGraph_point_abs_from_same_buffer_L2 μ K Km KP Kf (u:B→ℝ) x
      ((‖u‖+F)/2) (by positivity) I.integrableOn Kosc
    have H : (∫ y in K,(u y)^2 ∂μ)≤E :=
      setIntegral_le_integral I (Eventually.of_forall (fun y=>sq_nonneg _))
    have R : (∫ y in K,(u y)^2 ∂μ)/(μ K).toReal≤E/c :=
      (div_le_div_of_nonneg_right H K₀.le).trans (div_le_div_of_nonneg_left E₀ c₀ Kp)
    rw [Real.norm_eq_abs]
    have S : Real.sqrt ((∫ y in K,(u y)^2 ∂μ)/(μ K).toReal)≤A := Real.sqrt_le_sqrt R
    linarith only [C,S]
  change ‖u‖≤F+2*A
  linarith only [p]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_absorb_global_height_using_same_L2
