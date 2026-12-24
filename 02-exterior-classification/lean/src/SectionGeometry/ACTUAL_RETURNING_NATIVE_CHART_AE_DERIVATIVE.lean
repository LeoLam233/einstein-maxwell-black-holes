import TOD4_S1_ACTUAL_NATIVE_CLOSED_LIMIT_WINDOW_TRUE_TRACE_R2
import Mathlib.Topology.MetricSpace.Lipschitz

open Set Filter Function MeasureTheory Metric
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- The true clock may return to a given native chart at many times.
Differentiability a.e. on all of those open times follows by a scalar
Lipschitz extension of each genuine coordinate, with no change of
physical values in that chart. -/
theorem actualS1_same_native_chart_return_times_ae_differentiable
    (b : ℝ→SpaceTimeModel) (O : Set ℝ) (Oo : IsOpen O) (K : NNReal)
    (L : LipschitzOnWith K b O) :
    ∀ᵐ t ∂(volume : Measure ℝ),t∈O→DifferentiableAt ℝ b t := by
  let e : Ix4→SpaceTimeModel→L[ℝ]ℝ := fun i=>EuclideanSpace.proj i
  have Lip (i : Ix4) : LipschitzOnWith (‖e i‖₊*K) ((e i)∘b) O :=
    (e i).lipschitzWith.comp_lipschitzOnWith L
  have h (i : Ix4) : ∀ᵐ t ∂(volume : Measure ℝ),t∈O→
      DifferentiableAt ℝ (fun s=>b s i) t := by
    obtain ⟨g,gL,Eq⟩ := (Lip i).extend_real
    filter_upwards [gL.ae_differentiableAt_of_real (μ:=(volume : Measure ℝ))] with t D T
    have E : (fun s=>b s i)=ᶠ[𝓝 t]g :=
      (show ∀ᶠ s in 𝓝 t,s∈O from Oo.mem_nhds T).mono (fun s S=>Eq S)
    exact D.congr_of_eventuallyEq E
  filter_upwards [ae_all_iff.mpr h] with t D T
  exact (differentiableAt_piLp 2).2 (fun i=>D i T)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_native_chart_return_times_ae_differentiable
