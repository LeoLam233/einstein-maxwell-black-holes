import TOD4_GRAPH_CONTINUATION_LOCAL_OPEN
import Mathlib.Analysis.Normed.Operator.Banach

/-! In the physical continuation it is enough to prove
injectivity with Stokes and surjectivity with the actual
mean-zero solution. The inverse is bounded in the genuine
Banach spaces, not an extra quantitative hypothesis. -/
namespace EMClassification.Tod4
open Set Filter Function ContinuousLinearMap
open scoped Topology
noncomputable section
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

theorem actualFilling_same_partial_bijective_derivative_supplies_banach_local_implicit_graph
    (P : ℝ×X→Y) (Good : Set (ℝ×X)) (hGo : IsOpen Good) (s : ℝ) (u : X)
    (hg : (s,u)∈Good) (hz : P (s,u)=0)
    (D : ℝ×X→L[ℝ]Y) (hD : HasStrictFDerivAt P D (s,u))
    (B : Function.Bijective (D.comp (ContinuousLinearMap.inr ℝ ℝ X))) :
    ∃ φ : ℝ→X,φ s=u ∧ Tendsto φ (𝓝 s) (𝓝 u) ∧
      ∀ᶠ t in 𝓝 s,(t,φ t)∈Good ∧ P (t,φ t)=0 := by
  let L := D.comp (ContinuousLinearMap.inr ℝ ℝ X)
  let K := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr B.1) (LinearMap.range_eq_top.mpr B.2)
  exact stationaryGraph_implicit_local_solution P Good hGo s u hg hz D K hD rfl

theorem actualFilling_same_bijective_physical_derivatives_advance_across_closed_component
    (P : ℝ×X→Y) (Good : Set (ℝ×X)) (hGo : IsOpen Good)
    (hD : ∀ s u,(s,u)∈Good→P (s,u)=0→∃ D : ℝ×X→L[ℝ]Y,
      HasStrictFDerivAt P D (s,u) ∧ Function.Bijective (D.comp (ContinuousLinearMap.inr ℝ ℝ X)))
    (hClosed : IsClosed {s : Set.Icc (0:ℝ) 1 | ∃ u : X,(s.val,u)∈Good ∧ P (s.val,u)=0})
    (u₀ : X) (uG : ((0:ℝ),u₀)∈Good) (uZ : P (0,u₀)=0) :
    ∀ s∈Set.Icc (0:ℝ) 1,∃ u : X,(s,u)∈Good ∧ P (s,u)=0 := by
  apply stationaryGraph_connected_parameter_continuation P Good hGo _ hClosed u₀ uG uZ
  intro s u hu hz
  obtain ⟨D,hP,B⟩ := hD s u hu hz
  let L := D.comp (ContinuousLinearMap.inr ℝ ℝ X)
  let K := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr B.1) (LinearMap.range_eq_top.mpr B.2)
  exact ⟨D,K,hP,rfl⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_same_partial_bijective_derivative_supplies_banach_local_implicit_graph
#print axioms EMClassification.Tod4.actualFilling_same_bijective_physical_derivatives_advance_across_closed_component
