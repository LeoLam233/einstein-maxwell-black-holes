import Mathlib.Topology.MetricSpace.Basic
import TOD6_HORIZON_GENERATOR_TUBE_LIFT_UNIQUENESS
import Mathlib.Topology.Order.IntermediateValue

open Set Filter Function
open scoped Topology
namespace EMClassification

theorem horizon_generator_compatible_lifts_on_common_interval
    {Y M : Type*} [TopologicalSpace Y] [T2Space Y]
    (Ψ : Y → M) (hLocal : ∀ y : Y, ∃ U ∈ 𝓝 y, InjOn Ψ U)
    (γ : ℝ → M) (f g : ℝ → Y) {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hF : EqOn (Ψ ∘ f) γ (Icc a b)) (hG : EqOn (Ψ ∘ g) γ (Icc a b))
    (h0 : f a = g a) :
    EqOn f g (Icc a b) := by
  let U := Icc a b
  let _ : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let F : U → Y := f ∘ Subtype.val
  let G : U → Y := g ∘ Subtype.val
  have hFc : Continuous F := continuousOn_iff_continuous_domRestrict.mp hf
  have hGc : Continuous G := continuousOn_iff_continuous_domRestrict.mp hg
  have hEq : Ψ ∘ F = Ψ ∘ G := by
    funext t
    exact (hF t.2).trans (hG t.2).symm
  have hh := horizon_generator_lift_unique_on_connected_domain Ψ hLocal F G hFc hGc hEq
    (a:=⟨a,le_rfl,hab⟩) h0
  intro t ht
  exact congrFun hh ⟨t,ht⟩

end EMClassification
#print axioms EMClassification.horizon_generator_compatible_lifts_on_common_interval