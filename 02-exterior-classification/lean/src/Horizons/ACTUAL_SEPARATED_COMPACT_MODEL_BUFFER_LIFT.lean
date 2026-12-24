import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.Normed.Module.FiniteDimension
open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section
variable {X B Y : Type*} [TopologicalSpace X] [TopologicalSpace B]
  [MetricSpace Y] [ProperSpace Y]

theorem original_actual_open_label_has_compact_model_buffer
    (π : X → B) (V : Set X)
    (a : OpenPartialHomeomorph B Y) (Q : Set Y) (hQ : IsClosed Q)
    (e : ↥V ≃ₜ ↥(a.target ∩ Q)) (hRead : ∀ x : V, (e x : Y) = a (π x))
    {p : B} (hp : p ∈ a.source) :
    ∃ U ∈ 𝓝 p, ∃ C : Set X, IsCompact C ∧ V ∩ π ⁻¹' U ⊆ C := by
  have hpT : a p ∈ a.target := a.map_source hp
  obtain ⟨r,hr,hrA⟩ := Metric.mem_nhds_iff.mp (a.open_target.mem_nhds hpT)
  let K := closedBall (a p) (r/2) ∩ Q
  have hKC : IsCompact K := (isCompact_closedBall _ _).inter_right hQ
  have hKS : K ⊆ a.target ∩ Q := by
    intro y hy
    exact ⟨hrA ((closedBall_subset_ball (half_lt_self hr)) hy.1),hy.2⟩
  let _ : CompactSpace ↥K := isCompact_iff_compactSpace.mp hKC
  let inc := fun y : ↥K => (⟨y,hKS y.2⟩ : ↥(a.target ∩ Q))
  let lift := fun y : ↥K => ((e.symm (inc y)) : X)
  have hInc : Continuous inc := continuous_subtype_val.subtype_mk _
  have hL : Continuous lift := continuous_subtype_val.comp (e.symm.continuous.comp hInc)
  let U := a ⁻¹' ball (a p) (r/2)
  have hU : U ∈ 𝓝 p :=
    (a.continuousOn.continuousAt (a.open_source.mem_nhds hp)).tendsto
      (ball_mem_nhds _ (half_pos hr))
  refine ⟨U,hU,Set.range lift,isCompact_range hL,?_⟩
  intro x hx
  let v : V := ⟨x,hx.1⟩
  have hK : (e v : Y) ∈ K := by
    refine ⟨?_,(e v).2.2⟩
    rw [hRead]
    exact ball_subset_closedBall hx.2
  refine ⟨⟨e v,hK⟩,?_⟩
  exact congrArg Subtype.val (e.symm_apply_apply v)

end
end EMClassification
#print axioms EMClassification.original_actual_open_label_has_compact_model_buffer