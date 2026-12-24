import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Connected.Basic
import Mathlib.Analysis.Convex.Topology
open Set Filter Function Topology
namespace EMClassification
noncomputable section
variable {X : Type*} [TopologicalSpace X]

theorem other_end_continuous_incoming_path_has_connected_tail_refinements
    (a b : ℝ) (hab : a < b) (F : ℝ → X) (hF : ContinuousOn F (Ioo a b)) :
    ∀ S ∈ 𝓝[<] b, ∃ S' ∈ 𝓝[<] b, S' ⊆ S ∧ IsPreconnected (F '' S') := by
  intro S hS
  obtain ⟨T,hT,hTS⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hS
  obtain ⟨ε,hε,hεT⟩ := Metric.mem_nhds_iff.mp hT
  let r := min ε (b-a)
  have hr : 0 < r := lt_min hε (sub_pos.mpr hab)
  let L := Ioo (b-r) b
  have hEq : L = Metric.ball b r ∩ Iio b := by
    ext x
    simp only [L,mem_Ioo,mem_inter_iff,Metric.mem_ball,Real.dist_eq,abs_lt,mem_Iio]
    constructor
    · rintro ⟨h1,h2⟩
      exact ⟨⟨by linarith,by linarith⟩,h2⟩
    · rintro ⟨⟨h1,_⟩,h2⟩
      exact ⟨by linarith,h2⟩
  have hL : L ∈ 𝓝[<] b := by
    rw [hEq]
    exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨Metric.ball b r,Metric.ball_mem_nhds b hr,Subset.rfl⟩
  have hLA : L ⊆ Ioo a b := by
    intro x hx
    change b-r < x ∧ x < b at hx
    have hrB : r ≤ b-a := min_le_right _ _
    exact ⟨by linarith [hx.1],hx.2⟩
  refine ⟨L,hL,?_,isPreconnected_Ioo.image F (hF.mono hLA)⟩
  rw [hEq]
  exact fun x hx => hTS ⟨hεT (Metric.ball_subset_ball (min_le_left _ _) hx.1),hx.2⟩

end
end EMClassification
#print axioms EMClassification.other_end_continuous_incoming_path_has_connected_tail_refinements