import TOD6_HORIZON_GENERATOR_ACTUAL_EXP_TUBE_LOCAL_INVERSE
import Mathlib.Topology.MetricSpace.Basic

open Set Filter Metric Function
open scoped Topology
namespace EMClassification

theorem horizon_generator_begin_actual_local_tube_lift
    {Y M : Type*} [TopologicalSpace Y] [TopologicalSpace M]
    (Ψ : Y → M) (e : OpenPartialHomeomorph Y M) (hE : EqOn e Ψ e.source)
    (γ : ℝ → M) (hγ : ContinuousOn γ (Icc (0:ℝ) 1))
    (p : Y) (hp : p ∈ e.source) (hp₀ : Ψ p = γ 0) :
    ∃ t ∈ Ioc (0:ℝ) 1, ∃ f : ℝ → Y, ContinuousOn f (Icc 0 t) ∧
      f 0 = p ∧ MapsTo f (Icc 0 t) e.source ∧ EqOn (Ψ ∘ f) γ (Icc 0 t) := by
  have hT : γ 0 ∈ e.target := by rw [←hp₀,←hE hp]; exact e.map_source hp
  have hpI : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have hN : γ ⁻¹' e.target ∈ 𝓝[Icc (0:ℝ) 1] 0 :=
    (hγ 0 hpI) (e.open_target.mem_nhds hT)
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhdsWithin_iff.mp hN
  let t := min (δ/2) 1
  have ht : 0 < t := lt_min (half_pos hδ) zero_lt_one
  have ht' : t ≤ 1 := min_le_right _ _
  have hMap : MapsTo γ (Icc 0 t) e.target := by
    intro a ha
    apply hsub
    refine ⟨?_,ha.1,ha.2.trans ht'⟩
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ha.1]
    exact ha.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ))
  let f := e.symm ∘ γ
  refine ⟨t,⟨ht,ht'⟩,f,e.continuousOn_invFun.comp (hγ.mono (Icc_subset_Icc le_rfl ht')) hMap,
    ?_,?_,?_⟩
  · change e.symm (γ 0) = p
    rw [←hp₀,←hE hp]
    exact e.left_inv hp
  · intro a ha
    exact e.map_target (hMap ha)
  · intro a ha
    change Ψ (e.symm (γ a)) = γ a
    rw [←hE (e.map_target (hMap ha))]
    exact e.right_inv (hMap ha)

end EMClassification
#print axioms EMClassification.horizon_generator_begin_actual_local_tube_lift