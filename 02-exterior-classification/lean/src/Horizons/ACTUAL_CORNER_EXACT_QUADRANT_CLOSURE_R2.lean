import Mathlib.Topology.Instances.Real.Lemmas

open Set Filter Function
open scoped Topology
namespace EMClassification

variable {Y : Type*} [TopologicalSpace Y]

def originalCornerOpenQuadrant : Set (Y × (ℝ × ℝ)) :=
  {x | 0 < x.2.1 ∧ 0 < x.2.2}

def originalCornerClosedQuadrant : Set (Y × (ℝ × ℝ)) :=
  {x | 0 ≤ x.2.1 ∧ 0 ≤ x.2.2}

/-- Intersecting the physical quadrant with a chart's open target
does not lose any of its real closed-side limits inside that target. -/
theorem original_corner_quadrant_closure_in_open_target
    (V : Set (Y × (ℝ × ℝ))) (hV : IsOpen V) {p : Y × (ℝ × ℝ)} (hp : p ∈ V) :
    p ∈ closure (V ∩ originalCornerOpenQuadrant) ↔ p ∈ originalCornerClosedQuadrant := by
  constructor
  · intro h
    have hCl : IsClosed (originalCornerClosedQuadrant : Set (Y × (ℝ × ℝ))) :=
      (isClosed_le continuous_const (continuous_fst.comp continuous_snd)).inter
        (isClosed_le continuous_const (continuous_snd.comp continuous_snd))
    have hSub : V ∩ originalCornerOpenQuadrant ⊆ originalCornerClosedQuadrant :=
      fun _ hx => ⟨hx.2.1.le,hx.2.2.le⟩
    exact closure_minimal hSub hCl h
  · intro h
    let f : ℝ → Y × (ℝ × ℝ) := fun t => (p.1,(p.2.1+t,p.2.2+t))
    have hf : ContinuousAt f 0 := continuousAt_const.prodMk
      ((continuousAt_const.add continuousAt_id).prodMk (continuousAt_const.add continuousAt_id))
    have hf₀ : f 0 = p := by simp [f]
    have hT : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 p) := by
      rw [←hf₀]
      exact hf.tendsto.mono_left nhdsWithin_le_nhds
    apply mem_closure_of_tendsto hT
    filter_upwards [hT.eventually (hV.mem_nhds hp),self_mem_nhdsWithin] with r hr hr'
    refine ⟨hr,?_⟩
    change 0 < p.2.1+r ∧ 0 < p.2.2+r
    exact ⟨add_pos_of_nonneg_of_pos h.1 hr',add_pos_of_nonneg_of_pos h.2 hr'⟩

end EMClassification
#print axioms EMClassification.original_corner_quadrant_closure_in_open_target
