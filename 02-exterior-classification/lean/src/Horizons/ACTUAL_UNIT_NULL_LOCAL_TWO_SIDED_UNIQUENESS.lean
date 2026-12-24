import TOD6_HORIZON_ACTUAL_UNIT_NULL_SAME_CHART_SHIFT_LIMIT_R2
import Mathlib.Analysis.ODE.ExistUnique

open Set Filter Function Metric
open scoped Topology NNReal
namespace EMClassification
noncomputable section

/-- Direct two-sided uniqueness on a common true chart room. This
also covers degenerate windows, which arise when pasting at a joint. -/
theorem horizon_actual_null_chart_ODE_agree_from_interior
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (V : Set E) (K : ℝ≥0) (hF : LipschitzOnWith K F V)
    (u v : ℝ → E) {a b t : ℝ} (ht : t ∈ Icc a b)
    (hu : ∀ s ∈ Icc a b, u s ∈ V ∧ HasDerivAt u (F (u s)) s)
    (hv : ∀ s ∈ Icc a b, v s ∈ V ∧ HasDerivAt v (F (v s)) s)
    (h : u t = v t) :
    EqOn u v (Icc a b) := by
  have hh₁ : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hh₂ : Icc t b ⊆ Icc a b := Icc_subset_Icc_left ht.1
  have hL : EqOn u v (Icc a t) := ODE_solution_unique_of_mem_Icc_left
    (v:=fun _ => F) (s:=fun _ => V) (fun _ _ => hF)
    (fun s hs => (hu s (hh₁ hs)).2.continuousAt.continuousWithinAt)
    (fun s hs => (hu s (hh₁ ⟨hs.1.le,hs.2⟩)).2.hasDerivWithinAt)
    (fun s hs => (hu s (hh₁ ⟨hs.1.le,hs.2⟩)).1)
    (fun s hs => (hv s (hh₁ hs)).2.continuousAt.continuousWithinAt)
    (fun s hs => (hv s (hh₁ ⟨hs.1.le,hs.2⟩)).2.hasDerivWithinAt)
    (fun s hs => (hv s (hh₁ ⟨hs.1.le,hs.2⟩)).1) h
  have hR : EqOn u v (Icc t b) := ODE_solution_unique_of_mem_Icc_right
    (v:=fun _ => F) (s:=fun _ => V) (fun _ _ => hF)
    (fun s hs => (hu s (hh₂ hs)).2.continuousAt.continuousWithinAt)
    (fun s hs => (hu s (hh₂ ⟨hs.1,hs.2.le⟩)).2.hasDerivWithinAt)
    (fun s hs => (hu s (hh₂ ⟨hs.1,hs.2.le⟩)).1)
    (fun s hs => (hv s (hh₂ hs)).2.continuousAt.continuousWithinAt)
    (fun s hs => (hv s (hh₂ ⟨hs.1,hs.2.le⟩)).2.hasDerivWithinAt)
    (fun s hs => (hv s (hh₂ ⟨hs.1,hs.2.le⟩)).1) h
  intro s hs
  rcases le_total s t with hst|hts
  · exact hL ⟨hs.1,hst⟩
  · exact hR ⟨hts,hs.2⟩

end
end EMClassification
#print axioms EMClassification.horizon_actual_null_chart_ODE_agree_from_interior