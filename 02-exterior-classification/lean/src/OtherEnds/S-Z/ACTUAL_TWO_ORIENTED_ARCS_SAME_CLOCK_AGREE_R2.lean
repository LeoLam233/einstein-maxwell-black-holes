import TOD6_OTHER_END_ACTUAL_ORIENTED_ARCLENGTH_CANNOT_CHANGE_CHART_CLOCK_R2
open Set Filter Function Topology
namespace EMClassification
noncomputable section
variable {X : Type*}

/-- Once both arcs are in one actual oriented arclength chart, equal
state at any time in the common interval determines both physical arcs
on the entire interval, including at a joined endpoint. -/
theorem other_end_actual_two_oriented_arcs_same_arclength_chart_agree
    (clock : X → ℝ) (read : ℝ → X) (F G : ℝ → X)
    (a b t σ : ℝ) (hab : a < b) (ht : t ∈ Icc a b) (hMeet : F t = G t)
    (hF : ContinuousOn (clock ∘ F) (Icc a b))
    (hG : ContinuousOn (clock ∘ G) (Icc a b))
    (hFD : ∀ s ∈ Ioo a b, HasDerivAt (clock ∘ F) σ s)
    (hGD : ∀ s ∈ Ioo a b, HasDerivAt (clock ∘ G) σ s)
    (hFR : ∀ s ∈ Icc a b, read (clock (F s)) = F s)
    (hGR : ∀ s ∈ Icc a b, read (clock (G s)) = G s) :
    EqOn F G (Icc a b) := by
  have hEq : clock (F b) = clock (G b) := by
    have hu := other_end_actual_oriented_arc_matches_same_arclength_clock id (clock ∘ F) a b σ hab (by simpa only [id_comp] using hF) (fun _ h => by simpa only [id_comp] using hFD _ h) t ht
    have hv := other_end_actual_oriented_arc_matches_same_arclength_clock id (clock ∘ G) a b σ hab (by simpa only [id_comp] using hG) (fun _ h => by simpa only [id_comp] using hGD _ h) t ht
    change clock (F t) = clock (F b)+σ*(t-b) at hu
    change clock (G t) = clock (G b)+σ*(t-b) at hv
    rw [hMeet,hv] at hu
    linarith only [hu]
  intro s hs
  have hu := other_end_actual_oriented_arc_matches_same_arclength_clock id (clock ∘ F) a b σ hab (by simpa only [id_comp] using hF) (fun _ h => by simpa only [id_comp] using hFD _ h) s hs
  have hv := other_end_actual_oriented_arc_matches_same_arclength_clock id (clock ∘ G) a b σ hab (by simpa only [id_comp] using hG) (fun _ h => by simpa only [id_comp] using hGD _ h) s hs
  have he : clock (F s) = clock (G s) := hu.trans ((congrArg (fun z : ℝ => z+σ*(s-b)) hEq).trans hv.symm)
  exact (hFR s hs).symm.trans ((congrArg read he).trans (hGR s hs))

end
end EMClassification
#print axioms EMClassification.other_end_actual_two_oriented_arcs_same_arclength_chart_agree
