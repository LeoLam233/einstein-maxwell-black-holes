import TOD6_HORIZON_GENERATOR_ACTUAL_FRAME_LINEAR_ALL_PHYSICAL_CHARTS_R3
import TOD6_HORIZON_GENERATOR_ACTUAL_FRAME_PHYSICAL_LOCAL_SOLVE_R2

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Complete true frame transport along the fixed original generator;
the local frame ODE, compatibility and both finite continuations are
produced internally from the same geometric L and covector. -/
theorem ClassificationInput.original_horizon_frame_global_geometric_transport
    (H : ClassificationInput (M:=M) (S:=S)) (β : ℝ → M) (hβ : Continuous β)
    (L : (x : M) → TVec x) (lam : (x : M) → TVec x →L[ℝ] ℝ)
    (u : SpaceTimeModel)
    (hOne : ∀ t, lam (β t) (L (β t)) = 1)
    (hX : ∀ j t, β t ∈ (extChartAt STModel j).source →
      HasDerivAt ((extChartAt STModel j) ∘ β) (chartForward j (β t) (L (β t))) t)
    (hAux : ∀ j t, β t ∈ (extChartAt STModel j).source →
      DifferentiableAt ℝ (horizonFrameWrittenCovector lam j) (extChartAt STModel j (β t)))
    (hA : ∀ j, ContinuousOn (H.originalHorizonFrameOperator β L lam j)
      (β ⁻¹' (extChartAt STModel j).source)) :
    ∃ c : ℝ → SpaceTimeModel, c 0 = u ∧ ∀ t j, β t ∈ (extChartAt STModel j).source →
      HasDerivAt (fun s => chartForward j (β s) (c s))
        (H.originalHorizonFrameOperator β L lam j t (chartForward j (β t) (c t))) t := by
  apply original_horizon_frame_all_real_physical_reader β hβ _ u hA
  intro t
  let p := β t
  let V := β ⁻¹' (extChartAt STModel p).source
  have hV : IsOpen V := (isOpen_extChartAt_source p).preimage hβ
  have ht : t ∈ V := mem_extChartAt_source p
  obtain ⟨δ,hδ,hSub⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds ht)
  refine ⟨δ,hδ,?_⟩
  intro a b ha hb hab
  have run (a b : ℝ) (ha : a ∈ ball t δ) (hb : b ∈ ball t δ) (hab : a < b) := by
    have hAB : Icc a b ⊆ V := by
      intro s hs
      apply hSub
      rw [mem_ball,Real.dist_eq,abs_lt] at ha hb ⊢
      constructor <;> linarith [hs.1,hs.2]
    exact original_horizon_frame_local_both_directions_from_one_reader β hβ
      (H.originalHorizonFrameOperator β L lam) p a b hab hAB
      ((hA p).mono hAB)
      (fun c s hs h =>
        H.original_horizon_frame_linear_equation_all_charts β hβ L lam c s p hs (hOne s)
          (hX p s hs) (fun j hj => hAux j s hj) h)
  rcases lt_or_eq_of_le hab with h|h
  · exact run a b ha hb h
  · subst b
    obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds ha)
    have har : a < a+ε/2 := by linarith
    have hb' : a+ε/2 ∈ ball t δ := he (by
      rw [mem_ball,Real.dist_eq,show a+ε/2-a = ε/2 by ring,abs_of_pos (half_pos hε)]
      linarith)
    constructor
    · intro v
      obtain ⟨_,c,hc,_,hRun⟩ := (run a (a+ε/2) ha hb' har).1 v
      exact ⟨v,c,hc,hc,fun s hs => hRun s ⟨hs.1,hs.2.trans har.le⟩⟩
    · intro v
      obtain ⟨_,c,hc,_,hRun⟩ := (run a (a+ε/2) ha hb' har).1 v
      exact ⟨v,c,hc,hc,fun s hs => hRun s ⟨hs.1,hs.2.trans har.le⟩⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_horizon_frame_global_geometric_transport