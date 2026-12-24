import TOD4_GRAPH_WEAK_COMPLETION_R2
import TOD4_GRAPH_POINCARE_FROM_ACTUAL_COMPACTNESS_R2

/-! Pass chart finite-rank compactness from the actual smooth
graph core to its Hilbert closure. The finite approximating
ranges do not change when the scalar is completed. -/
namespace EMClassification.Tod4
open Set Filter Function Metric TopologicalSpace
open scoped Topology
noncomputable section

variable {L G : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

theorem actualFilling_finite_core_approximation_passes_to_same_completion
    (D : Submodule ℝ (StationaryGraphHilbertPair L G))
    (loc : ∀ δ>0,∃ K : Submodule ℝ L,∃ _ : FiniteDimensional ℝ K,
      ∀ w∈D,‖w‖≤2→∃ v : K,‖stationaryGraphScalarRead w-(v:L)‖≤δ) :
    ∀ ε>0,∃ K : Submodule ℝ L,∃ _ : FiniteDimensional ℝ K,
      ∀ u : StationaryGraphCompleted D,‖u‖≤1→
        ∃ v : K,‖stationaryGraphCompleteScalar D u-(v:L)‖≤ε := by
  intro ε ε₀
  obtain ⟨K,kF,k⟩ := loc (ε/2) (half_pos ε₀)
  refine ⟨K,kF,?_⟩
  intro u u₁
  let Lc : StationaryGraphHilbertPair L G→L[ℝ]L := stationaryGraphScalarRead
  let d := min 1 (ε/(2*(‖Lc‖+1)))
  have p : 0<2*(‖Lc‖+1) := by positivity
  have d₀ : 0<d := lt_min zero_lt_one (div_pos ε₀ p)
  have clo : (u : StationaryGraphHilbertPair L G)∈closure (D : Set (StationaryGraphHilbertPair L G)) :=
    u.property
  obtain ⟨w,wD,hw⟩ := Metric.mem_closure_iff.mp clo d d₀
  have b : ‖(u : StationaryGraphHilbertPair L G)-w‖≤d := by simpa only [dist_eq_norm,dist_comm] using hw.le
  have ubw : ‖(u : StationaryGraphHilbertPair L G)‖≤1 := u₁
  have w2 : ‖w‖≤2 := by
    have z : ‖w‖≤‖(u : StationaryGraphHilbertPair L G)‖+‖(u : StationaryGraphHilbertPair L G)-w‖ := by
      rw [←dist_zero_right,←dist_zero_right (u : StationaryGraphHilbertPair L G),←dist_eq_norm,dist_comm w]
      calc
        _ ≤ dist (0:StationaryGraphHilbertPair L G) (u:StationaryGraphHilbertPair L G)+dist (u:StationaryGraphHilbertPair L G) w :=
          dist_triangle _ _ _
        _ = _ := by rw [dist_comm (0:StationaryGraphHilbertPair L G) (u:StationaryGraphHilbertPair L G)]
    have d₁ : d≤1 := min_le_left _ _
    linarith only [z,ubw,b,d₁]
  obtain ⟨v,E⟩ := k w wD w2
  have clos : ‖Lc (u : StationaryGraphHilbertPair L G)-Lc w‖≤ε/2 := by
    rw [←map_sub]
    refine ((Lc.le_opNorm _).trans (mul_le_mul_of_nonneg_left b (norm_nonneg _))).trans ?_
    have d1 : d≤ε/(2*(‖Lc‖+1)) := min_le_right _ _
    refine (mul_le_mul_of_nonneg_left d1 (norm_nonneg _)).trans ?_
    rw [←mul_div_assoc]
    apply (div_le_iff₀ p).mpr
    nlinarith only [ε₀]
  refine ⟨v,?_⟩
  change ‖Lc (u : StationaryGraphHilbertPair L G)-(v:L)‖≤ε
  calc
    _ = ‖(Lc (u : StationaryGraphHilbertPair L G)-Lc w)+(Lc w-(v:L))‖ :=
      congrArg norm (by abel)
    _ ≤ _ := norm_add_le _ _
    _ ≤ ε/2+ε/2 := add_le_add clos E
    _ = _ := by ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_finite_core_approximation_passes_to_same_completion
