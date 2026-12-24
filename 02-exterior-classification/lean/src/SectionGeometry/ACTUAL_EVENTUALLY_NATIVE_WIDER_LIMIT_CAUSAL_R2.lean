import TOD4_S1_ACTUAL_WIDER_ARC_LOCAL_LIMIT_IS_SAME_CAUSAL_ARC_R3

open Set Filter Function Metric MeasureTheory
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- Membership in the local physical observation room is only eventually
available along the one common subsequence. Dropping a finite prefix
preserves the original limiting arc and the shrinking widening price. -/
theorem actualS1_eventually_native_wider_arcs_give_original_chart_causal_velocity
    (G : Cov2) (V : SpaceTimeModel→SpaceTimeModel)
    (O : Set SpaceTimeModel) (Oo : IsOpen O)
    (C : ChartCone G O V) (GC : ContinuousOn (chartB G) O)
    (γ : ℕ→ℝ→SpaceTimeModel) (b : ℝ→SpaceTimeModel) (a d t c : ℝ)
    (tI : t∈Ioo a d) (c0 : 0<c) (bO : b t∈O) (bc : ContinuousAt b t)
    (bD : DifferentiableAt ℝ b t)
    (relax : ℕ→ℝ) (relax0 : Tendsto relax atTop (𝓝 0))
    (uniform : ∀ r>0,∀ᶠ n in atTop,∀ s∈Ioo a d,dist (γ n s) (b s)<r)
    (Lip : ∀ᶠ n in atTop,∃ K : NNReal,LipschitzOnWith K (γ n) (Ioo a d))
    (vel : ∀ᶠ n in atTop,∀ᵐ s ∂(volume : Measure ℝ),s∈Ioo a d→
      DifferentiableAt ℝ (γ n) s ∧ c≤‖deriv (γ n) s‖ ∧
      chartB G (γ n s) (deriv (γ n) s) (deriv (γ n) s)≤relax n*‖deriv (γ n) s‖^2 ∧
      chartB G (γ n s) (deriv (γ n) s) (V (γ n s))≤0) :
    ChartCausal G V (b t) (deriv b t) := by
  obtain ⟨N,H⟩ := eventually_atTop.1 (Lip.and vel)
  let idx := fun n : ℕ=>n+N
  have hN (n : ℕ) : N ≤ idx n := by dsimp only [idx]; omega
  have T : Tendsto idx atTop atTop := by
    apply tendsto_atTop_mono (f:=fun n : ℕ=>n) _ tendsto_id
    intro n
    dsimp only [idx]
    omega
  have gu (r : ℝ) (R : 0<r) :
      ∀ᶠ n in atTop,∀ s∈Ioo a d,dist (γ (idx n) s) (b s)<r :=
    T.eventually (uniform r R)
  have gp (s : ℝ) (S : s∈Ioo a d) :
      Tendsto (fun n=>γ (idx n) s) atTop (𝓝 (b s)) := by
    refine Metric.tendsto_nhds.mpr fun ε ε0=>?_ 
    exact (gu ε ε0).mono (fun n j=>j s S)
  exact actualS1_shrinking_wider_curves_limit_is_original_future_causal
    G V O Oo C GC (fun n=>γ (idx n)) b a d t c tI c0 bO bc bD
    (fun n=>relax (idx n)) (relax0.comp T) gu gp
    (fun n=>(H (idx n) (hN n)).1)
    (fun n=>(H (idx n) (hN n)).2)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_eventually_native_wider_arcs_give_original_chart_causal_velocity
