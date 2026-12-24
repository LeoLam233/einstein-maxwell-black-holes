import TOD4_S1_ACTUAL_WIDER_ARC_LOCAL_LIMIT_PAYS_PHYSICAL_DUALS_R3

open Set Filter Function Metric MeasureTheory
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- The local limit of the same widened physical arcs is an
original future causal arc at every differentiability point.
The observer is one of the separately tested strict duals;
it pays a strict reference pace, hence the limit cannot stop. -/
theorem actualS1_shrinking_wider_curves_limit_is_original_future_causal
    (G : Cov2) (V : SpaceTimeModel→SpaceTimeModel)
    (O : Set SpaceTimeModel) (Oo : IsOpen O)
    (C : ChartCone G O V) (GC : ContinuousOn (chartB G) O)
    (γ : ℕ→ℝ→SpaceTimeModel) (b : ℝ→SpaceTimeModel) (a d t c : ℝ)
    (tI : t∈Ioo a d) (c0 : 0<c) (bO : b t∈O) (bc : ContinuousAt b t)
    (bD : DifferentiableAt ℝ b t)
    (relax : ℕ→ℝ) (relax0 : Tendsto relax atTop (𝓝 0))
    (uniform : ∀ r>0,∀ᶠ n in atTop,∀ s∈Ioo a d,dist (γ n s) (b s)<r)
    (point : ∀ s∈Ioo a d,Tendsto (fun n=>γ n s) atTop (𝓝 (b s)))
    (Lip : ∀ n,∃ K : NNReal,LipschitzOnWith K (γ n) (Ioo a d))
    (vel : ∀ n,∀ᵐ s ∂(volume : Measure ℝ),s∈Ioo a d→
      DifferentiableAt ℝ (γ n) s ∧ c≤‖deriv (γ n) s‖ ∧
      chartB G (γ n s) (deriv (γ n) s) (deriv (γ n) s)≤relax n*‖deriv (γ n) s‖^2 ∧
      chartB G (γ n s) (deriv (γ n) s) (V (γ n s))≤0) :
    ChartCausal G V (b t) (deriv b t) := by
  let ell (w : SpaceTimeModel) := -((chartB G (b t)).flip w)
  have T (w : SpaceTimeModel) (W : ChartTimelike G V (b t) w) :
      ∃ m>0,∀ᶠ s in 𝓝[>] t,m*(s-t)≤ell w (b s-b t) := by
    refine actualS1_shrinking_wider_curves_pay_limit_local_clock_chord G V O Oo C GC γ b
      a d t c tI c0 bO bc (ell w) (fun u U=>?_) relax relax0 uniform point Lip vel
    change 0< -chartB G (b t) u w
    exact neg_pos.mpr (C.future_pair bO U W)
  have w0 : ChartTimelike G V (b t) (V (b t)) := ⟨C.time (b t) bO,C.time (b t) bO⟩
  obtain ⟨m,m0,M⟩ := T (V (b t)) w0
  apply actualS1_actual_limit_derivative_in_original_future_cone C b t bO bD m m0
    (ell (V (b t))) M
  intro w W
  obtain ⟨e,e0,E⟩ := T w W
  filter_upwards [E,(self_mem_nhdsWithin : ∀ᶠ s in 𝓝[>] t,t<s)] with s L J
  exact (mul_nonneg e0.le (sub_nonneg.mpr J.le)).trans L

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_shrinking_wider_curves_limit_is_original_future_causal