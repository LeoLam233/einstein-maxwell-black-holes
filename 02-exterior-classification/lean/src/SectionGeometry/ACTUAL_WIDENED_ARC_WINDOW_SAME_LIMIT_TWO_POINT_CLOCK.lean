import TOD4_S1_ACTUAL_WIDER_ARC_LOCAL_LIMIT_PAYS_PHYSICAL_DUALS_R3

open Set Filter Function Metric MeasureTheory
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- A single strict physical observer in a fixed original chart pays the
time separation of every ordered pair in the same window, not just
pairs based at the point where the strict clock was chosen. The two
endpoints are passed to the original limit using their actual values. -/
theorem actualS1_same_widened_arc_window_retains_two_point_clock_price
    (G : Cov2) (V : SpaceTimeModel→SpaceTimeModel)
    (ell : SpaceTimeModel→L[ℝ]ℝ)
    (γ : ℕ→ℝ→SpaceTimeModel) (b : ℝ→SpaceTimeModel) (a d c ε : ℝ)
    (c0 : 0<c) (ε0 : 0<ε) (z : SpaceTimeModel)
    (clock : ∀ q∈ball z ε,∀ w,‖w‖=1→
      chartB G q w w≤ε→chartB G q w (V q)≤0→ε<ell w)
    (bball : ∀ s∈Ioo a d,b s∈ball z (ε/2))
    (relax : ℕ→ℝ) (relax0 : Tendsto relax atTop (𝓝 0))
    (uniform : ∀ r>0,∀ᶠ n in atTop,∀ s∈Ioo a d,dist (γ n s) (b s)<r)
    (Lip : ∀ᶠ n in atTop,∃ K : NNReal,LipschitzOnWith K (γ n) (Ioo a d))
    (vel : ∀ᶠ n in atTop,∀ᵐ s ∂(volume : Measure ℝ),s∈Ioo a d→
      DifferentiableAt ℝ (γ n) s ∧ c≤‖deriv (γ n) s‖ ∧
      chartB G (γ n s) (deriv (γ n) s) (deriv (γ n) s)≤relax n*‖deriv (γ n) s‖^2 ∧
      chartB G (γ n s) (deriv (γ n) s) (V (γ n s))≤0) :
    ∀ s∈Ioo a d,∀ t∈Ioo a d,s≤t→ε*c*(t-s)≤ell (b t-b s) := by
  intro s S t T st
  have U (u : ℝ) (Uu : u∈Ioo a d) :
      Tendsto (fun n=>γ n u) atTop (𝓝 (b u)) := by
    refine Metric.tendsto_nhds.mpr fun R r=>?_
    exact (uniform R r).mono (fun n N=>N u Uu)
  have W := (relax0.eventually (Iio_mem_nhds ε0)).mono (fun _ L=>L.le)
  have eventual :
      ∀ᶠ n in atTop,ε*c*(t-s)≤ell (γ n t-γ n s) := by
    filter_upwards [uniform (ε/2) (half_pos ε0),Lip,vel,W] with n N hL hV hR
    obtain ⟨K,hK⟩ := hL
    have GN (u : ℝ) (Uu : u∈Ioo a d) : γ n u∈ball z ε := by
      rw [mem_ball]
      have P := (dist_triangle (γ n u) (b u) z).trans_lt
        (add_lt_add (N u Uu) (mem_ball.mp (bball u Uu)))
      linarith only [P]
    have Vn : ∀ᵐ u ∂(volume : Measure ℝ),u∈Ioo a d→
        DifferentiableAt ℝ (γ n) u ∧ c≤‖deriv (γ n) u‖ ∧
        chartB G (γ n u) (deriv (γ n) u) (deriv (γ n) u)≤ε*‖deriv (γ n) u‖^2 ∧
        chartB G (γ n u) (deriv (γ n) u) (V (γ n u))≤0 := by
      filter_upwards [hV] with u h Uu
      obtain ⟨A,B,D,F⟩ := h Uu
      exact ⟨A,B,D.trans (mul_le_mul_of_nonneg_right hR (sq_nonneg _)),F⟩
    exact actualS1_wider_Lipschitz_curve_same_load_clock_chord G V ell (γ n)
      a d ε c ε0 c0 hK (fun u Uu=>clock (γ n u) (GN u Uu)) Vn s S t T st
  exact actualS1_actual_causal_limit_preserves_clock_chord γ b ell (ε*c) s t
    (U s S) (U t T) eventual

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_widened_arc_window_retains_two_point_clock_price
