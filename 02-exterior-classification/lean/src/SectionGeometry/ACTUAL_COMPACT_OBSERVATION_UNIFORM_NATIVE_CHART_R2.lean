import TOD4_S1_ACTUAL_COMPACT_NATIVE_OBSERVATION_LOCAL_READBACK_PRICE_R3
import Mathlib.Topology.MetricSpace.Pseudo.Pi

open Set Filter Function Metric
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- Uniform convergence in the actual finite native observation gives, on
a genuine positive cutoff window of the same limiting curve, uniform
convergence in that original chart. The approximating points are inside
the same physical chart for all sufficiently late arcs. -/
theorem actualS1_same_finite_observation_uniform_limit_reads_native_chart
    {M I : Type*} [Fintype I] (χ : I→M→ℝ)
    (chart : I→M→SpaceTimeModel) (O : I→Set M) (i : I)
    (a : ℕ→ℝ→M) (b : ℝ→M) (W : Set ℝ)
    (ε B : ℝ) (ε0 : 0<ε) (B0 : 0≤B)
    (pos : ∀ s∈W,2*ε≤χ i (b s))
    (cap : ∀ s∈W,‖(χ i (b s)) • chart i (b s)‖≤B)
    (inO : ∀ p,χ i p≠0→p∈O i)
    (H : ∀ d>0,∀ᶠ n in atTop,∀ s∈W,
      dist (actualS1FiniteCutoffObservation χ chart (a n s))
        (actualS1FiniteCutoffObservation χ chart (b s))<d) :
    (∀ s∈W,b s∈O i) ∧
    ∀ d>0,∀ᶠ n in atTop,∀ s∈W,
      a n s∈O i ∧ dist (chart i (a n s)) (chart i (b s))<d := by
  let Q := ε⁻¹+B/ε^2
  have Q0 : 0<Q := add_pos_of_pos_of_nonneg (inv_pos.mpr ε0)
    (div_nonneg B0 (sq_nonneg _))
  refine ⟨fun s S=>inO _ (ne_of_gt (by linarith only [pos s S,ε0])),?_⟩
  intro d d0
  have R := lt_min_iff.mpr ⟨ε0,div_pos d0 Q0⟩
  filter_upwards [H (min ε (d/Q)) R] with n hn s S
  let x := actualS1FiniteCutoffObservation χ chart (a n s) i
  let y := actualS1FiniteCutoffObservation χ chart (b s) i
  have hPi : dist x y ≤ dist (actualS1FiniteCutoffObservation χ chart (a n s))
      (actualS1FiniteCutoffObservation χ chart (b s)) := by
    exact dist_le_pi_dist (actualS1FiniteCutoffObservation χ chart (a n s))
      (actualS1FiniteCutoffObservation χ chart (b s)) i
  have E := hPi.trans_lt (hn s S)
  have xy : |x.1-y.1|≤dist x y := by
    rw [Prod.dist_eq,←Real.dist_eq]
    exact le_max_left _ _
  have xε : ε≤x.1 := by
    have M := abs_lt.mp (xy.trans_lt (E.trans_le (min_le_left _ _)))
    have hy : 2*ε≤y.1 := pos s S
    linarith only [M.1,M.2,hy]
  have yε : ε≤y.1 := by
    have hy : 2*ε≤y.1 := pos s S
    linarith only [hy,ε0]
  have xn : χ i (a n s)≠0 := ne_of_gt (ε0.trans_le xε)
  have yn : χ i (b s)≠0 := ne_of_gt (ε0.trans_le yε)
  have ex : x.1⁻¹ • x.2=chart i (a n s) :=
    actualS1_same_finite_cutoff_chart_from_nonzero_observation_weight χ chart i (a n s) xn
  have ey : y.1⁻¹ • y.2=chart i (b s) :=
    actualS1_same_finite_cutoff_chart_from_nonzero_observation_weight χ chart i (b s) yn
  have Rcap : ‖y.2‖≤B := cap s S
  refine ⟨inO _ xn,?_⟩
  rw [dist_eq_norm,←ex,←ey]
  refine (actualS1_native_observation_nonzero_slot_recovers_chart_Lipschitz_price
    x y ε B ε0 xε yε Rcap).trans_lt ?_
  have Erd : dist x y<d/Q := E.trans_le (min_le_right _ _)
  exact by
    change Q*dist x y<d
    exact mul_comm (dist x y) Q ▸ (lt_div_iff₀ Q0).mp Erd

/-- Positivity of an original nonzero cutoff produces a closed smaller
time window on the actual limiting arc; the observation component stays
both nonzero and bounded throughout this window. -/
theorem actualS1_native_cutoff_window_from_continuous_original_arc
    {M I : Type*} [TopologicalSpace M] (χ : I→M→ℝ)
    (chart : I→M→SpaceTimeModel) (i : I) (b : ℝ→M) (t : ℝ)
    (c : ContinuousAt b t) (hχ : ContinuousAt (χ i) (b t))
    (hw : ContinuousAt (fun p=>(χ i p) • chart i p) (b t))
    (H : 0<χ i (b t)) :
    ∃ r>0,∃ ε>0,∃ B≥0,∀ s∈closedBall t r,
      2*ε≤χ i (b s) ∧ ‖(χ i (b s)) • chart i (b s)‖≤B := by
  let ε := χ i (b t)/4
  let B := ‖(χ i (b t)) • chart i (b t)‖+1
  have E : 0<ε := by dsimp only [ε]; positivity
  have Hε : 2*ε<χ i (b t) := by dsimp only [ε]; linarith only [H]
  have HB : ‖(χ i (b t)) • chart i (b t)‖<B := by dsimp only [B]; linarith
  have W : ∀ᶠ s in 𝓝 t,2*ε<χ i (b s) ∧ ‖(χ i (b s)) • chart i (b s)‖<B :=
    ((hχ.comp c).eventually (Ioi_mem_nhds Hε)).and
      (((continuous_norm.continuousAt.comp hw).comp c).eventually (Iio_mem_nhds HB))
  obtain ⟨r,r0,G⟩ := Metric.nhds_basis_ball.mem_iff.mp W
  refine ⟨r/2,half_pos r0,ε,E,B,(norm_nonneg _).trans HB.le,fun s S=>?_⟩
  have ss : s∈ball t r := mem_ball.mpr ((mem_closedBall.mp S).trans_lt (half_lt_self r0))
  exact ⟨(G ss).1.le,(G ss).2.le⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_finite_observation_uniform_limit_reads_native_chart
#print axioms EMClassification.Tod4.actualS1_native_cutoff_window_from_continuous_original_arc
