import TOD4_S1_ACTUAL_COMPACT_OBSERVATION_UNIFORM_NATIVE_CHART_R2
import TOD4_S1_ACTUAL_COMPACT_OBSERVATION_LIPSCHITZ_NATIVE_CHART

open Set Filter Function Metric
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- On a positive cutoff slot the very same finite compact
observations read one original native chart for the limit and
for all sufficiently late approximating arcs. The readbacks
inherit genuine Lipschitz prices and uniform convergence. -/
theorem actualS1_same_limit_compact_observation_controls_full_original_native_window
    {M I : Type*} [Fintype I] (χ : I→M→ℝ)
    (chart : I→M→SpaceTimeModel) (O : I→Set M) (i : I)
    (a : ℕ→ℝ→M) (b : ℝ→M) (W : Set ℝ)
    (ε B : ℝ) (ε0 : 0<ε) (B0 : 0≤B)
    (pos : ∀ s∈W,2*ε≤χ i (b s))
    (cb : ∀ s∈W,‖(χ i (b s)) • chart i (b s)‖≤B)
    (ca : ∀ n s,s∈W→‖(χ i (a n s)) • chart i (a n s)‖≤B)
    (inO : ∀ p,χ i p≠0→p∈O i)
    (C : NNReal)
    (L : ∀ᶠ n in atTop,LipschitzOnWith C (fun s=>actualS1FiniteCutoffObservation χ chart (a n s)) W)
    (Lb : LipschitzOnWith C (fun s=>actualS1FiniteCutoffObservation χ chart (b s)) W)
    (conv : ∀ d>0,∀ᶠ n in atTop,∀ s∈W,
      dist (actualS1FiniteCutoffObservation χ chart (a n s))
        (actualS1FiniteCutoffObservation χ chart (b s))<d) :
    (∃ C : NNReal,LipschitzOnWith C (fun s=>chart i (b s)) W) ∧
    (∀ s∈W,b s∈O i) ∧
    (∀ᶠ n in atTop,(∀ s∈W,a n s∈O i) ∧
      ∃ C : NNReal,LipschitzOnWith C (fun s=>chart i (a n s)) W) ∧
    ∀ d>0,∀ᶠ n in atTop,∀ s∈W,dist (chart i (a n s)) (chart i (b s))<d := by
  have P₀ (s : ℝ) (S : s∈W) : ε≤χ i (b s) := by linarith only [pos s S,ε0]
  have LL := actualS1_same_compact_observation_lipschitz_reads_original_chart
    χ chart i b W ε B ε0 B0 P₀ cb C Lb
  have ⟨BB,UU⟩ := actualS1_same_finite_observation_uniform_limit_reads_native_chart
    χ chart O i a b W ε B ε0 B0 pos cb inO conv
  refine ⟨LL,BB,?_,fun d d0=>(UU d d0).mono (fun n N s S=>(N s S).2)⟩
  filter_upwards [conv ε ε0,L] with n U LN
  have F (s : ℝ) (S : s∈W) : ε≤χ i (a n s) := by
    let A := actualS1FiniteCutoffObservation χ chart (a n s)
    let B := actualS1FiniteCutoffObservation χ chart (b s)
    have H : dist (A i) (B i)≤dist A B := dist_le_pi_dist A B i
    have Q : dist (A i).1 (B i).1≤dist (A i) (B i) := by rw [Prod.dist_eq]; exact le_max_left _ _
    have T : dist (χ i (a n s)) (χ i (b s))<ε := (Q.trans H).trans_lt (U s S)
    rw [Real.dist_eq,abs_lt] at T
    linarith only [pos s S,T.1]
  exact ⟨fun s S=>inO _ (ε0.trans_le (F s S)).ne',
    actualS1_same_compact_observation_lipschitz_reads_original_chart
      χ chart i (a n) W ε B ε0 B0 F (ca n) C LN⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_limit_compact_observation_controls_full_original_native_window
