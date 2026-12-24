import TOD4_S1_ACTUAL_COMPACT_NATIVE_OBSERVATION_LOCAL_READBACK_PRICE_R3
import Mathlib.Topology.MetricSpace.Pseudo.Pi

open Set Filter Function Metric
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- A genuine positive cutoff slot reads the original chart derivative
domain from the same compact observation Lipschitz bound. Neither an
inverse on the whole Euclidean product nor new ambient interpolation is
needed. -/
theorem actualS1_same_compact_observation_lipschitz_reads_original_chart
    {M I : Type*} [Fintype I] (χ : I→M→ℝ)
    (chart : I→M→SpaceTimeModel) (i : I) (b : ℝ→M) (W : Set ℝ)
    (ε B : ℝ) (ε0 : 0<ε) (B0 : 0≤B)
    (pos : ∀ s∈W,ε≤χ i (b s))
    (cap : ∀ s∈W,‖(χ i (b s)) • chart i (b s)‖≤B)
    (K : NNReal)
    (L : LipschitzOnWith K (fun s=>actualS1FiniteCutoffObservation χ chart (b s)) W) :
    ∃ C : NNReal,LipschitzOnWith C (fun s=>chart i (b s)) W := by
  let Q : NNReal := ⟨ε⁻¹+B/ε^2,
    add_nonneg (inv_nonneg.mpr ε0.le) (div_nonneg B0 (sq_nonneg _))⟩
  refine ⟨Q*K,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro s S t T
  let X := actualS1FiniteCutoffObservation χ chart (b s)
  let Y := actualS1FiniteCutoffObservation χ chart (b t)
  have hX : χ i (b s)≠0 := (ε0.trans_le (pos s S)).ne'
  have hY : χ i (b t)≠0 := (ε0.trans_le (pos t T)).ne'
  have Xc : (X i).1⁻¹ • (X i).2=chart i (b s) :=
    actualS1_same_finite_cutoff_chart_from_nonzero_observation_weight χ chart i (b s) hX
  have Yc : (Y i).1⁻¹ • (Y i).2=chart i (b t) :=
    actualS1_same_finite_cutoff_chart_from_nonzero_observation_weight χ chart i (b t) hY
  have A := actualS1_native_observation_nonzero_slot_recovers_chart_Lipschitz_price
    (X i) (Y i) ε B ε0 (pos s S) (pos t T) (cap t T)
  rw [Xc,Yc] at A
  have P : dist (X i) (Y i)≤dist X Y := dist_le_pi_dist X Y i
  have Ln : dist X Y≤(K:ℝ)*dist s t := L.dist_le_mul s S t T
  rw [dist_eq_norm]
  calc
    _≤(Q:ℝ)*dist (X i) (Y i) := A
    _≤(Q:ℝ)*((K:ℝ)*dist s t) := mul_le_mul_of_nonneg_left (P.trans Ln) Q.coe_nonneg
    _=_ := by rw [NNReal.coe_mul,mul_assoc]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_compact_observation_lipschitz_reads_original_chart
