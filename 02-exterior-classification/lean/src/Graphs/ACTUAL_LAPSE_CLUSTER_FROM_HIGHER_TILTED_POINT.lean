import TOD4_GRAPH_LAPSE_CLUSTER_SEQUENCE_R2

/-! The point higher on the same original stationary orbit
from the limiting tilted patch belongs to the *original* closed
zero-lapse cluster. The proof transports the actual approximating
points through the same chart, along one late sequence. -/
namespace EMClassification.Tod4
open Set Filter Function Metric
open scoped Topology
noncomputable section
variable {B : Type*} [PseudoMetricSpace B] {E : Type*} [TopologicalSpace E]

theorem actualGraph_zero_lapse_cluster_reads_same_higher_tilted_root
    (u L : ℕ→B→ℝ) (ε : ℕ→ℝ) (hε : ∀ k,0<ε k)
    (n : ℕ→ℕ) (hn : Tendsto n atTop atTop)
    (X : (ℝ×E)→B×ℝ) (y : E) (a : ℕ→ℝ) (b : ℝ)
    (aT : Tendsto a atTop (𝓝 b)) (Xc : ContinuousAt X (b,y))
    (same : ∀ᶠ k in atTop,(X (a k,y)).2=u (n k) ((X (a k,y)).1))
    (zero : Tendsto (fun k=>L (n k) ((X (a k,y)).1)) atTop (𝓝 0))
    (x : B) (h d : ℝ) (endPoint : X (b,y)=(x,h+d)) :
    h+d ∈ graphZeroLapseHeights u L ε x := by
  have A : Tendsto (fun k=>(a k,y)) atTop (𝓝 (b,y)) := aT.prodMk_nhds tendsto_const_nhds
  have P := Xc.tendsto.comp A
  rw [endPoint] at P
  let v := fun k=>(X (a k,y)).1
  have Q : Tendsto (fun k=>(v k,u (n k) (v k))) atTop (𝓝 (x,h+d)) := by
    apply P.congr'
    filter_upwards [same] with k K
    exact Prod.ext rfl K
  exact graphZeroLapseHeights_of_actual_sequence u L ε hε x (h+d) n v hn Q zero

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_zero_lapse_cluster_reads_same_higher_tilted_root