import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.UniformConvergence

/-! A fixed genuinely parameterized compact chart arc admits
a single uniformly convergent subsequence in the same metric
patch. Membership of its limit in the original compact region
and the original Lipschitz price survive. -/
namespace EMClassification.Tod4
open Set Filter Function Metric TopologicalSpace
open scoped Topology BoundedContinuousFunction
noncomputable section

theorem actualS1_actual_short_arcs_compact_uniform_subsequence
    {X Y : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Y]
    (K : Set Y) (Kc : IsCompact K) (γ : ℕ→X→ᵇY)
    (C : NNReal) (L : ∀ n,LipschitzWith C (γ n))
    (inside : ∀ n t,γ n t∈K) :
    ∃ b : X→ᵇY,∃ φ : ℕ→ℕ,StrictMono φ ∧ Tendsto (γ∘φ) atTop (𝓝 b) ∧
      (∀ t,b t∈K) ∧ LipschitzWith C b := by
  let A := range γ
  have L' (v : A) : LipschitzWith C (v.val : X→Y) := by
    obtain ⟨n,H⟩ := v.property
    exact H ▸ L n
  have E : Equicontinuous ((↑) : A→X→Y) :=
    (LipschitzWith.uniformEquicontinuous ((↑) : A→X→Y) C L').equicontinuous
  have K' : IsCompact (closure A) := BoundedContinuousFunction.arzela_ascoli K Kc A
    (fun f t F=>by obtain ⟨n,rfl⟩ := F; exact inside n t) E
  obtain ⟨b,_,φ,M,P⟩ := K'.isSeqCompact (x:=γ) (fun n=>subset_closure (mem_range_self n))
  have point (t : X) : Tendsto (fun n=>γ (φ n) t) atTop (𝓝 (b t)) :=
    ((BoundedContinuousFunction.lipschitz_eval_const t).continuous.tendsto b).comp P
  refine ⟨b,φ,M,P,fun t=>Kc.isClosed.mem_of_tendsto (point t)
    (Eventually.of_forall (fun n=>inside (φ n) t)),?_⟩
  apply LipschitzWith.of_dist_le_mul
  intro s t
  exact le_of_tendsto ((point s).dist (point t))
    (Eventually.of_forall (fun n=>(L (φ n)).dist_le_mul s t))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_actual_short_arcs_compact_uniform_subsequence