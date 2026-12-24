import TOD6_HORIZON_GRAPH_DRIFT_AEMEASURABLE_R3
import TOD6_HORIZON_FINITE_FAMILY_COMPACT_BOUND

open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff BigOperators
namespace EMClassification
noncomputable section

theorem horizon_joint_graph_coefficient_trace_continuous
    (f : ℝ×SpaceModel → ℝ) (b : SpaceModel → ℝ)
    {K : Set SpaceModel} {T : ℝ}
    (hf : ContinuousOn f (Icc (-T) T ×ˢ K))
    (hb : ContinuousOn b K) (hB : ∀ x ∈ K, b x ∈ Icc (-T) T) :
    ContinuousOn (fun x => f (b x,x)) K :=
  hf.comp (hb.prodMk continuousOn_id) (fun x hx => ⟨hB x hx,hx⟩)

theorem horizon_actual_graph_vertical_jet_uniform_bounds
    (G : Cov2) {K : Set SpaceModel} {T : ℝ} (hK : IsCompact K)
    (hJet : ∀ p ∈ Icc (-T) T ×ˢ K,
      (∀ i j, ContDiffAt ℝ 1 (fun y : ℝ×SpaceModel => horizonPhysicalGraphA G y.2 i y.1 j) p) ∧
      ∀ i, ContDiffAt ℝ 1 (fun y : ℝ×SpaceModel => horizonPhysicalGraphC G y.2 i y.1) p) :
    (∃ NA ≥ 0, ∀ x ∈ K, ∀ t ∈ Icc (-T) T, ∀ i j,
      |deriv (fun u => horizonPhysicalGraphA G x i u j) t| ≤ NA) ∧
    (∃ NC ≥ 0, ∀ x ∈ K, ∀ t ∈ Icc (-T) T, ∀ i,
      |deriv (horizonPhysicalGraphC G x i) t| ≤ NC) := by
  let Q := Icc (-T) T ×ˢ K
  have hQ : IsCompact Q := isCompact_Icc.prod hK
  let F := fun (ij : Fin 3 × Fin 3) (p : ℝ×SpaceModel) =>
    horizonPhysicalGraphA G p.2 ij.1 p.1 ij.2
  let E := fun (i : Fin 3) (p : ℝ×SpaceModel) => horizonPhysicalGraphC G p.2 i p.1
  let F' := fun ij (p : ℝ×SpaceModel) => deriv (fun t => F ij (t,p.2)) p.1
  let E' := fun i (p : ℝ×SpaceModel) => deriv (fun t => E i (t,p.2)) p.1
  have hF (ij : Fin 3 × Fin 3) : ContinuousOn (F' ij) Q :=
    horizon_vertical_jet_continuousOn (F ij) (fun p hp => (hJet p hp).1 ij.1 ij.2)
  have hE (i : Fin 3) : ContinuousOn (E' i) Q :=
    horizon_vertical_jet_continuousOn (E i) (fun p hp => (hJet p hp).2 i)
  obtain ⟨NA,hNA,hNAb⟩ := horizon_finite_family_uniform_bound_on_compact F' hQ hF
  obtain ⟨NC,hNC,hNCb⟩ := horizon_finite_family_uniform_bound_on_compact E' hQ hE
  exact ⟨⟨NA,hNA,fun x hx t ht i j => hNAb (i,j) (t,x) ⟨ht,hx⟩⟩,
    ⟨NC,hNC,fun x hx t ht i => hNCb i (t,x) ⟨ht,hx⟩⟩⟩

end
end EMClassification
#print axioms EMClassification.horizon_joint_graph_coefficient_trace_continuous
#print axioms EMClassification.horizon_actual_graph_vertical_jet_uniform_bounds
