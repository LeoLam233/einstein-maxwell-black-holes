import TOD6_HORIZON_PHYSICAL_GRAPH_COMPACT_JETS
import TOD6_HORIZON_GRAPH_PAIR_EXTENDED_GAP_WEAK_R3
import TOD6_HORIZON_ACTUAL_GRAPH_DRIFT_UNIFORM_BOUND_R2

open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators
namespace EMClassification
noncomputable section

def horizonPhysicalGraphDrift (G : Cov2) (b w : SpaceModel → ℝ)
    (x : SpaceModel) (i : Fin 3) : ℝ :=
  ∫ θ in (0:ℝ)..1,
    (∑ j : Fin 3, deriv (fun u => horizonPhysicalGraphA G x i u j)
      (b x+θ*(w x-b x))*fderiv ℝ w x (horizonWrittenBasis j))+
    deriv (horizonPhysicalGraphC G x i) (b x+θ*(w x-b x))

theorem horizon_physical_graph_trace_from_joint
    (G : Cov2) (a : SpaceModel → ℝ) {K : Set SpaceModel} {T : ℝ}
    (ha : ContinuousOn a K) (haB : ∀ x ∈ K, a x ∈ Icc (-T) T)
    (hJet : ∀ p ∈ Icc (-T) T ×ˢ K,
      (∀ i j, ContDiffAt ℝ 1 (fun y : ℝ×SpaceModel => horizonPhysicalGraphA G y.2 i y.1 j) p) ∧
      ∀ i, ContDiffAt ℝ 1 (fun y : ℝ×SpaceModel => horizonPhysicalGraphC G y.2 i y.1) p) :
    (∀ i j, ContinuousOn (fun x => horizonPhysicalGraphA G x i (a x) j) K) ∧
    (∀ i, ContinuousOn (fun x => horizonPhysicalGraphC G x i (a x)) K) := by
  constructor
  · intro i j
    exact horizon_joint_graph_coefficient_trace_continuous
      (fun y => horizonPhysicalGraphA G y.2 i y.1 j) a
      (fun p hp => ((hJet p hp).1 i j).continuousAt.continuousWithinAt) ha haB
  · intro i
    exact horizon_joint_graph_coefficient_trace_continuous
      (fun y => horizonPhysicalGraphC G y.2 i y.1) a
      (fun p hp => ((hJet p hp).2 i).continuousAt.continuousWithinAt) ha haB

theorem horizon_physical_named_drift_aemeasurable
    (G : Cov2) (b w : SpaceModel → ℝ) {K : Set SpaceModel} (hK : IsCompact K)
    {T : ℝ} (hBox : ∀ x ∈ K, b x ∈ Icc (-T) T ∧ w x ∈ Icc (-T) T)
    (hb : ContinuousOn b K) (hw : ContinuousOn w K)
    (hdw : ∀ j : Fin 3, ContinuousOn (fun x => fderiv ℝ w x (horizonWrittenBasis j)) K)
    (hJet : ∀ p ∈ Icc (-T) T ×ˢ K,
      (∀ i j, ContDiffAt ℝ 1 (fun y : ℝ×SpaceModel => horizonPhysicalGraphA G y.2 i y.1 j) p) ∧
      ∀ i, ContDiffAt ℝ 1 (fun y : ℝ×SpaceModel => horizonPhysicalGraphC G y.2 i y.1) p) :
    ∀ i, AEStronglyMeasurable (fun x => horizonPhysicalGraphDrift G b w x i)
      ((volume : Measure SpaceModel).restrict K) := by
  intro i
  have hD (j : Fin 3) : ContinuousOn (fun x => fderiv ℝ w x (nullAreaWrittenAxis j)) K := by
    rw [horizon_actual_nullAxis_eq_writtenBasis]
    exact hdw j
  have h := horizon_physical_graph_drift_aemeasurable G b w hK (T:=T) hBox hb hw hD hJet i
  simpa only [horizonPhysicalGraphDrift,horizon_actual_nullAxis_eq_writtenBasis] using h

theorem horizon_physical_named_drift_bounded
    (G : Cov2) (b w : SpaceModel → ℝ) {K : Set SpaceModel} (hK : IsCompact K)
    {T W : ℝ} (hW : 0 ≤ W)
    (hBox : ∀ x ∈ K, b x ∈ Icc (-T) T ∧ w x ∈ Icc (-T) T)
    (hwB : ∀ x ∈ K, ∀ i : Fin 3, |fderiv ℝ w x (horizonWrittenBasis i)| ≤ W)
    (hJet : ∀ p ∈ Icc (-T) T ×ˢ K,
      (∀ i j, ContDiffAt ℝ 1 (fun y : ℝ×SpaceModel => horizonPhysicalGraphA G y.2 i y.1 j) p) ∧
      ∀ i, ContDiffAt ℝ 1 (fun y : ℝ×SpaceModel => horizonPhysicalGraphC G y.2 i y.1) p) :
    ∃ MB ≥ 0, ∀ x ∈ K, ∀ i, |horizonPhysicalGraphDrift G b w x i| ≤ MB := by
  obtain ⟨⟨NA,hNA,hNAb⟩,NC,hNC,hNCb⟩ := horizon_actual_graph_vertical_jet_uniform_bounds G hK (T:=T) hJet
  have hWB : ∀ x ∈ K, ∀ i, |fderiv ℝ w x (nullAreaWrittenAxis i)| ≤ W := by
    simp only [horizon_actual_nullAxis_eq_writtenBasis]
    exact hwB
  refine ⟨3*NA*W+NC,by positivity,?_⟩
  have h := horizon_actual_graph_drift_uniform_bound G b w
    (K:=K) (T:=T) (A₀:=NA) (C₀:=NC) (W₀:=W) hNA hW hBox hNAb hNCb hWB
  simpa only [horizonPhysicalGraphDrift,horizon_actual_nullAxis_eq_writtenBasis] using h

end
end EMClassification
#print axioms EMClassification.horizon_physical_graph_trace_from_joint
#print axioms EMClassification.horizon_physical_named_drift_aemeasurable
#print axioms EMClassification.horizon_physical_named_drift_bounded
