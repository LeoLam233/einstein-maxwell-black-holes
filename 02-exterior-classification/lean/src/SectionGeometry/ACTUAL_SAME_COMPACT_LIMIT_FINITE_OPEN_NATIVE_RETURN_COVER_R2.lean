import TOD4_S1_ACTUAL_COMPACT_OBSERVATION_LIPSCHITZ_NATIVE_CHART
import TOD4_S1_ACTUAL_SMOOTH_CUTOFF_OBSERVATION_PHYSICAL_JETS_R4

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification.Tod4
noncomputable section
variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [IsManifold STModel ∞ M]

/-- Extract fixed finitely many open native return-time sets from the
actual finite observation limit. They can have arbitrarily many
components; each still has its own single actual Lipschitz price. -/
theorem actualS1_same_physical_observation_limit_has_finite_open_native_return_cover
    {I : Type*} [Fintype I] (p : I→M) (χ : I→M→ℝ)
    (SC : ∀ i,ContMDiff STModel 𝓘(ℝ) ∞ (χ i))
    (supp : ∀ i,tsupport (χ i)⊆(extChartAt STModel (p i)).source)
    (K : Set M) (Kc : IsCompact K)
    (full : ∀ y∈K,∃ i,(χ i) y=1)
    (b : ℝ→M) (B : Continuous b) (inside : ∀ s≥0,b s∈K)
    (L : NNReal)
    (Lip : LipschitzOnWith L
      (actualS1FiniteCutoffObservation χ (fun i=>extChartAt STModel (p i))∘b) (Ici 0)) :
    let U := fun i=>{s : ℝ | 0<s ∧ 1/2<χ i (b s)}
    (∀ i,IsOpen (U i)) ∧
    (∀ s>0,∃ i,s∈U i) ∧
    (∀ i s,s∈U i→b s∈(extChartAt STModel (p i)).source) ∧
    ∀ i,∃ C : NNReal,LipschitzOnWith C ((extChartAt STModel (p i))∘b) (U i) := by
  intro U
  let E := fun i=>extChartAt STModel (p i)
  have bC (i : I) : Continuous (χ i∘b) := (SC i).continuous.comp B
  refine ⟨fun i=>isOpen_Ioi.inter (isOpen_Ioi.preimage (bC i)),?_,?_,?_⟩
  · intro s S
    obtain ⟨i,A⟩ := full (b s) (inside s S.le)
    refine ⟨i,S,?_⟩
    rw [A]
    norm_num
  · intro i s S
    exact supp i (subset_tsupport _ (show b s∈support (χ i) from
      ne_of_gt ((by norm_num : (0:ℝ)<1/2).trans S.2)))
  · intro i
    have F := actualS1_original_smooth_cutoff_observation_has_genuine_physical_jets (p i) (χ i) (SC i) (supp i)
    have W : Continuous (fun y=>χ i y • E i y) := continuous_snd.comp F.continuous
    obtain ⟨A,A0⟩ := Kc.exists_bound_of_continuousOn W.continuousOn
    have AZ (s : ℝ) (S : s∈U i) : ‖χ i (b s) • E i (b s)‖≤max A 0 :=
      (A0 (b s) (inside s S.1.le)).trans (le_max_left _ _)
    have inc : U i⊆Ici (0:ℝ) := fun s S=>S.1.le
    exact actualS1_same_compact_observation_lipschitz_reads_original_chart χ (fun j x=>E j x) i b (U i)
      (1/2) (max A 0) (by norm_num) (le_max_right _ _) (fun s S=>S.2.le) AZ L (Lip.mono inc)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_physical_observation_limit_has_finite_open_native_return_cover
