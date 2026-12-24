import TOD4_S1_ACTUAL_FINITE_SMOOTH_ORIGINAL_NATIVE_CUTOFF_COVER_R2

open Set Filter Function TopologicalSpace
open scoped Topology Manifold ContDiff
namespace EMClassification.Tod4
noncomputable section
variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [IsManifold STModel ∞ M]

/-- An actual weighted native-chart observation is smooth on the
original manifold. Where the chart is not defined in physical terms,
the compact cutoff vanishes on a neighborhood, not just at the point. -/
theorem actualS1_original_smooth_cutoff_observation_has_genuine_physical_jets
    (p : M) (χ : M→ℝ) (S : ContMDiff STModel 𝓘(ℝ) ∞ χ)
    (sup : tsupport χ⊆(extChartAt STModel p).source) :
    ContMDiff STModel (𝓘(ℝ).prod 𝓘(ℝ,SpaceTimeModel)) ∞
      (fun x=>(χ x,χ x • extChartAt STModel p x)) := by
  have R : ContMDiff STModel 𝓘(ℝ,SpaceTimeModel) ∞
      (fun x=>χ x • extChartAt STModel p x) := by
    intro x
    by_cases X : x∈(extChartAt STModel p).source
    · have C : ContMDiffAt STModel 𝓘(ℝ,SpaceTimeModel) ∞ (extChartAt STModel p) x :=
        (contMDiffOn_extChartAt (I:=STModel) (x:=p) (n:=∞)).contMDiffAt (by simpa only [extChartAt_source] using (isOpen_extChartAt_source p).mem_nhds X)
      exact (S.contMDiffAt.smul C).contMDiffWithinAt
    · have X' : x∉tsupport χ := fun P=>X (sup P)
      have E : (fun x=>χ x • extChartAt STModel p x)=ᶠ[𝓝 x](fun _=>(0:SpaceTimeModel)) := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.eventually_mem X'] with w W
        rw [notMem_support.mp (fun h=>W (subset_tsupport _ h)),zero_smul]
      exact ((contMDiffAt_const (c:=(0:SpaceTimeModel))).congr_of_eventuallyEq E).contMDiffWithinAt
  exact S.prodMk R

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_original_smooth_cutoff_observation_has_genuine_physical_jets
