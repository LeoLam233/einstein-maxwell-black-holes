import TOD4_S1_ACTUAL_SMOOTH_CUTOFF_OBSERVATION_PHYSICAL_JETS_R4
import TOD4_S1_ACTUAL_PHYSICAL_COMPACT_UNIT_SPEED_BOUNDS_NATIVE_OBSERVATION_JET

open Set Filter Function Metric
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- Both actual compact observation slots are ordinarily smooth
in every native receiving chart, including away from the support. -/
theorem Tod4.actualS1_ordinary_native_coordinates_read_smooth_cutoff_observation
    (p q : M) (χ : M→ℝ) (χS : ContMDiff STModel 𝓘(ℝ) ∞ χ)
    (sup : tsupport χ⊆(extChartAt STModel p).source) :
    ContDiffOn ℝ ∞ (fun y=>let x := (extChartAt STModel q).symm y
      (χ x,χ x • extChartAt STModel p x)) (extChartAt STModel q).target := by
  let F := fun x=>(χ x,χ x • extChartAt STModel p x)
  let e := extChartAt STModel q
  have C := actualS1_original_smooth_cutoff_observation_has_genuine_physical_jets p χ χS sup
  have Sd : ContMDiff STModel 𝓘(ℝ,SpaceTimeModel) ∞ (Prod.snd∘F) :=
    contMDiff_snd.comp C
  have S₁ : ContDiffOn ℝ ∞ (χ∘e.symm) e.target :=
    contMDiffOn_iff_contDiffOn.mp (χS.comp_contMDiffOn (contMDiffOn_extChartAt_symm q))
  have S₂ : ContDiffOn ℝ ∞ ((Prod.snd∘F)∘e.symm) e.target :=
    contMDiffOn_iff_contDiffOn.mp (Sd.comp_contMDiffOn (contMDiffOn_extChartAt_symm q))
  exact S₁.prodMk S₂

set_option maxHeartbeats 900000 in
/-- One common speed for all actual compact observation slots; genuine
wider physical curves may be observed through any source chart
in which their true auxiliary velocity is unit. -/
theorem ClassificationInput.actualS1_original_compact_finite_observations_share_one_true_speed
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x)
    (VS : ∀ j y,y∈(extChartAt STModel j).target→ContDiffAt ℝ ∞ (writtenTime V j) y)
    (K : Set M) (Kc : IsCompact K) (KT : ∀ x∈K,H.g x (V x) (V x)<0)
    {I : Type*} [Fintype I] (p : I→M) (χ : I→M→ℝ)
    (S : ∀ i,ContMDiff STModel 𝓘(ℝ) ∞ (χ i)) (sup : ∀ i,tsupport (χ i)⊆(extChartAt STModel (p i)).source) :
    let F := Tod4.actualS1FiniteCutoffObservation χ (fun i=>extChartAt STModel (p i))
    ∃ C>0,∀ (γ : ℝ→M) (t : ℝ),γ t∈K→ContinuousAt γ t→
      (∀ p,γ t∈(extChartAt STModel p).source→
        let b := (extChartAt STModel p)∘γ
        ∃ u,HasDerivAt b u t ∧ H.originalAuxiliaryNullMetric V p (b t) u u=1) →
      ∃ w,HasDerivAt (F∘γ) w t ∧ ‖w‖≤C := by
  classical
  intro F
  have written (q : M) : ContDiffOn ℝ ∞ (F∘(extChartAt STModel q).symm) (extChartAt STModel q).target := by
    apply contDiffOn_pi.mpr
    intro i
    exact Tod4.actualS1_ordinary_native_coordinates_read_smooth_cutoff_observation
      (p i) q (χ i) (S i) (sup i)
  exact H.actualS1_original_compact_auxiliary_unit_velocities_bound_same_smooth_observation
    V VS K Kc KT F written

end
end EMClassification
#print axioms EMClassification.Tod4.actualS1_ordinary_native_coordinates_read_smooth_cutoff_observation
#print axioms EMClassification.ClassificationInput.actualS1_original_compact_finite_observations_share_one_true_speed
