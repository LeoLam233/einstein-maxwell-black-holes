import TOD6_HORIZON_GENERATOR_ACTUAL_CUTOFF_SOLVE_SMOOTH_R3
import GEODESIC_ACTUAL_CHART_IVP
import GEODESIC_ACTUAL_JOINT_EXP_R2

open Set Filter
open scoped Topology ContDiff Manifold
namespace EMClassification
open GeodesicPath
noncomputable section

theorem actualChartIVP_exists_smooth
    {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [IsManifold STModel 1 M]
    (g : MetricField M) (hg : SmoothTwoTensor g) (hL : LorentzSignature g)
    (p : M) (O : Set SpaceTimeModel) (ho : IsOpen O)
    (hsub : O ⊆ (extChartAt STModel p).target) (z : SpaceTimeModel) (hz : z ∈ O) :
    ∃ A : ActualChartIVP (coordTensor g p) O z, ∀ x ∈ A.U, ContDiffAt ℝ ∞ A.sol x := by
  let P : GeodesicState := (z,0)
  let D := (Prod.fst : GeodesicState → SpaceTimeModel) ⁻¹' O
  have hD : IsOpen D := ho.preimage continuous_fst
  obtain ⟨r,hr,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hD.mem_nhds (show P ∈ D from hz))
  let b : ContDiffBump P := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  have hb : Metric.closedBall P b.rOut ⊆
      (Prod.fst : GeodesicState → SpaceTimeModel) ⁻¹' (extChartAt STModel p).target :=
    fun _ hx => hsub (hball hx)
  obtain ⟨f,hf,hcore,T,hT,U,hU,hPU,sol,hsol,hreg,heq⟩ :=
    actualWrittenGeodesicField_cutoff_localSolve_smooth g hg hL p z b hb
  obtain ⟨V,hV,hPV,hVU,hstay⟩ := actualFixedBox_stays_in_core P b.rIn b.rIn_pos
    sol hsol (hreg _ hPU).continuousAt U hU hPU
  have hgerm : f =ᶠ[𝓝 P] geodesicField (coordTensor g p) := by
    filter_upwards [Metric.closedBall_mem_nhds P b.rIn_pos] with x hx
    exact hcore x hx
  refine ⟨⟨T,hT,V,hV,hPV,f,hf.of_le (by simp),hgerm,sol,hsol,
    fun x hx => (hreg x (hVU hx)).of_le (by simp),fun x hx => heq x (hVU hx),?_,?_⟩,?_⟩
  · intro x hx t
    exact hball (Metric.closedBall_subset_closedBall b.rIn_lt_rOut.le (hstay x hx t))
  · intro x hx t
    exact hcore _ (hstay x hx t)

  · intro x hx
    exact hreg x (hVU hx)

theorem ActualChartIVP.actual_exp_contDiffAt_infty
    {G : Cov2} {O : Set SpaceTimeModel} {z : SpaceTimeModel}
    (A : ActualChartIVP G O z) (hA : ∀ x ∈ A.U, ContDiffAt ℝ ∞ A.sol x)
    {x : GeodesicState} (hx : x ∈ A.domain) :
    ContDiffAt ℝ ∞ A.exp x := by
  let S := geodesicStateScale A.T⁻¹
  have hu : ContDiffAt ℝ ∞ (A.sol ∘ S) x :=
    (hA (S x) hx).comp x S.contDiff.contDiffAt
  exact ((evaluatePathCLM A.finalTime).contDiff.contDiffAt.comp x hu).fst

end
end EMClassification
#print axioms EMClassification.actualChartIVP_exists_smooth
#print axioms EMClassification.ActualChartIVP.actual_exp_contDiffAt_infty