import TOD6_HORIZON_GENERATOR_ACTUAL_CHART_IVP_SMOOTH_R2
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

open Set Filter
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
open GeodesicPath

theorem actualChartIVP_smooth_for_original_affine_metric
    (G : Cov2) (O : Set SpaceTimeModel) (hO : IsOpen O) (z : SpaceTimeModel)
    (hz : z ∈ O)
    (hG : ContDiffOn ℝ ∞ (geodesicField G) ((Prod.fst : GeodesicState → SpaceTimeModel) ⁻¹' O)) :
    ∃ A : ActualChartIVP G O z, ∀ x ∈ A.U, ContDiffAt ℝ ∞ A.sol x := by
  let P : GeodesicState := (z,0)
  let D := (Prod.fst : GeodesicState → SpaceTimeModel) ⁻¹' O
  have hD : IsOpen D := hO.preimage continuous_fst
  obtain ⟨r,hr,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hD.mem_nhds (show P ∈ D from hz))
  let b : ContDiffBump P := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let F := geodesicField G
  let f := fun x : GeodesicState => b x • F x
  have hf : ContDiff ℝ ∞ f := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ D
    · exact b.contDiff.contDiffAt.smul (hG.contDiffAt (hD.mem_nhds hx))
    · have hball' : x ∉ Metric.closedBall P b.rOut := fun h => hx (hball h)
      apply (contDiffAt_const (c := (0:GeodesicState))).congr_of_eventuallyEq
      filter_upwards [(Metric.isClosed_closedBall).isOpen_compl.mem_nhds hball'] with y hy
      have hdist : b.rOut ≤ dist y P := le_of_lt (lt_of_not_ge (fun h =>
        hy (Metric.mem_closedBall.mpr h)))
      change b y • F y = 0
      rw [b.zero_of_le_dist hdist,zero_smul]
  have hcore (y : GeodesicState) (hy : y ∈ Metric.closedBall P b.rIn) : f y = F y := by
    change b y • F y = F y
    rw [b.one_of_mem_closedBall hy,one_smul]
  have hRest : f P = 0 := (hcore P (Metric.mem_closedBall_self b.rIn_pos.le)).trans (geodesicField_zero G z)
  obtain ⟨T,hT,U,hU,hP,sol,hsol,hreg,hEq⟩ := actualGeodesicPhase_localSolve_fixedBox_smooth f hf P hRest
  obtain ⟨V,hV,hPV,hVU,hstay⟩ := actualFixedBox_stays_in_core P b.rIn b.rIn_pos
    sol hsol (hreg _ hP).continuousAt U hU hP
  have hGerm : f =ᶠ[𝓝 P] F := by
    filter_upwards [Metric.closedBall_mem_nhds P b.rIn_pos] with y hy
    exact hcore y hy
  refine ⟨⟨T,hT,V,hV,hPV,f,hf.of_le (by simp),hGerm,sol,hsol,
    fun x hx => (hreg x (hVU hx)).of_le (by simp),fun x hx => hEq x (hVU hx),?_,?_⟩,
    fun x hx => hreg x (hVU hx)⟩
  · intro x hx t
    exact hball (Metric.closedBall_subset_closedBall b.rIn_lt_rOut.le (hstay x hx t))
  · intro x hx t
    exact hcore _ (hstay x hx t)

end
end EMClassification
#print axioms EMClassification.actualChartIVP_smooth_for_original_affine_metric