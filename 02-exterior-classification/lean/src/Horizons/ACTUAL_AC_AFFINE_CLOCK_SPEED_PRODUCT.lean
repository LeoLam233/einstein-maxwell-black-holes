import TOD6_HORIZON_ACTUAL_AUX_AFFINE_SPEED_EXACT
import GEODESIC_ACTUAL_NORMAL_WORLD_R4
import Mathlib.Analysis.Calculus.Deriv.Mul

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
namespace ActualNormalBox
variable {G : Cov2} {O : Set SpaceTimeModel} {z : SpaceTimeModel}
  {A : ActualChartIVP G O z} (B : ActualNormalBox A)

/-- A.e. speed of the original ray, computed by differentiating
the true exponential at the actual logarithm. No separate
affine branch or normalization of the tangent is introduced. -/
theorem auxiliary_speed_from_same_affine_ray
    (Q : SpaceTimeModel → ChartBilinear)
    {x : SpaceTimeModel} (hx : x ∈ ball z B.r)
    (c : ℝ → SpaceTimeModel) (ρ : ℝ → ℝ) (v : SpaceTimeModel)
    (t d : ℝ) (hd : 0 < d)
    (hy : c t ∈ ball z B.r) (hl : B.log x (c t) = ρ t • v)
    (hρ : HasDerivAt ρ d t) (hc : c =ᶠ[𝓝 t] fun s => A.endpoint x (ρ s • v))
    {u : SpaceTimeModel} (hu : HasDerivAt c u t) (hUnit : Q (c t) u u = 1) :
    let w := fderiv ℝ (A.endpoint x) (ρ t • v) v
    u = d • w ∧ 0 < Q (c t) w w ∧ d * Real.sqrt (Q (c t) w w) = 1 := by
  dsimp only
  let w := fderiv ℝ (A.endpoint x) (ρ t • v) v
  have hD : (x,ρ t • v) ∈ A.domain := by rw [← hl]; exact B.log_domain hx hy
  have he : DifferentiableAt ℝ (A.endpoint x) (ρ t • v) :=
    (A.exp_regular hD).differentiableAt (by decide)
  have hR := he.hasFDerivAt.comp_hasDerivAt t (hρ.smul_const v)
  have hR' : HasDerivAt (fun s => A.endpoint x (ρ s • v)) (d • w) t := by
    simpa only [Function.comp_def,map_smul,w] using hR
  have hEq : u = d • w := hu.unique (hR'.congr_of_eventuallyEq hc)
  exact ⟨hEq,horizon_actual_aux_unit_affine_speed_exact (Q (c t)) w d hd (hEq ▸ hUnit)⟩

end ActualNormalBox
end
end EMClassification
#print axioms EMClassification.ActualNormalBox.auxiliary_speed_from_same_affine_ray
