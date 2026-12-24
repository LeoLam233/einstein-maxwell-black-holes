import TOD6_HORIZON_FULL_HORIZONTAL_PHYSICAL_FLUX_R2
import NULL_AREA_GRADIENT_CONTDIFF_R2
import NULL_AREA_AC_SMOOTH_FACTORS_R2

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

theorem horizon_actual_physical_graphCoefficients_joint_C1
    (G : Cov2) {t : ℝ} {x : SpaceModel}
    (hG : ∀ i j, ContDiffAt ℝ 1 (fun q => G q i j) (fluxBoxFrame 1 (by norm_num) (t,x)))
    (hD : (G (fluxBoxFrame 1 (by norm_num) (t,x))).det < 0) :
    (∀ i j, ContDiffAt ℝ 1 (fun p : ℝ×SpaceModel => horizonPhysicalGraphA G p.2 i p.1 j) (t,x)) ∧
    ∀ i, ContDiffAt ℝ 1 (fun p : ℝ×SpaceModel => horizonPhysicalGraphC G p.2 i p.1) (t,x) := by
  let J := fluxBoxFrame 1 (by norm_num)
  have hρ : ContDiffAt ℝ 1 (chartVolumeDensity G) (J (t,x)) :=
    nullArea_volumeFactor_contDiffAt G hD hG
  have hInv (i j : Ix4) : ContDiffAt ℝ 1 (fun y => (G y)⁻¹ i j) (J (t,x)) :=
    nullArea_chartMetric_inverse_contDiffAt G hG hD.ne i j
  exact ⟨fun i j => (hρ.mul (hInv j.succ i.succ)).comp (t,x) J.contDiff.contDiffAt,
    fun i => (hρ.mul (hInv 0 i.succ)).neg.comp (t,x) J.contDiff.contDiffAt⟩

theorem horizon_actual_graph_vertical_C1
    (G : Cov2) {t : ℝ} {x : SpaceModel}
    (hG : ∀ i j, ContDiffAt ℝ 1 (fun q => G q i j) (fluxBoxFrame 1 (by norm_num) (t,x)))
    (hD : (G (fluxBoxFrame 1 (by norm_num) (t,x))).det < 0) :
    (∀ i j, ContDiffAt ℝ 1 (fun u => horizonPhysicalGraphA G x i u j) t) ∧
    ∀ i, ContDiffAt ℝ 1 (horizonPhysicalGraphC G x i) t := by
  have hC : ContDiffAt ℝ 1 (fun u : ℝ => (u,x)) t := contDiffAt_id.prodMk contDiffAt_const
  have h := horizon_actual_physical_graphCoefficients_joint_C1 G hG hD
  constructor
  · intro i j
    change ContDiffAt ℝ 1 ((fun p : ℝ×SpaceModel => horizonPhysicalGraphA G p.2 i p.1 j) ∘
      fun u : ℝ => (u,x)) t
    exact (h.1 i j).comp t hC
  · intro i
    change ContDiffAt ℝ 1 ((fun p : ℝ×SpaceModel => horizonPhysicalGraphC G p.2 i p.1) ∘
      fun u : ℝ => (u,x)) t
    exact (h.2 i).comp t hC

end
end EMClassification
#print axioms EMClassification.horizon_actual_physical_graphCoefficients_joint_C1
#print axioms EMClassification.horizon_actual_graph_vertical_C1