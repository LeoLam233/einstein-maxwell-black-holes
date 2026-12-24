import GEODESIC_ACTUAL_RICCI_SCREEN_R2
import TOD6_HORIZON_LORENTZ_GRAM_FOUR_R2

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- Orthogonal projection to the spacelike screen, leaving the
chosen anchor vectors fixed. It uses the same varying physical
bilinear form and the same null normal everywhere. -/
def horizon_screen_project (B : ChartBilinear) (k n w : SpaceTimeModel) : SpaceTimeModel :=
  let v := w - (B k w / B k n) • n
  v - (B n v / B n k) • k

theorem horizon_screen_project_perp (B : ChartBilinear) (k n w : SpaceTimeModel)
    (hk : B k k = 0) (hkn : B k n ≠ 0) (hnk : B n k ≠ 0) :
    B k (horizon_screen_project B k n w) = 0 ∧ B n (horizon_screen_project B k n w) = 0 := by
  unfold horizon_screen_project
  constructor
  · rw [map_sub,map_smul,smul_eq_mul,hk,mul_zero,sub_zero,map_sub,map_smul,smul_eq_mul,
      div_mul_cancel₀ _ hkn,sub_self]
  · rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hnk,sub_self]

theorem horizon_screen_project_self (B : ChartBilinear) (k n w : SpaceTimeModel)
    (hk : B k w = 0) (hn : B n w = 0) :
    horizon_screen_project B k n w = w := by
  simp only [horizon_screen_project,hk,zero_div,zero_smul,sub_zero,hn]

theorem horizon_screen_project_C1
    (B : SpaceModel → ChartBilinear) (k : SpaceModel → SpaceTimeModel)
    (n w : SpaceTimeModel) {x : SpaceModel}
    (hB : ContDiffAt ℝ 1 B x) (hk : ContDiffAt ℝ 1 k x)
    (hkn : B x (k x) n ≠ 0) (hnk : B x n (k x) ≠ 0) :
    ContDiffAt ℝ 1 (fun y => horizon_screen_project (B y) (k y) n w) x := by
  let a := fun y => B y (k y) w / B y (k y) n
  let v := fun y => w-a y • n
  have ha : ContDiffAt ℝ 1 a x :=
    ((hB.clm_apply hk).clm_apply contDiffAt_const).div
      ((hB.clm_apply hk).clm_apply contDiffAt_const) hkn
  have hv : ContDiffAt ℝ 1 v x := contDiffAt_const.sub (ha.smul contDiffAt_const)
  exact hv.sub ((((hB.clm_apply contDiffAt_const).clm_apply hv).div
    ((hB.clm_apply contDiffAt_const).clm_apply hk) hnk).smul hk)

end
end EMClassification
#print axioms EMClassification.horizon_screen_project_perp
#print axioms EMClassification.horizon_screen_project_C1
