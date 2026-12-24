import GEODESIC_ACTUAL_AF_NULL_NORMAL_FRAME_R2
import DOC_ACTUAL_AF_MATRIX_PAIR_R2

open Set Function Filter
open scoped Topology
namespace EMClassification

/-- These are the two diagonal Gauss readings in the AF labels.
Keeping the constants visible lets the sphere be chosen once, before
the first-arrival construction. -/
theorem actual_normalized_AF_error {B : ChartBilinear} {J : EndDerivative}
    {n : SpaceTimeModel} (F : ActualSpacelikeFrame B J n)
    {h K : SpatialCov2} {x : SpaceModel} {c : ℝ} (hc : 0 ≤ c)
    (hh : ∀ i j, ‖fderiv ℝ (fun y => h y i j) x‖ ≤ c)
    (hK : ∀ i j, |K x i j| ≤ c)
    (a : ActualEndUnitSphere) (k A : SpaceTimeModel) (v : SpaceModel)
    (hk : B k k = 0) (hn : ∀ w, inner ℝ a.val w = 0 → B k (J w) = 0)
    (hβ : B k (J a.val) ≠ 0)
    (hN : B n A = -endMatrixPair (K x) v v)
    (hT : ∀ w, B (J w) A = endMatrixPair (endMatrixDiff h x v) w v -
      endMatrixPair (endMatrixDiff h x w) v v / 2) :
    |(B k (J a.val))⁻¹ * B k A| ≤ 45 * c * ‖v‖^2 := by
  obtain ⟨s,w,he,hs,hw⟩ := F.null_radial_split a k hk hn hβ
  have hv := norm_nonneg v
  have hp : |s * B n A| ≤ 18 * c * ‖v‖^2 := by
    rw [abs_mul,hN,abs_neg]
    have h := mul_le_mul hs (endMatrixPair_bound hK v v) (abs_nonneg _) (by norm_num)
    exact h.trans_eq (by ring)
  have h1 : |endMatrixPair (endMatrixDiff h x v) w v| ≤ 18 * c * ‖v‖^2 := by
    refine (endMatrixDiff_bound hh v w v).trans ?_
    calc
      _ ≤ 9 * (c * ‖v‖) * 2 * ‖v‖ := by gcongr
      _ = _ := by ring
  have h2 : |endMatrixPair (endMatrixDiff h x w) v v / 2| ≤ 9 * c * ‖v‖^2 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    refine (div_le_div_of_nonneg_right (endMatrixDiff_bound hh w v v) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    calc
      _ ≤ 9 * (c * 2) * ‖v‖ * ‖v‖ / 2 := by gcongr
      _ = _ := by ring
  have ht : |B (J w) A| ≤ 27 * c * ‖v‖^2 := by
    rw [hT w,sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    exact (add_le_add h1 h2).trans_eq (by ring)
  have hj := congrArg (B.flip A) he
  change B ((B k (J a.val))⁻¹ • k) A = B (s • n + J w) A at hj
  rw [map_smul,smul_apply,smul_eq_mul,map_add,add_apply,map_smul,smul_apply,smul_eq_mul] at hj
  rw [hj]
  exact (abs_add_le _ _).trans ((add_le_add hp ht).trans_eq (by ring))

end EMClassification
#print axioms EMClassification.actual_normalized_AF_error
