import TOD6_ACTUAL_HORIZON_BOX_INWARD_NULL_ENTERS_R3
import TOD6_HORIZON_GENERATOR_NULL_TRANSVERSE_PAST

open Set Filter
open scoped Topology
namespace EMClassification
noncomputable section

/-- In the actual ordinary future sheet graph, a future normalization of
the defining conormal is a negative multiple, and the null cross
normalization therefore points strictly towards the exterior side. -/
theorem horizon_generator_physical_inward_transverse_defining_derivative
    {G : Cov2} {z : SpaceTimeModel} {r : SpaceTimeModel → ℝ}
    (K N : SpaceTimeModel) (c : ℝ) (hc : 0 < c)
    (hDet : IsUnit (G z).det)
    (hK : K = (-c) • chartGradient G r z)
    (hCross : chartB G z N K = 1) :
    fderiv ℝ r z N = -c⁻¹ ∧ fderiv ℝ r z N < 0 := by
  have h := hCross
  rw [hK,map_smul,smul_eq_mul,chartGradient_pair G r z N hDet] at h
  have h' : fderiv ℝ r z N = -c⁻¹ := by
    have hm : fderiv ℝ r z N * c = -1 := by nlinarith only [h]
    have hf := (eq_div_iff hc.ne').2 hm
    simpa only [neg_div,one_div] using hf
  exact ⟨h',h'.trans_lt (neg_lt_zero.mpr (inv_pos.mpr hc))⟩

end
end EMClassification
#print axioms EMClassification.horizon_generator_physical_inward_transverse_defining_derivative