import GEODESIC_ACTUAL_NORMAL_ENERGY
import GEODESIC_ACTUAL_LORENTZ_NONDEGENERACY

open Set Filter Function
open scoped Manifold Topology
namespace EMClassification

theorem actual_negative_to_right {F : ℝ → ℝ} {d : ℝ}
    (hf : HasDerivAt F d 0) (hz : F 0 = 0) (hd : d < 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), F t < 0 := by
  have h : Tendsto (fun s : ℝ => s⁻¹ * F s) (𝓝[>] 0) (𝓝 d) := by
    simpa only [zero_add,hz,sub_zero,smul_eq_mul] using hf.tendsto_slope_zero_right
  filter_upwards [h.eventually (gt_mem_nhds hd),self_mem_nhdsWithin] with t ht ht'
  exact lt_of_not_ge (fun he => (not_le_of_gt ht)
    (mul_nonneg (inv_nonneg.mpr (show (0:ℝ)<t from ht').le) he))


/-- If an incoming and outgoing null leg cannot be joined more
quickly by moving the joint in any one tangent direction, their
actual metric covectors are positively proportional. The statement
needs only the common negative pairing with the time direction. -/
theorem actual_corner_covectors {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : E →ₗ[ℝ] ℝ) (T : E) (hf : f T < 0) (hg : g T < 0)
    (h : ∀ w, f w < 0 → ¬ 0 < g w) :
    ∃ a : ℝ, 0 < a ∧ ∀ w, g w = a * f w := by
  have hle (w : E) (hw : f w = 0) : g w ≤ 0 := by
    by_contra! hp
    have hc : Continuous (fun t : ℝ => g w + t * g T) :=
      continuous_const.add (continuous_id.mul continuous_const)
    have hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < g w + t * g T :=
      hc.continuousWithinAt.eventually (lt_mem_nhds (by simpa using hp))
    obtain ⟨t,ht,hpt⟩ := (hpos.and self_mem_nhdsWithin).exists
    apply h (w + t • T)
    · rw [map_add,map_smul,hw,zero_add,smul_eq_mul]
      exact mul_neg_of_pos_of_neg hpt hf
    · rw [map_add,map_smul,smul_eq_mul]
      exact ht
  have hzero (w : E) (hw : f w = 0) : g w = 0 := by
    have hn := hle (-w) (by rw [map_neg,hw,neg_zero])
    rw [map_neg] at hn
    exact le_antisymm (hle w hw) (neg_nonpos.mp hn)
  refine ⟨g T / f T,div_pos_of_neg_of_neg hg hf,fun w => ?_⟩
  have ha : f (w - (f w / f T) • T) = 0 := by
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hf.ne,sub_self]
  have hb := hzero _ ha
  rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at hb
  calc
    g w = f w / f T * g T := hb
    _ = g T / f T * f w := by ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

theorem actual_corner_positive (g : MetricField M) (hL : LorentzSignature g)
    (V : (x : M) → TVec x) (p : M) (u v : TVec p)
    (hu : FutureCausal g V p u) (hv : FutureCausal g V p v)
    (h : ∀ w, g p u w < 0 → ¬ 0 < g p v w) :
    ∃ a : ℝ, 0 < a ∧ v = a • u := by
  obtain ⟨a,ha,he⟩ := actual_corner_covectors (g p u).toLinearMap (g p v).toLinearMap
    (V p) hu.2 hv.2 h
  refine ⟨a,ha,sub_eq_zero.mp (actualLorentz_nondegenerate g hL p (v - a • u) ?_)⟩
  intro w
  rw [map_sub,map_smul,smul_eq_mul,actualMetric_symmetry g hL p w v,
    actualMetric_symmetry g hL p w u,sub_eq_zero]
  exact he w

end EMClassification
#print axioms EMClassification.actual_negative_to_right
#print axioms EMClassification.actual_corner_covectors
#print axioms EMClassification.actual_corner_positive
