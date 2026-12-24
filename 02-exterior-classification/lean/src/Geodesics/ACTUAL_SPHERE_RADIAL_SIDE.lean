import GEODESIC_ACTUAL_CORNER_COVECTORS
import DOC_ACTUAL_FAR_SPHERE_LIFTS_R2
import Mathlib.Analysis.InnerProductSpace.Calculus

open Set Filter Function
open scoped Topology
namespace EMClassification

theorem actual_incoming_deriv {u : ℝ → SpaceModel} {v : SpaceModel} {R : ℝ}
    (a : ActualEndUnitSphere) (hR : 0 < R) (h0 : u 0 = R • a.val) (hd : HasDerivAt u v 0)
    (h : ∀ᶠ t in 𝓝 (0:ℝ), t ∈ Ioo (0:ℝ) 1 → ‖u t‖ ≤ R) :
    inner ℝ a.val v ≤ 0 := by
  by_contra! hp
  have hf := hd.norm_sq.const_sub (R^2)
  have hz : R^2 - ‖u 0‖^2 = 0 := by
    rw [h0,norm_smul,Real.norm_eq_abs,abs_of_pos hR,norm_eq_of_mem_sphere a,mul_one,sub_self]
  have hd' : -(2 * inner ℝ (u 0) v) < 0 := by
    rw [h0,real_inner_smul_left]
    exact neg_neg_of_pos (by positivity)
  have hn := actual_negative_to_right hf hz hd'
  have ho : Ioo (0:ℝ) 1 ∈ 𝓝[>] (0:ℝ) := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨t,ht,ht',hh⟩ := (hn.and ((eventually_nhdsWithin_of_eventually_nhds h).and
    (eventually_mem_set.mpr ho))).exists
  exact (not_lt_of_ge (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (ht' hh) 2))) ht

theorem actual_outgoing_deriv {u : ℝ → SpaceModel} {v : SpaceModel} {R : ℝ}
    (a : ActualEndUnitSphere) (hR : 0 < R) (h1 : u 1 = R • a.val) (hd : HasDerivAt u v 1)
    (h : ∀ᶠ t in 𝓝 (1:ℝ), t ∈ Ioo (0:ℝ) 1 → ‖u t‖ ≤ R) :
    0 ≤ inner ℝ a.val v := by
  let f := fun t : ℝ => 1-t
  have hf : HasDerivAt f (-1:ℝ) 0 := (hasDerivAt_id' (0:ℝ)).const_sub 1
  have hf0 : f 0 = 1 := sub_zero _
  have hf' : Tendsto f (𝓝 0) (𝓝 1) := hf0 ▸ hf.continuousAt
  have hd' : HasDerivAt u v (f 0) := by rw [hf0];exact hd
  have he : ∀ᶠ t in 𝓝 (0:ℝ), t ∈ Ioo (0:ℝ) 1 → ‖(u ∘ f) t‖ ≤ R := by
    filter_upwards [hf'.eventually h] with t ht
    exact fun h' => ht ⟨sub_pos.mpr h'.2,sub_lt_self 1 h'.1⟩
  have hm := actual_incoming_deriv a hR ((congrArg u hf0).trans h1) (hd'.scomp (0:ℝ) hf) he
  rw [neg_one_smul,inner_neg_right] at hm
  exact neg_nonpos.mp hm

theorem actual_sphere_covector (a : ActualEndUnitSphere) (G : SpaceModel →L[ℝ] ℝ)
    (h : ∀ w, inner ℝ a.val w = 0 → G w = 0) (v : SpaceModel) :
    G v = inner ℝ a.val v * G a.val := by
  have ha : inner ℝ a.val a.val = 1 := by
    rw [real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere a,one_pow]
  have he := h (v - inner ℝ a.val v • a.val) (by
    rw [inner_sub_right,real_inner_smul_right,ha,mul_one,sub_self])
  rw [map_sub,map_smul,smul_eq_mul] at he
  exact sub_eq_zero.mp he

end EMClassification
#print axioms EMClassification.actual_incoming_deriv
#print axioms EMClassification.actual_outgoing_deriv
#print axioms EMClassification.actual_sphere_covector
