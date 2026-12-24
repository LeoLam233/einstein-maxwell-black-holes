import HORIZON_GRAPH_ELLIPTIC_SLOT
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

/-- A continuous positive horizontal quadratic form on the true
compact graph core has one uniform ellipticity constant. This
is the compactness step after the timelike-annihilator argument. -/
theorem horizon_graph_uniform_positive_on_compact {X E : Type*}
    [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A : Set X} (hA : IsCompact A) (Q : X × E → ℝ)
    (hQ : ContinuousOn Q (A ×ˢ Metric.sphere (0:E) 1))
    (hPos : ∀ x ∈ A, ∀ u : E, ‖u‖ = 1 → 0 < Q (x,u))
    (hScale : ∀ x ∈ A, ∀ r : ℝ, ∀ u : E, Q (x,r • u) = r^2 * Q (x,u)) :
    ∃ c > (0:ℝ), ∀ x ∈ A, ∀ u : E, c * ‖u‖^2 ≤ Q (x,u) := by
  let K := A ×ˢ Metric.sphere (0:E) 1
  have hK := hA.prod (isCompact_sphere (0:E) 1)
  by_cases hne : K.Nonempty
  · obtain ⟨p,hp,hMin⟩ := hK.exists_isMinOn hne hQ
    have hpN : ‖p.2‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using hp.2
    refine ⟨Q p,hPos p.1 hp.1 p.2 hpN,?_⟩
    intro x hx u
    by_cases h0 : u = 0
    · have hz := hScale x hx 0 u
      rw [zero_smul,zero_pow (n:=2) (by decide),zero_mul] at hz
      rw [h0,norm_zero,zero_pow (n:=2) (by decide),mul_zero,hz]
    · let z := ‖u‖⁻¹ • u
      have hu : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr h0
      have hz : ‖z‖ = 1 := by
        change ‖‖u‖⁻¹ • u‖ = 1
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),inv_mul_cancel₀ hu]
      have hxz : (x,z) ∈ K := ⟨hx,Metric.mem_sphere.mpr (by rw [dist_zero_right,hz])⟩
      have h := hMin hxz
      have hs : ‖u‖ • z = u := by rw [show z = _ from rfl,smul_smul,mul_inv_cancel₀ hu,one_smul]
      have hh := hScale x hx ‖u‖ z
      rw [hs] at hh
      rw [hh,mul_comm (Q p)]
      exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
  · refine ⟨1,zero_lt_one,?_⟩
    intro x hx u
    by_cases h0 : u = 0
    · have hz := hScale x hx 0 u
      rw [zero_smul,zero_pow (n:=2) (by decide),zero_mul] at hz
      rw [h0,norm_zero,zero_pow (n:=2) (by decide),mul_zero,hz]
    · exfalso
      have hu : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr h0
      have hz : ‖‖u‖⁻¹ • u‖ = 1 := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),inv_mul_cancel₀ hu]
      exact hne ⟨(x,‖u‖⁻¹ • u),hx,Metric.mem_sphere.mpr (by rw [dist_zero_right,hz])⟩

end
end EMClassification
#print axioms EMClassification.horizon_graph_uniform_positive_on_compact
