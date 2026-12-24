import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TOD6_HORIZON_GENERATOR_ACTUAL_COMPACT_COMMON_LAUNCH_RADIUS_R2

open Set Filter Metric
open scoped Topology
namespace EMClassification

/-- Uniform inward sign in a physical graph chart. Only the signed
defining function of the actual tube is differentiated. The compact
parameters may include both the limiting normalized frame and the
closed disk parameter. -/
theorem horizon_generator_compact_inward_ray_sign
    {P : Type*} [TopologicalSpace P] [CompactSpace P]
    (f d : ℝ × P → ℝ)
    (h0 : ∀ p, f (0,p) = 0)
    (hNeg : ∀ p, d (0,p) < 0)
    (hCont : ∀ p, ContinuousAt d (0,p))
    (R : ℝ) (hR : 0 < R)
    (hd : ∀ p r, |r| < R → HasDerivAt (fun t => f (t,p)) (d (r,p)) r) :
    ∃ ε > (0:ℝ), ∀ p r, 0 < r → r < ε → f (r,p) < 0 := by
  let U : Set (ℝ × P) := {q | d q < 0}
  have hU (p : P) : ((0:ℝ),p) ∈ interior U := by
    rw [mem_interior_iff_mem_nhds]
    exact (hCont p).preimage_mem_nhds (Iio_mem_nhds (hNeg p))
  obtain ⟨ρ,hρ,hρU⟩ :=
    horizon_generator_compact_frame_common_open_radius (interior U) isOpen_interior hU
  refine ⟨min R ρ,lt_min hR hρ,?_⟩
  intro p r hr hε
  have hRr : r < R := hε.trans_le (min_le_left ..)
  have hρr : r < ρ := hε.trans_le (min_le_right ..)
  have hDeriv (t : ℝ) (ht : t ∈ Icc 0 r) :
      HasDerivAt (fun u => f (u,p)) (d (t,p)) t :=
    hd p t (by rw [abs_of_nonneg ht.1]; exact ht.2.trans_lt hRr)
  have hc : ContinuousOn (fun t => f (t,p)) (Icc 0 r) :=
    fun t ht => (hDeriv t ht).continuousAt.continuousWithinAt
  have hDiff : DifferentiableOn ℝ (fun t => f (t,p)) (Ioo 0 r) :=
    fun t ht => (hDeriv t ⟨ht.1.le,ht.2.le⟩).differentiableAt.differentiableWithinAt
  obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope (fun t => f (t,p)) hr hc hDiff
  have hn : d (t,p) < 0 :=
    show (t,p) ∈ U from interior_subset (hρU t (by rw [Real.norm_eq_abs,abs_of_pos ht.1]; exact ht.2.trans hρr) p)
  rw [(hDeriv t ⟨ht.1.le,ht.2.le⟩).deriv, h0 p,sub_zero,sub_zero] at he
  exact (div_neg_iff.mp (he ▸ hn)).resolve_left (fun h => not_lt_of_ge hr.le h.2) |>.1

end EMClassification
#print axioms EMClassification.horizon_generator_compact_inward_ray_sign
