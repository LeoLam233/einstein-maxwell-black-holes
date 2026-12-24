import GEODESIC_ACTUAL_AFFINE_TIME_SCALE

open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section

/-- Restrict and affinely reparameterize the same written physical
geodesic, retaining its oriented velocity. -/
theorem trueGeodesicArc_affine_segment
    (G : Cov2) (O : Set SpaceTimeModel) (q : ℝ → GeodesicState)
    (I J : Set ℝ) (a σ : ℝ) (h : TrueGeodesicArc G O q I)
    (hMap : MapsTo (fun t : ℝ => a+σ*t) J I) :
    TrueGeodesicArc G O (fun t => geodesicStateScale σ (q (a+σ*t))) J := by
  let K := (fun t : ℝ => a+t) ⁻¹' I
  have h' : TrueGeodesicArc G O (fun t => q (a+t)) K := by
    intro t ht
    obtain ⟨hp,hv⟩ := h (a+t) ht
    refine ⟨hp,?_⟩
    have ha : HasDerivAt (fun r : ℝ => a+r) 1 t := (hasDerivAt_id t).const_add a
    have htime : HasDerivAt (fun r : ℝ => q (a+r))
        ((1:ℝ) • geodesicField G (q (a+t))) t := hv.scomp t ha
    simpa only [one_smul] using htime
  exact trueGeodesicArc_scale G O _ K J σ h' hMap

theorem actual_true_radial_final_segment_map
    {r R a : ℝ} (ha : a ∈ Icc (-R) R) (hr : r ∈ Icc (-R) R) (har : a < r) :
    MapsTo (fun t : ℝ => a+(r-a)*t) (Icc 0 1) (Icc (-R) R) := by
  intro t ht
  have h₁ := mul_nonneg (sub_nonneg.mpr har.le) ht.1
  have h₂ := mul_le_mul_of_nonneg_left ht.2 (sub_nonneg.mpr har.le)
  simp only [mul_one] at h₂
  exact ⟨by linarith [ha.1],by linarith [hr.2]⟩

end
end EMClassification
#print axioms EMClassification.trueGeodesicArc_affine_segment
#print axioms EMClassification.actual_true_radial_final_segment_map