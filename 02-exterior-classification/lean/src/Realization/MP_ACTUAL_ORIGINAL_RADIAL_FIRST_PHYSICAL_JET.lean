import TOD2_MP_TRUE_CAUSAL_COMPACT_SPEED_R5

/-! The actual radius, with the unmodified original physical Cartesian coordinates. -/
namespace EMClassification
open Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem mp_actual_original_radius_has_same_radial_HasDerivAt
    (γ:ℝ→Spatial) (t:ℝ) (v c:Spatial)
    (dγ:HasDerivAt γ v t) (away:γ t≠c) :
    let r := mpActualAmbientRadius c (γ t)
    HasDerivAt (fun u=>mpActualAmbientRadius c (γ u)) (spatialDot (γ t-c) v/r) t := by
  intro r
  have q := norm_MP_actual_ambient_radius_smooth_away c (γ t) away
  have dr : HasFDerivAt (mpActualAmbientRadius c) (fderiv ℝ (mpActualAmbientRadius c) (γ t)) (γ t) :=
    (q.1.differentiableAt (by simp)).hasFDerivAt
  let L := ContinuousLinearMap.toSpanSingleton ℝ v
  have lin : HasDerivAt (fun s:ℝ=>γ t+s • v) v 0 := by
    have h := (L.hasFDerivAt (x:=(0:ℝ))).const_add (γ t)
    simpa only [L,ContinuousLinearMap.toSpanSingleton_apply,one_smul] using h.hasDerivAt
  have dr₀ : HasFDerivAt (mpActualAmbientRadius c) (fderiv ℝ (mpActualAmbientRadius c) (γ t)) (γ t+(0:ℝ) • v) := by simpa using dr
  have native := dr₀.comp_hasDerivAt 0 lin
  have word := native.unique (norm_MP_ambient_radius_scalar_line_derivative c (γ t) v away)
  exact word ▸ dr.comp_hasDerivAt t dγ

end
end EMClassification
#print axioms EMClassification.mp_actual_original_radius_has_same_radial_HasDerivAt
