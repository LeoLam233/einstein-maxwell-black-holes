import GEODESIC_FIELD_R3
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace EMClassification

/-- Actual coordinate state of the same affinely reparametrized geodesic.
Keep the base point and scale the physical velocity. -/
noncomputable def geodesicStateScale (σ : ℝ) : GeodesicState →L[ℝ] GeodesicState :=
  (ContinuousLinearMap.fst ℝ SpaceTimeModel SpaceTimeModel).prod
    (σ • ContinuousLinearMap.snd ℝ SpaceTimeModel SpaceTimeModel)

theorem geodesicStateScale_apply (σ : ℝ) (z : GeodesicState) :
    geodesicStateScale σ z = (z.1,σ • z.2) := rfl

/-- The spatial acceleration rescales quadratically, and the first
component rescales linearly, exactly as required for the same IVP. -/
theorem geodesicField_stateScale (g : Cov2) (σ : ℝ) (z : GeodesicState) :
    geodesicField g (geodesicStateScale σ z) =
      geodesicStateScale σ (σ • geodesicField g z) := by
  rcases z with ⟨p,v⟩
  rw [geodesicStateScale_apply,geodesicStateScale_apply]
  apply Prod.ext
  · rfl
  · rw [geodesicField_rescale_second, pow_two]
    exact (mul_smul σ σ (geodesicField g (p,v)).2)

/-- Exact affine-time reparametrization. It uses only values on the original
geodesic and makes no assumption of geodesic completeness. -/
theorem trueGeodesicArc_scale (g : Cov2) (O : Set SpaceTimeModel)
    (z : ℝ → GeodesicState) (I J : Set ℝ) (σ : ℝ)
    (hz : TrueGeodesicArc g O z I)
    (hJ : Set.MapsTo (fun t : ℝ => σ*t) J I) :
    TrueGeodesicArc g O (fun t => geodesicStateScale σ (z (σ*t))) J := by
  intro t ht
  obtain ⟨hpoint,hv⟩ := hz (σ*t) (hJ ht)
  have ht' : HasDerivAt (fun r : ℝ => σ*r) σ t := by
    simpa only [id_eq,mul_one] using (hasDerivAt_id t).const_mul σ
  have htime : HasDerivAt (fun r : ℝ => z (σ*r))
      (σ • geodesicField g (z (σ*t))) t :=
    hv.scomp t ht'
  have hstate := (geodesicStateScale σ).hasFDerivAt.comp_hasDerivAt t htime
  refine ⟨hpoint,?_⟩
  exact (geodesicField_stateScale g σ (z (σ*t))).symm ▸ hstate

end EMClassification

#print axioms EMClassification.geodesicField_stateScale
#print axioms EMClassification.trueGeodesicArc_scale
