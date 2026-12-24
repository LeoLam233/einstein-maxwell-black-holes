import GEODESIC_ACTUAL_IMMERSION_KOSZUL_R6
import TOD6_HORIZON_ACTUAL_CORNER_SAME_EXTENDED_GRAPH_TG_AT_LIP_R4
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section

/-- Differentiate a genuinely written tangent field along the same
corner path inside a totally geodesic lip. The ambient connection has
zero component in its actual defining conormal. The tangent-field
identity is required only on that path, not on an ambient neighborhood. -/
theorem other_end_actual_corner_curve_tangent_field_connection_for_any_written_lip
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Cov2) (j : E → SpaceTimeModel) (W : SpaceTimeModel → SpaceTimeModel)
    (c A : ℝ → E) (t : ℝ) (u a' : E)
    (hc : HasDerivAt c u t) (hA : HasDerivAt A a' t)
    (hj : DifferentiableAt ℝ j (c t))
    (hJ : DifferentiableAt ℝ (fderiv ℝ j) (c t))
    (hW : DifferentiableAt ℝ W (j (c t)))
    (hTang : (fun s => W (j (c s))) =ᶠ[𝓝 t] (fun s => fderiv ℝ j (c s) (A s)))
    (ν : SpaceTimeModel →L[ℝ] ℝ)
    (hν : ∀ w : E, ν (fderiv ℝ j (c t) w) = 0)
    (hTG : ν (immersionSecond g j (c t) u (A t)) = 0) :
    ν (fderiv ℝ W (j (c t)) (fderiv ℝ j (c t) u) +
      chartGamma g (j (c t)) (fderiv ℝ j (c t) u) (W (j (c t)))) = 0 := by
  have hRaw := hW.hasFDerivAt.comp_hasDerivAt t (hj.hasFDerivAt.comp_hasDerivAt t hc)
  have hVec := (hJ.hasFDerivAt.comp_hasDerivAt t hc).clm_apply hA
  have hRead := hRaw.unique (hVec.congr_of_eventuallyEq hTang)
  have h0 : W (j (c t)) = fderiv ℝ j (c t) (A t) := hTang.eq_of_nhds
  change fderiv ℝ W (j (c t)) (fderiv ℝ j (c t) u) =
    fderiv ℝ (fderiv ℝ j) (c t) u (A t) + fderiv ℝ j (c t) a' at hRead
  rw [hRead,h0,add_right_comm,←immersionSecond_apply,map_add,hTG,hν,add_zero]

end
end EMClassification
#print axioms EMClassification.other_end_actual_corner_curve_tangent_field_connection_for_any_written_lip
