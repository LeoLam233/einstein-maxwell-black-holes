import TOD2_WEDGE_PHYSICAL_HESSIAN

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- Actual tangent representation of a vector annihilated by the
written conormal. This lets a true continued Hessian law on the lip
supply genuine total geodesicity rather than an abstract equation. -/
theorem horizon_corner_physical_conormal_zero_reads_exact_tangent
    (L : (ℝ × SpaceModel) ≃L[ℝ] SpaceTimeModel)
    (b : SpaceModel → ℝ) (x : SpaceModel) (v : SpaceTimeModel)
    (hb : DifferentiableAt ℝ b x) (h : normWedgeConormal L b x v = 0) :
    fderiv ℝ (normWedgeGraph L b) x (L.symm v).2 = v := by
  have hVal : (L.symm v).1 = fderiv ℝ b x (L.symm v).2 := sub_eq_zero.mp h
  rw [norm_wedge_real_graph_tangent L b x (L.symm v).2 hb]
  change L (fderiv ℝ b x (L.symm v).2,(L.symm v).2) = v
  rw [←hVal,Prod.eta,L.apply_symm_apply]

end
end EMClassification
#print axioms EMClassification.horizon_corner_physical_conormal_zero_reads_exact_tangent
