import NULL_AREA_TRUE_LABEL_ENDPOINT_R2
import NULL_AREA_SPHERE_TRUE_DENSITY_R2

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- Restriction of a genuine written beam to its two independent
spherical label coordinates. This identifies the analytic derivative
columns used in the three-dimensional projected Jacobian. -/
def restrictedLabelBeam (F : ℝ × SpaceModel → GeodesicState)
    (a : ActualEndUnitSphere) (b : ℝ × LabelPlane) : SpaceTimeModel :=
  (F (b.1,writtenSphereLabel a b.2)).1

theorem restrictedLabelBeam_fderiv (F : ℝ × SpaceModel → GeodesicState)
    (a : ActualEndUnitSphere) {b : ℝ × LabelPlane}
    (hb : b.2 ∈ (extChartAt LabelPlaneModel a).target)
    (hF : DifferentiableAt ℝ F (b.1,writtenSphereLabel a b.2))
    (w : ℝ × LabelPlane) :
    fderiv ℝ (restrictedLabelBeam F a) b w =
      (fderiv ℝ F (b.1,writtenSphereLabel a b.2)
        (w.1,fderiv ℝ (writtenSphereLabel a) b.2 w.2)).1 := by
  let J : ℝ × LabelPlane → ℝ × SpaceModel := fun c => (c.1,writtenSphereLabel a c.2)
  have hlabel := ((writtenSphereLabel_smooth a hb).differentiableAt (by decide)).hasFDerivAt
  have hJ := (hasFDerivAt_fst (p:=b)).prodMk
    (hlabel.comp b (hasFDerivAt_snd (p:=b)))
  have h := (hF.hasFDerivAt.comp b hJ).fst
  change fderiv ℝ (Prod.fst ∘ F ∘ J) b w = _
  have h' : HasFDerivAt (Prod.fst ∘ F ∘ J) _ b := h
  rw [h'.fderiv]
  rfl

theorem restrictedLabelBeam_time_fderiv (F : ℝ × SpaceModel → GeodesicState)
    (a : ActualEndUnitSphere) {b : ℝ × LabelPlane}
    (hb : b.2 ∈ (extChartAt LabelPlaneModel a).target)
    (hF : DifferentiableAt ℝ F (b.1,writtenSphereLabel a b.2))
    (ht : HasDerivAt (fun t => (F (t,writtenSphereLabel a b.2)).1)
      (-(F (b.1,writtenSphereLabel a b.2)).2) b.1) :
    fderiv ℝ (restrictedLabelBeam F a) b (1,0) =
      -(F (b.1,writtenSphereLabel a b.2)).2 := by
  rw [restrictedLabelBeam_fderiv F a hb hF,map_zero]
  have hJ : HasDerivAt (fun t : ℝ => (t,writtenSphereLabel a b.2)) (1,0) b.1 :=
    (hasDerivAt_id' b.1).prodMk (hasDerivAt_const b.1 _)
  have hh := hF.hasFDerivAt.fst.comp_hasDerivAt b.1 hJ
  exact hh.unique ht

end
end EMClassification
#print axioms EMClassification.restrictedLabelBeam_fderiv
#print axioms EMClassification.restrictedLabelBeam_time_fderiv
