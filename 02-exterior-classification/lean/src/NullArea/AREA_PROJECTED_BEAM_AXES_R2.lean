import NULL_AREA_AFFINE_PARAMETER_FRAME_R3
import NULL_AREA_RESTRICTED_LABEL_JET_R3

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) :=
  ⟨finrank_euclideanSpace_fin⟩

theorem rayParameterFrame_time_axis :
    rayParameterFrame.symm ((EuclideanSpace.basisFun (Fin 3) ℝ) 0) = (1,0) := by
  rw [rayParameterFrame_symm_apply,EuclideanSpace.basisFun_apply]
  refine Prod.ext ?_ ?_
  · rfl
  · ext i
    fin_cases i <;> rfl

theorem rayParameterFrame_label_axis (j : Fin 2) :
    rayParameterFrame.symm ((EuclideanSpace.basisFun (Fin 3) ℝ) j.succ) = (0,labelAxis j) := by
  rw [rayParameterFrame_symm_apply,EuclideanSpace.basisFun_apply]
  refine Prod.ext ?_ ?_
  · fin_cases j <;> rfl
  · ext i
    fin_cases j <;> fin_cases i <;> rfl

/-- The columns in the projected determinant are exactly the past
affine tangent and the two genuine sphere-label variations. -/
theorem nullArea_restrictedBeam_columns (F : ℝ × SpaceModel → GeodesicState)
    (a : ActualEndUnitSphere) {b : ℝ × LabelPlane}
    (hb : b.2 ∈ (extChartAt LabelPlaneModel a).target)
    (hF : DifferentiableAt ℝ F (b.1,writtenSphereLabel a b.2))
    (ht : HasDerivAt (fun t => (F (t,writtenSphereLabel a b.2)).1)
      (-(F (b.1,writtenSphereLabel a b.2)).2) b.1) :
    let Q := EuclideanSpace.basisFun (Fin 3) ℝ
    let V := fun i => fderiv ℝ (restrictedLabelBeam F a) b (rayParameterFrame.symm (Q i))
    V 0 = -(F (b.1,writtenSphereLabel a b.2)).2 ∧
      ∀ i : Fin 2, V i.succ = (fderiv ℝ F (b.1,writtenSphereLabel a b.2)
        (0,fderiv ℝ (writtenSphereLabel a) b.2 (labelAxis i))).1 := by
  dsimp only
  constructor
  · rw [rayParameterFrame_time_axis,restrictedLabelBeam_time_fderiv F a hb hF ht]
  · intro i
    rw [rayParameterFrame_label_axis,restrictedLabelBeam_fderiv F a hb hF]

end
end EMClassification
#print axioms EMClassification.rayParameterFrame_time_axis
#print axioms EMClassification.rayParameterFrame_label_axis
#print axioms EMClassification.nullArea_restrictedBeam_columns
