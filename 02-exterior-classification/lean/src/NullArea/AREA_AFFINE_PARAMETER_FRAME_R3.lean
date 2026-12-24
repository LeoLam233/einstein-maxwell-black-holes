import NULL_AREA_BASE_COORDINATE_SPLIT_R4

open Set Filter Function MeasureTheory
namespace EMClassification
noncomputable section

/-- Affine ray time is the first of the three Euclidean parameter
coordinates; the other two are the original sphere chart coordinates. -/
def rayParameterFrame : (ℝ × LabelPlane) ≃L[ℝ] SpaceModel := by
  let L : (ℝ × LabelPlane) ≃ₗ[ℝ] SpaceModel :=
    { toFun := fun b => WithLp.toLp 2 (Fin.cons b.1 (fun i => b.2 i))
      invFun := fun x => (x 0,WithLp.toLp 2 (fun i : Fin 2 => x i.succ))
      left_inv := by
        intro b
        refine Prod.ext rfl ?_
        ext i
        rfl
      right_inv := by
        intro x
        ext i
        exact Fin.cases rfl (fun _ => rfl) i
      map_add' := by
        intro a b
        ext i
        exact Fin.cases rfl (fun _ => rfl) i
      map_smul' := by
        intro r b
        ext i
        exact Fin.cases rfl (fun _ => rfl) i }
  exact L.toContinuousLinearEquiv

theorem rayParameterFrame_symm_apply (z : SpaceModel) :
    rayParameterFrame.symm z = (z 0,WithLp.toLp 2 (fun i : Fin 2 => z i.succ)) := rfl

theorem rayParameterFrame_symm_measurePreserving :
    MeasurePreserving (rayParameterFrame.symm : SpaceModel → ℝ × LabelPlane) := by
  have hswap : MeasurePreserving (MeasurableEquiv.prodComm : (LabelPlane × ℝ) ≃ᵐ (ℝ × LabelPlane)) :=
    Measure.measurePreserving_swap
  have h := (nullAreaBaseSplit_preserving 0).trans hswap
  convert h using 1
  funext z
  rw [rayParameterFrame_symm_apply]
  rfl

end
end EMClassification
#print axioms EMClassification.rayParameterFrame_symm_measurePreserving
