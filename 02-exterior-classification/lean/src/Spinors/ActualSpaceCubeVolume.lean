import integration_tod3.SpinActualCubeMeasure
import PHYSICAL_GEOMETRY
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! The actual SpaceModel volume is the same product Lebesgue
measure used by the explicit cube Poincaré and Rellich proofs.
The equivalence reads the original coordinates 0,1,2 in order. -/
namespace EMClassification.Tod3.SpinCompactness
open MeasureTheory Set
noncomputable section

def actualSpaceCubeEquiv : SpaceModel ≃ᵐ CubePoint :=
  (MeasurableEquiv.toLp 2 (Fin 3→ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3=>ℝ) (2:Fin 3)).trans
      (((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.piFinTwo (fun _ : Fin 2=>ℝ))).trans
        (MeasurableEquiv.prodComm : ℝ×(ℝ×ℝ) ≃ᵐ (ℝ×ℝ)×ℝ)))

theorem actual_spaceCubeEquiv_read (x : SpaceModel) :
    actualSpaceCubeEquiv x=((x 0,x 1),x 2) := by
  rfl

def actualSpaceCubeLinear : SpaceModel ≃ₗ[ℝ] CubePoint where
  toFun x := ((x 0,x 1),x 2)
  invFun y := WithLp.toLp 2 ![y.1.1,y.1.2,y.2]
  left_inv x := by
    ext i
    fin_cases i <;> rfl
  right_inv y := by
    rcases y with ⟨⟨a,b⟩,c⟩
    rfl
  map_add' x y := by rfl
  map_smul' a x := by rfl

def actualSpaceCubeCL : SpaceModel ≃L[ℝ] CubePoint :=
  actualSpaceCubeLinear.toContinuousLinearEquiv

theorem actual_spaceCubeEquiv_sameCL (x : SpaceModel) :
    actualSpaceCubeEquiv x=actualSpaceCubeCL x :=
  actual_spaceCubeEquiv_read x

theorem actual_spaceCube_linear_axes (x : SpaceModel) :
    ((actualSpaceCubeCL x).1.1=x 0)∧((actualSpaceCubeCL x).1.2=x 1)∧
      ((actualSpaceCubeCL x).2=x 2) := ⟨rfl,rfl,rfl⟩

theorem actual_spaceCubeEquiv_preserves_volume :
    MeasurePreserving actualSpaceCubeEquiv (volume : Measure SpaceModel) cubeLebesgue := by
  have A := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have B := volume_preserving_piFinSuccAbove (fun _ : Fin 3=>ℝ) (2:Fin 3)
  have C := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (volume_preserving_piFinTwo (fun _ : Fin 2=>ℝ))
  have D : MeasurePreserving (Prod.swap : ℝ×(ℝ×ℝ)→CubePoint)
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) cubeLebesgue :=
    Measure.measurePreserving_swap
  exact (D.comp C).comp (B.comp A)

theorem actual_spaceCubeCL_preserves_volume :
    MeasurePreserving actualSpaceCubeCL (volume : Measure SpaceModel) cubeLebesgue := by
  have e : (actualSpaceCubeEquiv : SpaceModel→CubePoint)=actualSpaceCubeCL := funext actual_spaceCubeEquiv_sameCL
  rw [←e]
  exact actual_spaceCubeEquiv_preserves_volume

theorem actual_spaceCubeEquiv_preserves_cube_restrict (C : Set CubePoint) (hC : MeasurableSet C) :
    MeasurePreserving actualSpaceCubeEquiv
      ((volume : Measure SpaceModel).restrict (actualSpaceCubeEquiv ⁻¹' C))
      (cubeLebesgue.restrict C) := by
  have mp := actual_spaceCubeEquiv_preserves_volume
  refine ⟨mp.measurable,?_⟩
  ext s hs
  rw [Measure.map_apply mp.measurable hs,
    Measure.restrict_apply (mp.measurable hs),Measure.restrict_apply hs,←Set.preimage_inter,
    ←mp.map_eq,Measure.map_apply mp.measurable (hs.inter hC)]

#print axioms actual_spaceCubeEquiv_read
#print axioms actual_spaceCubeEquiv_preserves_volume
#print axioms actual_spaceCubeCL_preserves_volume
#print axioms actual_spaceCubeEquiv_preserves_cube_restrict
end
end EMClassification.Tod3.SpinCompactness

