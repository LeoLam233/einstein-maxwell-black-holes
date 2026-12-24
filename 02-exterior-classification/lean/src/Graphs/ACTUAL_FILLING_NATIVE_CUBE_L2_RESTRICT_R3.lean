import TOD4_GRAPH_ACTUAL_FILLING_L2_EXTENSION_OPERATORS_R2
import integration_tod3.SpinActualSpaceCubeVolume

/-! Restricted product-cube data read into the actual compact
native chart by a bounded linear map, with the same Lebesgue
measure equality and unchanged a.e. native representative. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open EMClassification.Tod3.SpinCompactness
open scoped Topology ENNReal
noncomputable section

theorem actualFilling_native_L2_read_from_same_cube
    (R : Set CubePoint) (RM : MeasurableSet R) (T : Set SpaceModel)
    (sub : T⊆actualSpaceCubeEquiv ⁻¹' R) :
    ∃ J : Lp ℝ 2 (cubeLebesgue.restrict R)→L[ℝ] Lp ℝ 2 ((volume : Measure SpaceModel).restrict T),
      ∀ w,(J w : SpaceModel→ℝ)=ᵐ[(volume : Measure SpaceModel).restrict T]
        fun y=>w (actualSpaceCubeCL y) := by
  let μ := (volume : Measure SpaceModel).restrict T
  let μ' := (volume : Measure SpaceModel).restrict (actualSpaceCubeEquiv ⁻¹' R)
  let ν := cubeLebesgue.restrict R
  have dom : μ≤μ' := Measure.restrict_mono sub le_rfl
  have dom' : μ≤(1 : ℝ≥0∞) • μ' := by simpa only [one_smul] using dom
  let Q := actual_spaceCubeEquiv_preserves_cube_restrict R RM
  let L := actualFillingL2ComposePreserving μ' ν actualSpaceCubeEquiv Q
  let B : Lp ℝ 2 μ'→L[ℝ] Lp ℝ 2 μ := Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top dom'
  refine ⟨B.comp L,?_⟩
  intro w
  have c := actualFilling_L2_compose_reads_exactly μ' ν actualSpaceCubeEquiv Q w
  have b := Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top dom' (L w)
  have a : (L w : SpaceModel→ℝ)=ᵐ[μ] fun y=>w (actualSpaceCubeCL y) := by
    have t := c.filter_mono (Measure.absolutelyContinuous_of_le dom).ae_le
    filter_upwards [t] with y h
    change L w y=w (actualSpaceCubeEquiv y) at h
    rwa [actual_spaceCubeEquiv_sameCL] at h
  exact b.trans a

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_L2_read_from_same_cube