import integration_tod3.SpinActualSpaceCubeVolume
import integration_tod3.SpinActualFiniteCoreSmoothParallel

/-! The strong limits proved in the explicit product cube measure
are the strong limits on the identical Cartesian chart window.
No cutoff remains in the actual same sequence used downstream. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4 SpinCompactness SpinWeak TopologicalSpace
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000

theorem actual_strong_real_cube_limits_return_to_true_Cartesian_window
    (O : Opens CubePoint) (u : ℕ→SpaceModel→ℝ) (q : CubePoint→ℝ)
    (I : ∀ n,IntegrableOn (fun y=>(u n (actualSpaceCubeCL.symm y)-q y)^2) O cubeLebesgue)
    (S : Tendsto (fun n=>∫ y in O,(u n (actualSpaceCubeCL.symm y)-q y)^2 ∂cubeLebesgue) atTop (𝓝 0)) :
    let W := actualSpaceCubeCL ⁻¹' (O : Set CubePoint)
    (∀ n,IntegrableOn (fun y=>(u n y-q (actualSpaceCubeCL y))^2) W volume) ∧
    Tendsto (fun n=>∫ y in W,(u n y-q (actualSpaceCubeCL y))^2) atTop (𝓝 0) := by
  intro W
  let E := actualSpaceCubeEquiv
  let μ := (volume : Measure SpaceModel).restrict W
  let ν := cubeLebesgue.restrict O
  let f := fun n y=>(u n (actualSpaceCubeCL.symm y)-q y)^2
  have eqE : (E : SpaceModel→CubePoint)=actualSpaceCubeCL := funext actual_spaceCubeEquiv_sameCL
  have eqW : W=E ⁻¹' (O : Set CubePoint) := by
    change actualSpaceCubeCL ⁻¹' (O : Set CubePoint)=E ⁻¹' (O : Set CubePoint)
    rw [eqE]
  have M : MeasurePreserving E μ ν := by
    change MeasurePreserving E ((volume : Measure SpaceModel).restrict W) ν
    rw [eqW]
    exact actual_spaceCubeEquiv_preserves_cube_restrict (O : Set CubePoint) O.isOpen.measurableSet
  have R (n : ℕ) : (f n ∘ E)=(fun y=>(u n y-q (actualSpaceCubeCL y))^2) := by
    rw [eqE]
    funext y
    change (u n (actualSpaceCubeCL.symm (actualSpaceCubeCL y))-q (actualSpaceCubeCL y))^2=_
    rw [actualSpaceCubeCL.symm_apply_apply]
  have In (n : ℕ) : Integrable (f n) ν := I n
  refine ⟨?_,?_⟩
  · intro n
    have J : Integrable (f n) (Measure.map E μ) := M.map_eq.symm ▸ In n
    rw [←R]
    exact (integrable_map_measure J.aestronglyMeasurable M.measurable.aemeasurable).mp J
  · have V (n : ℕ) : (∫ y,(u n y-q (actualSpaceCubeCL y))^2 ∂μ)=∫ y,f n y ∂ν := by
      rw [←R,←M.map_eq]
      exact (integral_map M.measurable.aemeasurable
        (show AEStronglyMeasurable (f n) (Measure.map E μ) from
          M.map_eq.symm ▸ (In n).aestronglyMeasurable)).symm
    exact S.congr' (Eventually.of_forall fun n=>(V n).symm)

#print axioms actual_strong_real_cube_limits_return_to_true_Cartesian_window
end
end EMClassification.Tod3.SpinClifford
