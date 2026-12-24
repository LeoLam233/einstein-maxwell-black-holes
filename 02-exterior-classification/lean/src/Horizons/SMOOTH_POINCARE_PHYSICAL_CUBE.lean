import integration_tod3.SpinActualSpaceCubeVolume
import integration_tod3.SpinActualCubePoincare

open Set Filter Function MeasureTheory
open scoped Topology BigOperators
namespace EMClassification
open Tod3.SpinCompactness
noncomputable section

def horizonCubeAxis (i : Fin 3) : SpaceModel :=
  actualSpaceCubeCL.symm (![ ((1,0),0), ((0,1),0), ((0,0),1) ] i)

theorem horizon_smooth_poincare_same_physical_cube
    (a c e h : ℝ) (hh : 0 < h) (u : SpaceModel → ℝ) (hu : ContDiff ℝ 1 u) :
    let Q := cubeCell a c e h
    let μ := (volume : Measure SpaceModel).restrict (actualSpaceCubeEquiv ⁻¹' Q)
    let m := h⁻¹^3 * (∫ x, u x ∂μ)
    (∫ x, (u x-m)^2 ∂μ) ≤ (3/2)*h^2*
      (∑ i : Fin 3, ∫ x, ((fderiv ℝ u x) (horizonCubeAxis i))^2 ∂μ) := by
  let Q := cubeCell a c e h
  let μ := (volume : Measure SpaceModel).restrict (actualSpaceCubeEquiv ⁻¹' Q)
  let ν := cubeLebesgue.restrict Q
  let L := actualSpaceCubeCL.symm
  let F := fun x y z => u (L ((x,y),z))
  let D := fun i x y z => fderiv ℝ u (L ((x,y),z)) (horizonCubeAxis i)
  have hQ : MeasurableSet Q := (measurableSet_Ioc.prod measurableSet_Ioc).prod measurableSet_Ioc
  have hVol := actual_spaceCubeEquiv_preserves_cube_restrict Q hQ
  have hMove (f : SpaceModel → ℝ) : (∫ y, f (L y) ∂ν) = ∫ x, f x ∂μ := by
    have h := hVol.integral_comp' (fun y => f (L y))
    simpa only [L,actual_spaceCubeEquiv_sameCL,actualSpaceCubeCL.symm_apply_apply,comp_apply] using h.symm
  have hSmooth : Continuous (fun q : CubePoint => u (L q)) := hu.continuous.comp L.continuous
  have hD (i : Fin 3) : Continuous (fun q : CubePoint => fderiv ℝ u (L q) (horizonCubeAxis i)) :=
    ((hu.continuous_fderiv one_ne_zero).comp L.continuous).clm_apply continuous_const
  have hd₁ (x y z : ℝ) : HasDerivAt (fun t => F t y z) (D 0 x y z) x := by
    have hP : HasDerivAt (fun t : ℝ => ((t,y),z)) (((1,0),0) : CubePoint) x :=
      ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y)).prodMk (hasDerivAt_const x z)
    exact (hu.differentiable (by decide)).differentiableAt.hasFDerivAt.comp_hasDerivAt x
      (L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x hP)
  have hd₂ (x y z : ℝ) : HasDerivAt (fun t => F x t z) (D 1 x y z) y := by
    have hP : HasDerivAt (fun t : ℝ => ((x,t),z)) (((0,1),0) : CubePoint) y :=
      ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y)).prodMk (hasDerivAt_const y z)
    exact (hu.differentiable (by decide)).differentiableAt.hasFDerivAt.comp_hasDerivAt y
      (L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt y hP)
  have hd₃ (x y z : ℝ) : HasDerivAt (fun t => F x y t) (D 2 x y z) z := by
    have hP : HasDerivAt (fun t : ℝ => ((x,y),t)) (((0,0),1) : CubePoint) z :=
      ((hasDerivAt_const z x).prodMk (hasDerivAt_const z y)).prodMk (hasDerivAt_id' z)
    exact (hu.differentiable (by decide)).differentiableAt.hasFDerivAt.comp_hasDerivAt z
      (L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt z hP)
  have hP := actual_cube_lebesgue_poincare a c e h hh F (D 0) (D 1) (D 2)
    hSmooth (hD 0) (hD 1) (hD 2) hd₁ hd₂ hd₃
  change (∫ y, (u (L y)-h⁻¹^3*(∫ z, u (L z) ∂ν))^2 ∂ν) ≤ (3/2)*h^2*
    ((∫ y, (fderiv ℝ u (L y) (horizonCubeAxis 0))^2 ∂ν)
      +(∫ y, (fderiv ℝ u (L y) (horizonCubeAxis 1))^2 ∂ν)
      +(∫ y, (fderiv ℝ u (L y) (horizonCubeAxis 2))^2 ∂ν)) at hP
  rw [hMove u,hMove (fun x => (u x-h⁻¹^3*(∫ z, u z ∂μ))^2),
    hMove (fun x => (fderiv ℝ u x (horizonCubeAxis 0))^2),
    hMove (fun x => (fderiv ℝ u x (horizonCubeAxis 1))^2),
    hMove (fun x => (fderiv ℝ u x (horizonCubeAxis 2))^2)] at hP
  simpa only [Fin.sum_univ_three] using hP

end
end EMClassification
#print axioms EMClassification.horizon_smooth_poincare_same_physical_cube