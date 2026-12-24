import integration_tod3.PairedFluxActualCubeSwitchFaces
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! The weak collar density is genuinely integrable on each compact
chart rectangle and its coordinate slices. Both branches are
continuous off the selector and are separately integrable on the
whole compact set; the selector is a measurable comparison. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function MeasureTheory SpinCompactness SpinWeak SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

def actualCubeSmoothBranchDensity
    (A B U : CubePoint→ℝ) (E J : Fin 3→CubePoint→ℝ) (i : Fin 3) (p : CubePoint) : ℝ :=
  chartDirectional (cubeCoordinate i) U p*E i p+
    max (A p) (B p)*chartDirectional (cubeCoordinate i) (E i) p+
    chartDirectional (cubeCoordinate i) (J i) p

theorem actualCube_smooth_branch_density_continuous
    (A B U : CubePoint→ℝ) (E J : Fin 3→CubePoint→ℝ) (i : Fin 3)
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (hU : ContDiff ℝ ∞ U)
    (hE : ContDiff ℝ ∞ (E i)) (hJ : ContDiff ℝ ∞ (J i)) :
    Continuous (actualCubeSmoothBranchDensity A B U E J i) :=
  (((smooth_chartDirectional hU _).continuous.mul hE.continuous).add
    ((hA.continuous.max hB.continuous).mul (smooth_chartDirectional hE _).continuous)).add
    (smooth_chartDirectional hJ _).continuous

theorem actualCube_switch_density_integrable_via_branches
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (ι : Y→CubePoint)
    (hm : Measurable ι)
    (A B : CubePoint→ℝ) (E J : Fin 3→CubePoint→ℝ) (i : Fin 3)
    (hA : Measurable A) (hB : Measurable B)
    (Ia : Integrable (fun q=>actualCubeSmoothBranchDensity A B A E J i (ι q)) μ)
    (Ib : Integrable (fun q=>actualCubeSmoothBranchDensity A B B E J i (ι q)) μ) :
    Integrable (fun q=>actualCubeSwitchAxisDensity A B E J i (ι q)) μ := by
  let s := {q | B (ι q)≤A (ι q)}
  have sm : MeasurableSet s := measurableSet_le (hB.comp hm) (hA.comp hm)
  have F : (fun q=>actualCubeSwitchAxisDensity A B E J i (ι q))=
      s.piecewise (fun q=>actualCubeSmoothBranchDensity A B A E J i (ι q))
      (fun q=>actualCubeSmoothBranchDensity A B B E J i (ι q)) := by
    funext q
    by_cases b : B (ι q)≤A (ι q)
    · simp only [Set.piecewise,ite_eq_left (show q∈s from b)]
      simp only [actualCubeSwitchAxisDensity,b,ite_true,actualCubeSmoothBranchDensity]
    · simp only [Set.piecewise,ite_eq_right (show q∉s from b)]
      simp only [actualCubeSwitchAxisDensity,b,ite_false,actualCubeSmoothBranchDensity]
  rw [F]
  exact Integrable.piecewise sm Ia.integrableOn Ib.integrableOn

theorem actualCube_switch_weak_box_faces_without_integrability_premise
    (A B : CubePoint→ℝ) (E J : Fin 3→CubePoint→ℝ)
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (hE : ∀ i,ContDiff ℝ ∞ (E i)) (hJ : ∀ i,ContDiff ℝ ∞ (J i))
    (l u k v a b : ℝ) (lu : l≤u) (kv : k≤v) (ab : a≤b)
    (edge₁ : ∀ y z,actualCubeSwitchFlux A B E J 0 ((u,y),z)=actualCubeSwitchFlux A B E J 0 ((l,y),z))
    (edge₂ : ∀ x z,actualCubeSwitchFlux A B E J 1 ((x,v),z)=actualCubeSwitchFlux A B E J 1 ((x,k),z)) :
    let μ := (actualSpinRectMeasure l u).prod (actualSpinRectMeasure k v)
    let ν := actualSpinRectMeasure a b
    (∫ p,∑ i,actualCubeSwitchAxisDensity A B E J i p ∂μ.prod ν)=
      (∫ q,actualCubeSwitchFlux A B E J 2 (q,b) ∂μ)-
        (∫ q,actualCubeSwitchFlux A B E J 2 (q,a) ∂μ) := by
  have C (U : CubePoint→ℝ) (hU : ContDiff ℝ ∞ U) (i : Fin 3) :
      Continuous (actualCubeSmoothBranchDensity A B U E J i) :=
    actualCube_smooth_branch_density_continuous A B U E J i hA hB hU (hE i) (hJ i)
  refine actualCube_switch_weak_box_faces A B E J hA hB hE hJ l u k v a b lu kv ab edge₁ edge₂ ?_ ?_
  · intro i
    exact actualCube_switch_density_integrable_via_branches _ id measurable_id A B E J i
      hA.continuous.measurable hB.continuous.measurable
      (actual_cube_box_integrable_continuous _ (C A hA i) l u k v a b)
      (actual_cube_box_integrable_continuous _ (C B hB i) l u k v a b)
  · intro i z
    let p := fun y : ℝ×ℝ=>(y,z)
    have pc : Continuous p := continuous_id.prodMk continuous_const
    exact actualCube_switch_density_integrable_via_branches _ p pc.measurable A B E J i
      hA.continuous.measurable hB.continuous.measurable
      (actual_cube_face_integrable_continuous _ ((C A hA i).comp pc) l u k v)
      (actual_cube_face_integrable_continuous _ ((C B hB i).comp pc) l u k v)

#print axioms actualCube_switch_density_integrable_via_branches
#print axioms actualCube_switch_weak_box_faces_without_integrability_premise
end
end EMClassification.Tod3.SwitchedFlux
