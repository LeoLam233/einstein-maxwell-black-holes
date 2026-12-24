import integration_tod3.PairedFluxActualLineFaces
import integration_tod3.PairedFluxActualWeakCollarBox
import integration_tod3.SpinActualWeakSmooth

/-! Actual switched Maxwell scalar flux across a physical chart box.
The three measured coordinates use the real a.e. selected derivative,
and no singular surface mass is introduced on tie. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter MeasureTheory SpinCompactness SpinWeak SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

def actualCubeSwitchFlux (A B : CubePoint→ℝ) (E J : Fin 3→CubePoint→ℝ)
    (i : Fin 3) (p : CubePoint) : ℝ :=
  max (A p) (B p)*E i p+J i p

def actualCubeSwitchAxisDensity (A B : CubePoint→ℝ) (E J : Fin 3→CubePoint→ℝ)
    (i : Fin 3) (p : CubePoint) : ℝ :=
  (if B p≤A p then chartDirectional (cubeCoordinate i) A p
     else chartDirectional (cubeCoordinate i) B p)*E i p+
  max (A p) (B p)*chartDirectional (cubeCoordinate i) (E i) p+
  chartDirectional (cubeCoordinate i) (J i) p

theorem actualCube_switch_axis_true_faces
    (A B : CubePoint→ℝ) (E J : Fin 3→CubePoint→ℝ)
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (hE : ∀ i,ContDiff ℝ ∞ (E i)) (hJ : ∀ i,ContDiff ℝ ∞ (J i))
    (i : Fin 3) (p : CubePoint) (a b : ℝ) (ab : a≤b) :
    let L := fun r : ℝ=>p+r • cubeCoordinate i
    (∫ r,actualCubeSwitchAxisDensity A B E J i (L r) ∂actualSpinRectMeasure a b)=
      actualCubeSwitchFlux A B E J i (L b)-actualCubeSwitchFlux A B E J i (L a) := by
  dsimp only
  let L := fun r : ℝ=>p+r • cubeCoordinate i
  have Ls : ContDiff ℝ ∞ L := contDiff_const.add (contDiff_id.smul contDiff_const)
  have S (f : CubePoint→ℝ) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ 1 (fun r=>f (L r)) :=
    (hf.comp Ls).of_le (by simp)
  have K (f : CubePoint→ℝ) (hf : ContDiff ℝ ∞ f) (t : ℝ) :
      deriv (fun r=>f (L r)) t=chartDirectional (cubeCoordinate i) f (L t) :=
    (actual_cube_lineDeriv f (hf.differentiable (by simp)) p (cubeCoordinate i) t).deriv
  have F := selected_flux_plus_smooth_true_interval_faces (a:=a) (b:=b)
    (S A hA) (S B hB) (S (E i) (hE i)) (S (J i) (hJ i))
  simp only [selectedDerivative,K A hA,K B hB,K (E i) (hE i),K (J i) (hJ i),
    intervalIntegral.integral_of_le ab] at F
  exact F

theorem actualCube_switch_weak_box_faces
    (A B : CubePoint→ℝ) (E J : Fin 3→CubePoint→ℝ)
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (hE : ∀ i,ContDiff ℝ ∞ (E i)) (hJ : ∀ i,ContDiff ℝ ∞ (J i))
    (l u k v a b : ℝ) (lu : l≤u) (kv : k≤v) (ab : a≤b)
    (edge₁ : ∀ y z,actualCubeSwitchFlux A B E J 0 ((u,y),z)=actualCubeSwitchFlux A B E J 0 ((l,y),z))
    (edge₂ : ∀ x z,actualCubeSwitchFlux A B E J 1 ((x,v),z)=actualCubeSwitchFlux A B E J 1 ((x,k),z))
    (I : ∀ i,Integrable (actualCubeSwitchAxisDensity A B E J i)
      (((actualSpinRectMeasure l u).prod (actualSpinRectMeasure k v)).prod (actualSpinRectMeasure a b)))
    (K : ∀ i z,Integrable (fun q : ℝ×ℝ=>actualCubeSwitchAxisDensity A B E J i (q,z))
      ((actualSpinRectMeasure l u).prod (actualSpinRectMeasure k v))) :
    let μ := (actualSpinRectMeasure l u).prod (actualSpinRectMeasure k v)
    let ν := actualSpinRectMeasure a b
    (∫ p,∑ i,actualCubeSwitchAxisDensity A B E J i p ∂μ.prod ν)=
      (∫ q,actualCubeSwitchFlux A B E J 2 (q,b) ∂μ)-
        (∫ q,actualCubeSwitchFlux A B E J 2 (q,a) ∂μ) := by
  refine actualWeakCollarBox_from_line_faces (actualCubeSwitchFlux A B E J)
    (actualCubeSwitchAxisDensity A B E J) l u k v a b edge₁ edge₂ ?_ ?_ ?_ I K ?_
  · intro y z
    simpa [cubeCoordinate,cubeDirectionX,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul] using
      actualCube_switch_axis_true_faces A B E J hA hB hE hJ 0 ((0,y),z) l u lu
  · intro x z
    simpa [cubeCoordinate,cubeDirectionY,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul] using
      actualCube_switch_axis_true_faces A B E J hA hB hE hJ 1 ((x,0),z) k v kv
  · rintro ⟨q₁,q₂⟩
    simpa [cubeCoordinate,cubeDirectionZ,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul] using
      actualCube_switch_axis_true_faces A B E J hA hB hE hJ 2 ((q₁,q₂),0) a b ab
  · intro r
    have C : Continuous (actualCubeSwitchFlux A B E J 2) :=
      (((hA.continuous.max hB.continuous).mul (hE 2).continuous).add (hJ 2).continuous)
    exact actual_cube_face_integrable_continuous _ (C.comp (continuous_id.prodMk continuous_const)) l u k v

#print axioms actualCube_switch_axis_true_faces
#print axioms actualCube_switch_weak_box_faces
end
end EMClassification.Tod3.SwitchedFlux
