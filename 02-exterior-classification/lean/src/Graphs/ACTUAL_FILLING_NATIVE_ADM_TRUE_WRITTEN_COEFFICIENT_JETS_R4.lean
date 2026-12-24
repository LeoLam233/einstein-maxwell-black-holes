import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_ADM_SHIFT_TRUE_POLYNOMIAL
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_C2_MIXED_PARAMETER_FLUX_R4
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_HOLDER_SMOOTH_ATOM_ON_TRUE_CORE_R2

/-! The true inverse coefficients of the filled ADM family and
their real chart axes are the same quadratic polynomials in s. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace Metric Matrix
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

def actualFillingADMInverseCoefficient
    (g : SpaceModel→Matrix Ix4 Ix4 ℝ) (Z : SpaceModel→Ix3→ℝ)
    (i j : Ix4) (k : Ix3) (x : SpaceModel) : ℝ :=
  if k=0 then (g x)⁻¹ i j
  else if k=1 then -(actualFillingADMSpatialShift (Z x) i*(g x)⁻¹ 0 j+
    actualFillingADMSpatialShift (Z x) j*(g x)⁻¹ i 0)
  else actualFillingADMSpatialShift (Z x) i*actualFillingADMSpatialShift (Z x) j*(g x)⁻¹ 0 0

theorem actualFilling_same_ADM_inverse_polynomial_on_true_chart
    (g : SpaceModel→Matrix Ix4 Ix4 ℝ) (Z : SpaceModel→Ix3→ℝ)
    (i j : Ix4) (s : ℝ) (x : SpaceModel) (h : IsUnit (g x).det) :
    ((actualFillingADMShiftMatrix (g x) (Z x) s)⁻¹) i j=
      actualFillingRayQuadratic (actualFillingADMInverseCoefficient g Z i j 0)
        (actualFillingADMInverseCoefficient g Z i j 1) (actualFillingADMInverseCoefficient g Z i j 2) s x := by
  rw [(actualFilling_shift_same_true_density_and_inverse_time_slot (g x) (Z x) s h).2]
  unfold actualFillingRayQuadratic actualFillingADMInverseCoefficient
  norm_num
  ring

theorem actualFilling_same_ADM_coefficients_smooth_on_true_chart
    (O : Opens SpaceModel) (g : SpaceModel→Matrix Ix4 Ix4 ℝ) (Z : SpaceModel→Ix3→ℝ)
    (gS : ∀ i j,ContDiffOn ℝ ∞ (fun x=>g x i j) O)
    (gU : ∀ x∈O,(g x).det≠0) (ZS : ∀ i,ContDiffOn ℝ ∞ (fun x=>Z x i) O)
    (i j : Ix4) (k : Ix3) : ContDiffOn ℝ ∞ (actualFillingADMInverseCoefficient g Z i j k) O := by
  have inv := actualMatrix_inverse_coefficient_contDiffOn (O:Set SpaceModel) g gS gU
  have shift (i : Ix4) : ContDiffOn ℝ ∞ (fun x=>actualFillingADMSpatialShift (Z x) i) O := by
    refine Fin.cases ?_ (fun i=>?_) i
    · exact contDiffOn_const
    · exact ZS i
  by_cases hK : k=0
  · have eq : actualFillingADMInverseCoefficient g Z i j k=(fun x=>(g x)⁻¹ i j) := by
      funext x
      simp only [actualFillingADMInverseCoefficient,hK,ite_true]
    rw [eq]
    exact inv i j
  by_cases hJ : k=1
  · have eq : actualFillingADMInverseCoefficient g Z i j k=(fun x=>
        -(actualFillingADMSpatialShift (Z x) i*(g x)⁻¹ 0 j+
          actualFillingADMSpatialShift (Z x) j*(g x)⁻¹ i 0)) := by
      funext x
      simp [actualFillingADMInverseCoefficient,hJ]
    rw [eq]
    exact (((shift i).mul (inv 0 j)).add ((shift j).mul (inv i 0))).neg
  · have eq : actualFillingADMInverseCoefficient g Z i j k=(fun x=>
        actualFillingADMSpatialShift (Z x) i*actualFillingADMSpatialShift (Z x) j*(g x)⁻¹ 0 0) := by
      funext x
      simp only [actualFillingADMInverseCoefficient,hK,hJ,ite_false]
    rw [eq]
    exact ((shift i).mul (shift j)).mul (inv 0 0)

theorem actualFilling_same_ADM_inverse_actual_chart_axis_polynomial
    (O : Opens SpaceModel) (g : SpaceModel→Matrix Ix4 Ix4 ℝ) (Z : SpaceModel→Ix3→ℝ)
    (gS : ∀ i j,ContDiffOn ℝ ∞ (fun x=>g x i j) O)
    (gU : ∀ x∈O,(g x).det≠0) (ZS : ∀ i,ContDiffOn ℝ ∞ (fun x=>Z x i) O)
    (a b : Ix4) (i : Ix3) (s : ℝ) (x : SpaceModel) (X : x∈O) :
    let C := actualFillingADMInverseCoefficient g Z a b
    let D := chartDirectional (endUnitAxis i)
    D (fun y=>((actualFillingADMShiftMatrix (g y) (Z y) s)⁻¹) a b) x=
      actualFillingRayQuadratic (D (C 0)) (D (C 1)) (D (C 2)) s x := by
  intro C D
  have near : (fun y=>((actualFillingADMShiftMatrix (g y) (Z y) s)⁻¹) a b)=ᶠ[𝓝 x]
      actualFillingRayQuadratic (C 0) (C 1) (C 2) s :=
    (O.isOpen.eventually_mem X).mono (fun y Y=>
      actualFilling_same_ADM_inverse_polynomial_on_true_chart g Z a b s y (isUnit_iff_ne_zero.mpr (gU y Y)))
  have R (k : Ix3) : DifferentiableAt ℝ (C k) x :=
    ((actualFilling_same_ADM_coefficients_smooth_on_true_chart O g Z gS gU ZS a b k).contDiffAt
      (O.isOpen.mem_nhds X)).differentiableAt (by simp)
  have L := (actualFilling_ray_quadratic_axis_row (C 0) (C 1) (C 2) s x i (R 0) (R 1) (R 2)).2
  change fderiv ℝ (fun y=>((actualFillingADMShiftMatrix (g y) (Z y) s)⁻¹) a b) x (endUnitAxis i)=_
  rw [near.fderiv_eq]
  exact L

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_same_ADM_inverse_polynomial_on_true_chart
#print axioms EMClassification.Tod4.actualFilling_same_ADM_inverse_actual_chart_axis_polynomial