import integration_tod3.StationaryActualCoordinateExterior

/-! An invertible actual four-coordinate Jacobian does not hide any
exterior three-form row. This turns local transformed-chart closure
back into genuine closure in the original written chart. -/
namespace EMClassification.Tod3.ChartCovariance
open scoped BigOperators Matrix
noncomputable section

abbrev RealThree := Ix4→Ix4→Ix4→ℝ

def coordinatePullVector (J : Mat) (v : Ix4→ℝ) (i : Ix4) : ℝ :=
  ∑ a,J a i*v a

theorem actual_coordinatePullVector_injective (J : Mat) (hJ : IsUnit J.det) :
    Function.Injective (coordinatePullVector J) := by
  intro x y h
  have hi : IsUnit J.transpose.det := by rw [Matrix.det_transpose]; exact hJ
  have v : J.transpose *ᵥ x=J.transpose *ᵥ y := h
  have A := congrArg (fun z : Ix4→ℝ=>J.transpose⁻¹ *ᵥ z) v
  have I := Matrix.nonsing_inv_mul J.transpose hi
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,I,Matrix.one_mulVec,Matrix.one_mulVec] at A
  exact A

def coordinatePullThreeFirst (J : Mat) (B : RealThree) : RealThree :=
  fun i j k=>coordinatePullVector J (fun a=>B a j k) i
def coordinatePullThreeSecond (J : Mat) (B : RealThree) : RealThree :=
  fun i j k=>coordinatePullVector J (fun b=>B i b k) j
def coordinatePullThreeThird (J : Mat) (B : RealThree) : RealThree :=
  fun i j k=>coordinatePullVector J (fun c=>B i j c) k

theorem actual_coordinatePullThree_first_injective (J : Mat) (hJ : IsUnit J.det) :
    Function.Injective (coordinatePullThreeFirst J) := by
  intro A B h
  funext i j k
  have E : coordinatePullVector J (fun a=>A a j k)=coordinatePullVector J (fun a=>B a j k) :=
    funext (fun r=>congrArg (fun C : RealThree=>C r j k) h)
  exact congrFun (actual_coordinatePullVector_injective J hJ E) i

theorem actual_coordinatePullThree_second_injective (J : Mat) (hJ : IsUnit J.det) :
    Function.Injective (coordinatePullThreeSecond J) := by
  intro A B h
  funext i j k
  have E : coordinatePullVector J (fun b=>A i b k)=coordinatePullVector J (fun b=>B i b k) :=
    funext (fun r=>congrArg (fun C : RealThree=>C i r k) h)
  exact congrFun (actual_coordinatePullVector_injective J hJ E) j

theorem actual_coordinatePullThree_third_injective (J : Mat) (hJ : IsUnit J.det) :
    Function.Injective (coordinatePullThreeThird J) := by
  intro A B h
  funext i j k
  have E : coordinatePullVector J (fun c=>A i j c)=coordinatePullVector J (fun c=>B i j c) :=
    funext (fun r=>congrArg (fun C : RealThree=>C i j r) h)
  exact congrFun (actual_coordinatePullVector_injective J hJ E) k

theorem actual_coordinatePullThree_axes (J : Mat) :
    coordinatePullThree J=coordinatePullThreeFirst J ∘ coordinatePullThreeSecond J ∘ coordinatePullThreeThird J := by
  funext B i j k
  unfold coordinatePullThree coordinatePullThreeFirst coordinatePullThreeSecond coordinatePullThreeThird
    coordinatePullVector
  simp only [Function.comp_apply]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro c _
  ring

theorem actual_coordinatePullThree_injective (J : Mat) (hJ : IsUnit J.det) :
    Function.Injective (coordinatePullThree J) := by
  rw [actual_coordinatePullThree_axes]
  exact (actual_coordinatePullThree_first_injective J hJ).comp
    ((actual_coordinatePullThree_second_injective J hJ).comp (actual_coordinatePullThree_third_injective J hJ))

theorem actual_exteriorClosure_reflected_by_coordinate_pull
    (B : Cov2) (f : SpaceTimeModel→SpaceTimeModel) (x : SpaceTimeModel)
    (hf : ContDiffAt ℝ 2 f x)
    (hB : ∀ a b,DifferentiableAt ℝ (fun y=>B y a b) (f x))
    (alt : (B (f x)).transpose= -B (f x))
    (hJ : IsUnit (actualChartJacobian f x).det)
    (closed : ∀ i j k,exteriorDerivative (actualCoordinatePull f B) x i j k=0) :
    ∀ i j k,exteriorDerivative B (f x) i j k=0 := by
  let J := actualChartJacobian f x
  have Q : coordinatePullThree J (exteriorDerivative B (f x))=coordinatePullThree J 0 := by
    funext i j k
    rw [←actual_coordinate_exteriorDerivative_pull B f x hf hB alt,closed]
    simp only [coordinatePullThree,Pi.zero_apply,mul_zero,Finset.sum_const_zero]
  have E := actual_coordinatePullThree_injective J hJ Q
  exact fun i j k=>congrArg (fun u : RealThree=>u i j k) E

#print axioms actual_coordinatePullThree_injective
#print axioms actual_exteriorClosure_reflected_by_coordinate_pull
end
end EMClassification.Tod3.ChartCovariance

