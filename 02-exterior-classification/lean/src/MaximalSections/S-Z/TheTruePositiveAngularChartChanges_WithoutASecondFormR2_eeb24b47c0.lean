import TOD2_FORWARD_KN_ACTUAL_EACH_CONVEX_HORIZON_ROOM_CONSTRUCTS_ITS_OWN_SMOOTH_AREA_PRIMITIVE_DIRECTLY_FROM_THE_NONROUND_METRIC_AND_ITS_KILLING_SHIFT_M47
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

namespace EMClassification.Tod4
open Set Function Filter Matrix
open EMClassification.Tod3.Recovery
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
local notation "A₂" => EuclideanSpace ℝ (Fin 2)

def c30rTod5NativeAreaVelocity {U : Set A₂} (R : KNActualHorizonAngularKillingRoom U) (z : A₂) : A₂ :=
  R.u z • knActualAngularAxis 0+R.v z • knActualAngularAxis 1

def c30rTod5NativeAngularGram {U : Set A₂} (R : KNActualHorizonAngularKillingRoom U) (z : A₂) :
    Matrix (Fin 2) (Fin 2) ℝ := !![R.E z,R.F z;R.F z,R.G z]

def c30rTod5NativeAngularJacobian (J : A₂→L[ℝ]A₂) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j=>(J (knActualAngularAxis j)) i

private theorem c30rTod5NativeAngularBasisRead (w : A₂) :
    w=w 0 • knActualAngularAxis 0+w 1 • knActualAngularAxis 1 := by
  ext i
  fin_cases i <;> simp [knActualAngularAxis,EuclideanSpace.single_apply]

private theorem c30rTod5NativeAngularJacRead (J : A₂→L[ℝ]A₂) (w : A₂) (i : Fin 2) :
    (J w) i=w 0*(J (knActualAngularAxis 0)) i+w 1*(J (knActualAngularAxis 1)) i := by
  conv_lhs => rw [c30rTod5NativeAngularBasisRead w]
  simp only [map_add,map_smul,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]

private theorem c30rTod5NativeAngularPairDet (J : A₂→L[ℝ]A₂) (v w : A₂) :
    (J v) 0*(J w) 1-(J v) 1*(J w) 0=
      (c30rTod5NativeAngularJacobian J).det*(v 0*w 1-v 1*w 0) := by
  rw [c30rTod5NativeAngularJacRead J v 0,c30rTod5NativeAngularJacRead J v 1,
      c30rTod5NativeAngularJacRead J w 0,c30rTod5NativeAngularJacRead J w 1,
      Matrix.det_fin_two]
  dsimp only [c30rTod5NativeAngularJacobian]
  ring

private theorem c30rTod5NativeContractedAreaRead {U : Set A₂} (R : KNActualHorizonAngularKillingRoom U)
    (z w : A₂) :
    knActualHorizonRoomAreaCovector R z w=knActualHorizonRoomArea R z*
      ((c30rTod5NativeAreaVelocity R z) 0*w 1-(c30rTod5NativeAreaVelocity R z) 1*w 0) := by
  have h₀ : (c30rTod5NativeAreaVelocity R z) 0=R.u z := by
    simp [c30rTod5NativeAreaVelocity,knActualAngularAxis,EuclideanSpace.single_apply]
  have h₁ : (c30rTod5NativeAreaVelocity R z) 1=R.v z := by
    simp [c30rTod5NativeAreaVelocity,knActualAngularAxis,EuclideanSpace.single_apply]
  rw [h₀,h₁]
  change -(knActualHorizonRoomArea R z*R.v z)*w 0+
    (knActualHorizonRoomArea R z*R.u z)*w 1=_
  ring

/-- On the same actual overlap, use only the positive derivative of the
original angular chart change. The old Gram transforms by congruence,
and the actual velocity by the same derivative. The determinant proves
the measured area law, and hence the true local primitives use a single
physical contracted 1-form. -/
theorem c30rTod5_the_same_positive_angular_jacobian_preserves_the_original_metric_area_contraction_of_the_same_velocity
    {U V : Set A₂} (A : KNActualHorizonAngularKillingRoom U)
    (B : KNActualHorizonAngularKillingRoom V) (x y : A₂) (X : x∈U) (Y : y∈V)
    (J : A₂→L[ℝ]A₂) (orient : 0<(c30rTod5NativeAngularJacobian J).det)
    (g : c30rTod5NativeAngularGram A x =
        (c30rTod5NativeAngularJacobian J).transpose*c30rTod5NativeAngularGram B y*
          c30rTod5NativeAngularJacobian J)
    (v : J (c30rTod5NativeAreaVelocity A x)=c30rTod5NativeAreaVelocity B y) :
    knActualHorizonRoomArea A x=(c30rTod5NativeAngularJacobian J).det*knActualHorizonRoomArea B y ∧
    knActualHorizonRoomAreaCovector A x=(knActualHorizonRoomAreaCovector B y).comp J := by
  let P := c30rTod5NativeAngularJacobian J
  have d {W:Set A₂} (L:KNActualHorizonAngularKillingRoom W) (z:A₂) :
      (c30rTod5NativeAngularGram L z).det=L.E z*L.G z-(L.F z)^2 := by
    rw [Matrix.det_fin_two]
    change L.E z*L.G z-L.F z*L.F z=L.E z*L.G z-(L.F z)^2
    rw [pow_two]
  have r {W:Set A₂} (L:KNActualHorizonAngularKillingRoom W) (z:A₂) :
      knActualHorizonRoomArea L z=Real.sqrt ((c30rTod5NativeAngularGram L z).det) := by
    rw [d]
    unfold knActualHorizonRoomArea
    rw [pow_two]
  have detG : (c30rTod5NativeAngularGram A x).det=P.det^2*(c30rTod5NativeAngularGram B y).det := by
    rw [g,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
    change P.det*(c30rTod5NativeAngularGram B y).det*P.det=_
    ring
  have O : 0<P.det := orient
  have hρ : knActualHorizonRoomArea A x=P.det*knActualHorizonRoomArea B y := by
    rw [r A,r B,detG,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq O.le]
  refine ⟨hρ,?_⟩
  apply ContinuousLinearMap.ext
  intro w
  rw [ContinuousLinearMap.comp_apply,c30rTod5NativeContractedAreaRead A,
    c30rTod5NativeContractedAreaRead B,←v,c30rTod5NativeAngularPairDet J,hρ]
  change _=knActualHorizonRoomArea B y*(P.det*_)
  ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_positive_angular_jacobian_preserves_the_original_metric_area_contraction_of_the_same_velocity