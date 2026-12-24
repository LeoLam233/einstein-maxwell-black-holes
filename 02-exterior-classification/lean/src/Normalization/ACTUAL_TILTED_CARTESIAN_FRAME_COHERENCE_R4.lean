import TOD2_NORM_ACTUAL_TRANSVERSE_SHIFT_TRAJECTORY_WORDS_R3
import TOD2_NORM_TRUE_UNIT_SHIFT_FRAME_R4

/-! The same b-horizontal spatial frame is read in the
true physical lifted chart. Its pointwise cancellation
uses exactly A=∂v+q, no extra high derivative of the graph. -/
namespace EMClassification
open Set Filter Function Matrix RadialLiftIVP
open scoped Matrix BigOperators ContDiff Topology
noncomputable section
set_option maxRecDepth 4700
set_option maxHeartbeats 4100000
local notation "E" => SpaceModel
local notation "U" => NormTransverseCylinder
local notation "X" => NormPlane

def normPhysicalTransverseHorizontalAxis (i:Fin 2) : U := (0,normTruePlanarEndpointAxis i)
def normPhysicalTransverseVerticalAxis : U := (1,0)

def normOriginalCartesianHorizontalRead (b:Ix3→ℝ) (i:Fin 2) : E :=
  WithLp.toLp 2 (normTransverseActualHorizontal b i)

theorem norm_actual_original_tilted_axes_are_same_kernel
    (b:E→Ix3→ℝ) (Z:ℝ) (v:X→ℝ) (a:U) (dv:DifferentiableAt ℝ v a.2) (i:Fin 2) :
    let P := normPhysicalUnscaledTransverseCollar Z v
    let q := normActualTransverseShiftRatio b
    let A := normActualTransverseShiftOffPlane q Z v a i
    fderiv ℝ P a (normPhysicalTransverseHorizontalAxis i - A • normPhysicalTransverseVerticalAxis)=
      normOriginalCartesianHorizontalRead (b (P a)) i := by
  intro P q A
  let u := normTruePlanarEndpointAxis i
  have H : fderiv ℝ P a (normPhysicalTransverseHorizontalAxis i)=
      normOriginalPlanarPhysicalPoint u (fderiv ℝ v a.2 u) := by
    change fderiv ℝ P a (0,u)=_
    exact (norm_actual_physical_w_and_horizontal_axes Z v a dv u 0).trans (by rw [add_zero])
  have V : fderiv ℝ P a normPhysicalTransverseVerticalAxis=endUnitAxis 2 := by
    change fderiv ℝ P a (1,0)=_
    have w := norm_actual_physical_w_and_horizontal_axes Z v a dv 0 1
    simpa [normOriginalPlanarPhysicalPoint] using w
  have p : normOriginalPlanarPhysicalPoint u (fderiv ℝ v a.2 u)-A • endUnitAxis 2=
      normOriginalPlanarPhysicalPoint u (-(q (P a) i)) := by
    unfold normOriginalPlanarPhysicalPoint A normActualTransverseShiftOffPlane
    change u.1 • endUnitAxis (0:Ix3)+u.2 • endUnitAxis (1:Ix3)+
      fderiv ℝ v a.2 u • endUnitAxis (2:Ix3)-
      (fderiv ℝ v a.2 u+q (P a) i) • endUnitAxis (2:Ix3)=_
    rw [add_smul,neg_smul]
    abel
  rw [map_sub,map_smul,H,V,p]
  ext j
  have W : q (P a) i=b (P a) i.castSucc/b (P a) (2:Ix3) := rfl
  rw [W]
  fin_cases i <;> fin_cases j <;>
    norm_num [normOriginalCartesianHorizontalRead,normOriginalPlanarPhysicalPoint,u,normTruePlanarEndpointAxis,
      normTransverseActualHorizontal,endUnitAxis]

theorem norm_actual_same_section_horizontal_fields_receive_one_scalar
    (b:E→Ix3→ℝ) (Z:ℝ) (v:X→ℝ) (a:U) (dv:DifferentiableAt ℝ v a.2)
    (d:E→L[ℝ]ℂ) (M:TransverseMatrix) (i:Fin 2) :
    let P := normPhysicalUnscaledTransverseCollar Z v
    let A := fun j=>normActualTransverseShiftOffPlane (normActualTransverseShiftRatio b) Z v a j
    d (∑j:Fin 2,M i j • normOriginalCartesianHorizontalRead (b (P a)) j)=
      ∑j:Fin 2,(M i j:ℂ)*(d (fderiv ℝ P a (normPhysicalTransverseHorizontalAxis j))-
        (A j:ℂ)*d (fderiv ℝ P a normPhysicalTransverseVerticalAxis)) := by
  intro P A
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have k := norm_actual_original_tilted_axes_are_same_kernel b Z v a dv j
  change fderiv ℝ P a (normPhysicalTransverseHorizontalAxis j-A j • normPhysicalTransverseVerticalAxis)=
    normOriginalCartesianHorizontalRead (b (P a)) j at k
  rw [←k]
  simp [map_smul,Complex.real_smul]

end
end EMClassification
#print axioms EMClassification.norm_actual_original_tilted_axes_are_same_kernel
#print axioms EMClassification.norm_actual_same_section_horizontal_fields_receive_one_scalar
