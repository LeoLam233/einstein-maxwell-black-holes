import TOD4_S1_ACTUAL_TEMPORAL_AUXILIARY_EXP_TRUE_JOINT_R2
import Mathlib.MeasureTheory.Function.Jacobian

open Set Filter Function MeasureTheory
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

def actualS1ExpKernelBack (e : OpenPartialHomeomorph GeodesicState GeodesicState)
    (x y : SpaceTimeModel) : SpaceTimeModel := (e.symm (x,y)).2

theorem actualS1_exp_kernel_same_inverse_reads_actual_parameter
    (e : OpenPartialHomeomorph GeodesicState GeodesicState)
    (Exp : GeodesicState→SpaceTimeModel) (E : ∀ z,e z=(z.1,Exp z))
    (x y : SpaceTimeModel) (Y : (x,y)∈e.target) :
    e.symm (x,y)=(x,actualS1ExpKernelBack e x y) ∧
    Exp (x,actualS1ExpKernelBack e x y)=y := by
  have A := e.right_inv Y
  rw [E] at A
  have U : (e.symm (x,y)).1=x := congrArg Prod.fst A
  let q := actualS1ExpKernelBack e x y
  have P : e.symm (x,y)=(x,q) := Prod.ext U rfl
  refine ⟨P,?_⟩
  rw [←P]
  exact congrArg Prod.snd A

/-- The Jacobian of the actual inverse exponential, not an
assumed density or smooth version of the old path value, is the
kernel factor in the fixed compact joint chart. -/
theorem actualS1_exp_kernel_true_same_change_of_variables_on_compact_chart
    (e : OpenPartialHomeomorph GeodesicState GeodesicState)
    (Exp : GeodesicState→SpaceTimeModel) (E : ∀ z,e z=(z.1,Exp z))
    (x : SpaceTimeModel) (K : Set SpaceTimeModel) (KM : MeasurableSet K)
    (H : ∀ y∈K,(x,y)∈e.target)
    (D : ∀ y∈K,DifferentiableAt ℝ (actualS1ExpKernelBack e x) y)
    (density : SpaceTimeModel→ℝ) (value : SpaceTimeModel→ℝ) :
    let f := actualS1ExpKernelBack e x
    (∫ v in f '' K,density v*value (Exp (x,v)))=
      ∫ y in K,density (f y) * |(fderiv ℝ f y).det| * value y := by
  intro f
  have I : InjOn f K := by
    intro a A b B F
    have P := (actualS1_exp_kernel_same_inverse_reads_actual_parameter e Exp E x a (H a A)).2
    have Q := (actualS1_exp_kernel_same_inverse_reads_actual_parameter e Exp E x b (H b B)).2
    change Exp (x,f a)=a at P
    change Exp (x,f b)=b at Q
    rw [F,Q] at P
    exact P.symm
  have P := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure SpaceTimeModel)
    KM (fun y Y=>(D y Y).hasFDerivAt.hasFDerivWithinAt) I
      (fun v=>density v*value (Exp (x,v)))
  rw [P]
  apply setIntegral_congr_fun KM
  intro y Y
  have Z := (actualS1_exp_kernel_same_inverse_reads_actual_parameter e Exp E x y (H y Y)).2
  change Exp (x,f y)=y at Z
  change |(fderiv ℝ f y).det| • (density (f y)*value (Exp (x,f y)))=
    density (f y) * |(fderiv ℝ f y).det| * value y
  rw [Z,smul_eq_mul]
  ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_exp_kernel_same_inverse_reads_actual_parameter
#print axioms EMClassification.Tod4.actualS1_exp_kernel_true_same_change_of_variables_on_compact_chart
