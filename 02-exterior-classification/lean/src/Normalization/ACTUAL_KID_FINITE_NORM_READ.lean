import TOD2_NORM_ACTUAL_RADIAL_COMPONENT_PRICE_R2
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Finite product sup norms for the original 4 and 16 KID
components. From each ordinary partial bound derive the
actual Fréchet norm and any unit-ray derivative with factor 3. -/
namespace EMClassification
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 4000
local notation "E" => SpaceModel

theorem norm_actual_finite_component_FDeriv
    {ι : Type*} [Fintype ι] (W : E→ι→ℝ) (x u : E)
    (reg : ∀i,DifferentiableAt ℝ (fun y=>W y i) x) (k : ι) :
    fderiv ℝ W x u k=fderiv ℝ (fun y=>W y k) x u := by
  have hw : DifferentiableAt ℝ W x := differentiableAt_pi.2 reg
  let Q : (ι→ℝ)→L[ℝ]ℝ := ContinuousLinearMap.proj k
  have v := Q.hasFDerivAt.comp x hw.hasFDerivAt
  exact (congrArg (fun A:E→L[ℝ]ℝ=>A u) v.fderiv).symm

theorem norm_actual_finite_component_FDeriv_bound
    {ι : Type*} [Fintype ι] (W : E→ι→ℝ) (x : E) (A : ℝ) (A0 : 0≤A)
    (reg : ∀i,DifferentiableAt ℝ (fun y=>W y i) x)
    (H : ∀i k,|fderiv ℝ (fun y=>W y i) x (endUnitAxis k)|≤A) :
    ‖fderiv ℝ W x‖≤3*A := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun u=>?_ )
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs,norm_actual_finite_component_FDeriv W x u reg i]
  exact norm_original_linear_direction_price u _ A A0 (H i)

theorem norm_actual_finite_component_ray
    {ι : Type*} [Fintype ι] (W : E→ι→ℝ) (u : E) (r A : ℝ) (A0 : 0≤A)
    (unit : ‖u‖=1) (reg : ∀i,DifferentiableAt ℝ (fun y=>W y i) (r • u))
    (H : ∀i k,|fderiv ℝ (fun y=>W y i) (r • u) (endUnitAxis k)|≤A) :
    let d := (fderiv ℝ W (r • u)) u
    HasDerivAt (fun r:ℝ=>W (r • u)) d r ∧ ‖d‖≤3*A := by
  intro d
  have pr : DifferentiableAt ℝ W (r • u) := differentiableAt_pi.2 reg
  have hd := (hasDerivAt_id' r).smul_const u
  rw [one_smul] at hd
  exact ⟨pr.hasFDerivAt.comp_hasDerivAt r hd,
    ((fderiv ℝ W (r • u)).le_opNorm u).trans ((mul_le_mul_of_nonneg_right
      (norm_actual_finite_component_FDeriv_bound W (r • u) A A0 reg H) (norm_nonneg u)).trans_eq
      (by rw [unit,mul_one]))⟩

end
end EMClassification
#print axioms EMClassification.norm_actual_finite_component_FDeriv
#print axioms EMClassification.norm_actual_finite_component_FDeriv_bound
#print axioms EMClassification.norm_actual_finite_component_ray

