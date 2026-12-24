import TOD2_NORM_ACTUAL_SATURATED_HEIGHT_PHASE_R2
import Mathlib.Analysis.Calculus.MeanValue

/-! The physical vertical q derivatives pay the precise
Volterra source in the saturated family; the cutoff has
derivative ≤1 and costs no radius power. -/
namespace EMClassification.RadialLiftIVP
open Set Filter Function MeasureTheory
open scoped Topology ContDiff
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2450000
local notation "E" => SpaceModel
local notation "X" => NormPlane

theorem norm_actual_planar_height_linear_contraction_size (x v : X) (A : ℝ)
    (v₀ : |v.1|≤A) (v₁ : |v.2|≤A) :
    |-(x.1*v.1+x.2*v.2)|≤2*normOriginalPlanarRadius x*A := by
  let r := normOriginalPlanarRadius x
  have r0 : 0≤r := Real.sqrt_nonneg _
  have sq : r^2=x.1^2+x.2^2 := Real.sq_sqrt (by positivity)
  have coord₀ : |x.1|≤r := by
    apply le_of_sq_le_sq _ r0
    rw [sq_abs,sq]
    nlinarith only [sq_nonneg x.2]
  have coord₁ : |x.2|≤r := by
    apply le_of_sq_le_sq _ r0
    rw [sq_abs,sq]
    nlinarith only [sq_nonneg x.1]
  rw [abs_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have u := mul_le_mul coord₀ v₀ (abs_nonneg _) r0
  have v := mul_le_mul coord₁ v₁ (abs_nonneg _) r0
  unfold r at u v
  linarith only [u,v]

theorem norm_actual_saturated_height_same_y_derivative
    (q : E→Fin 2→ℝ) (Z t y : ℝ) (hZ : 0<Z) (x : X)
    (qreg : ∀i:Fin 2,DifferentiableAt ℝ (fun p=>q p i) (normOriginalHeightPhasePoint Z (t,(x,y)))) :
    let R := normTransverseRadius Z (t • x)
    let p := normOriginalHeightPhasePoint Z (t,(x,y))
    let dCap := smoothHeightSlope (y/R)
    let D := fun i:Fin 2=>fderiv ℝ (fun w=>q w i) p (endUnitAxis (2:Ix3))
    HasDerivAt (fun a=>normOriginalSaturatedHeightActual q Z (t,(x,a)))
      (-(x.1*(dCap*D 0)+x.2*(dCap*D 1))) y := by
  intro R p dCap D
  have h := norm_original_phasePoint_scalar_y_read Z t hZ x y
  have f (i : Fin 2) : HasDerivAt (fun a=>q (normOriginalHeightPhasePoint Z (t,(x,a))) i)
      (dCap*D i) y := by
    have P := (qreg i).hasFDerivAt.comp_hasDerivAt y h
    apply P.congr_deriv
    change fderiv ℝ (fun w=>q w i) p (dCap • endUnitAxis (2:Ix3))=dCap*D i
    rw [map_smul,smul_eq_mul]
  exact (((f 0).const_mul x.1).add ((f 1).const_mul x.2)).neg

theorem norm_actual_saturated_height_vertical_and_difference
    (q : E→Fin 2→ℝ) (Z t L : ℝ) (hZ : 0<Z) (_l0 : 0≤L) (x : X)
    (qreg : ∀y:ℝ,∀i:Fin 2,
      DifferentiableAt ℝ (fun p=>q p i) (normOriginalHeightPhasePoint Z (t,(x,y))))
    (qderiv : ∀y:ℝ,∀i:Fin 2,
      |fderiv ℝ (fun p=>q p i) (normOriginalHeightPhasePoint Z (t,(x,y))) (endUnitAxis (2:Ix3))|≤L)
    (reg : ContDiff ℝ (1+1) (normOriginalSaturatedHeightActual q Z)) :
    (∀y:ℝ,‖fderiv ℝ (normOriginalSaturatedHeightActual q Z) (t,(x,y)) (0,(0,1))‖≤
      2*normOriginalPlanarRadius x*L) ∧
    ∀y y':ℝ,‖normOriginalSaturatedHeightActual q Z (t,(x,y))-
      normOriginalSaturatedHeightActual q Z (t,(x,y'))‖≤2*normOriginalPlanarRadius x*L*‖y-y'‖ := by
  let F := normOriginalSaturatedHeightActual q Z
  let w := fun y:ℝ=>F (t,(x,y))
  have bound (y : ℝ) :
      ‖deriv w y‖≤2*normOriginalPlanarRadius x*L := by
    let R := normTransverseRadius Z (t • x)
    let dCap := smoothHeightSlope (y/R)
    let d := fun i:Fin 2=>fderiv ℝ (fun p=>q p i) (normOriginalHeightPhasePoint Z (t,(x,y)))
      (endUnitAxis (2:Ix3))
    have D : deriv w y= -(x.1*(dCap*d 0)+x.2*(dCap*d 1)) :=
      (norm_actual_saturated_height_same_y_derivative q Z t y hZ x (qreg y)).deriv
    have l₁ : 0≤dCap := smoothHeightSlope.nonneg
    have l₂ : dCap≤1 := smoothHeightSlope.le_one
    have h (i : Fin 2) : |dCap*d i|≤L := by
      rw [abs_mul,abs_of_nonneg l₁]
      exact (mul_le_mul l₂ (qderiv y i) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    rw [D,Real.norm_eq_abs]
    exact norm_actual_planar_height_linear_contraction_size x (dCap*d 0,dCap*d 1) L (h 0) (h 1)
  have dw (y : ℝ) : DifferentiableAt ℝ w y :=
    (norm_actual_saturated_height_same_y_derivative q Z t y hZ x (qreg y)).differentiableAt
  refine ⟨fun y=>?_,fun y y'=>?_⟩
  · have p : HasDerivAt (fun v:ℝ=>((t,(x,v)):HeightPhase)) (0,(0,1)) y :=
      (hasDerivAt_const y t).prodMk ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
    have D := ((reg.differentiable (by decide) (t,(x,y))).hasFDerivAt.comp_hasDerivAt y p).deriv
    change deriv w y=fderiv ℝ F (t,(x,y)) (0,(0,1)) at D
    rw [←D]
    exact bound y
  · exact Convex.norm_image_sub_le_of_norm_deriv_le
      (f:=w) (fun y _=>dw y) (fun y _=>bound y) convex_univ (mem_univ y') (mem_univ y)

end
end EMClassification.RadialLiftIVP
#print axioms EMClassification.RadialLiftIVP.norm_actual_saturated_height_same_y_derivative
#print axioms EMClassification.RadialLiftIVP.norm_actual_saturated_height_vertical_and_difference

