import TOD2_NORM_ACTUAL_SAME_PLANE_F_POWER_R2
import TOD2_NORM_ACTUAL_GRAPH_F_GRADIENT_COST_R3
import TOD2_NORM_PLANAR_DIV_R3
import TOD2_NORM_ACTUAL_ARBITRARY_HEIGHT_PLANE_WITH_SLOPE

/-! The exact G, both intrinsic first lapse words and
f/R are priced by the very same positive lapse weight
on the fixed actual plane. No second height derivative
enters this key smallness step. -/
namespace EMClassification
open Set Filter Function RadialLiftIVP
open scoped ContDiff
noncomputable section
set_option maxRecDepth 4730
set_option maxHeartbeats 4130000
local notation "E" => SpaceModel
local notation "X" => NormPlane

theorem norm_actual_planar_G_grad_and_f_share_original_P
    (f:E→ℝ) (Z:ℝ) (v:X→ℝ) (x:X) (δ C K L:ℝ)
    (z0:0<Z) (d0:0<δ) (c0:0≤C) (k0:0≤K) (_l0:0≤L)
    (vc:DifferentiableAt ℝ v x) (amp:∀y,|v y|≤normTransverseRadius Z y/4)
    (slope:∀i:Fin 2,|fderiv ℝ v x (normTruePlanarEndpointAxis i)|≤L)
    (input:let y := normPhysicalUnscaledTransverseCollar Z v (0,x)
      DifferentiableAt ℝ f y ∧ 0<f y ∧ f y≤C*‖y‖^(-δ:ℝ) ∧
        ∀i:Ix3,|fderiv ℝ f y (endUnitAxis i)|≤K*‖y‖^(-1-δ/2:ℝ)*Real.sqrt (f y)) :
    let J := normPhysicalUnscaledTransverseCollar Z v
    let R := normTransverseRadius Z x
    let y := J (0,x)
    let p := R^(-1-δ/2:ℝ)*Real.sqrt (f y)
    let G := fderiv ℝ (fun w:ℝ=>f (J (w,x))) 0 1
    let D := normGrad (fun y:X=>f (J (0,y))) x
    f y/R≤Real.sqrt (C*2^δ)*p ∧ |G|≤(K*2^(1+δ/2:ℝ))*p ∧
      ‖D‖≤(1+L)*(K*2^(1+δ/2:ℝ))*p := by
  intro J R y p G D
  have r0 : 0<R := norm_transverse_radius_positive Z z0 x
  have near : normPhysicalTransverseCollarPoint Z v (0,x)=y := by
    have e := norm_actual_physical_unscaled_same_collar Z z0 v (0,x)
    have h : normNormalizedFromPhysicalTransverse Z (0,x)=(0,x) := by simp [normNormalizedFromPhysicalTransverse]
    rw [h] at e
    exact e
  have inside : (0,x)∈normOriginalTransverseUnitCollar (1/4) := by
    change (0:ℝ)∈Ioo (-(1/4)) (1/4)
    norm_num
  have comp : R/2≤‖y‖ := near ▸ (norm_physical_normalized_collar_stays_far Z z0 v (0,x) amp inside).2.1
  let V := K*2^(1+δ/2:ℝ)
  have inp (i:Ix3) := norm_actual_same_radius_f_source_prices ‖y‖ R (f y)
    (fderiv ℝ f y (endUnitAxis i)) C K δ r0 comp input.2.1 c0 k0 d0 input.2.2.1 (input.2.2.2 i)
  have y₀ : normOriginalPlanarPhysicalPoint x (Z+v x)=y := by simp [y,J,normPhysicalUnscaledTransverseCollar]
  have fR : DifferentiableAt ℝ f (normOriginalPlanarPhysicalPoint x (Z+v x)) :=
    y₀.symm ▸ input.1
  have get (u:X) := norm_actual_physical_graph_f_derivative_reads_same_f f Z v x u vc fR
  have G₀ : G=fderiv ℝ f y (endUnitAxis 2) := by have q:=(get 0).1; rwa [y₀] at q
  have hs (i:Fin 2) :
      |fderiv ℝ (fun y:X=>f (J (0,y))) x (normTruePlanarEndpointAxis i)|≤(1+L)*V*p := by
    let u := normTruePlanarEndpointAxis i
    have U : normOriginalPlanarPhysicalPoint u 0=endUnitAxis i.castSucc := by
      fin_cases i <;> simp [u,normTruePlanarEndpointAxis,normOriginalPlanarPhysicalPoint]
    have eq := (get u).2
    rw [y₀,U] at eq
    change fderiv ℝ (fun y:X=>f (J (0,y))) x u=
      fderiv ℝ f y (endUnitAxis i.castSucc)+fderiv ℝ v x u*fderiv ℝ f y (endUnitAxis 2) at eq
    change |fderiv ℝ (fun y:X=>f (J (0,y))) x u|≤_
    rw [eq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have a := (inp i.castSucc).2
    have b := (inp 2).2
    have m := mul_le_mul (slope i) b (abs_nonneg _) (by linarith)
    change _≤(1+L)*(K*2^(1+δ/2:ℝ))*p
    nlinarith only [a,m]
  refine ⟨(inp 2).1,G₀.symm ▸ (inp 2).2,?_⟩
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le (hs 0) (hs 1)

end
end EMClassification
#print axioms EMClassification.norm_actual_planar_G_grad_and_f_share_original_P
