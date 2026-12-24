import TOD2_NORM_ACTUAL_GRAPH_F_GRADIENT_COST_R3
import TOD2_NORM_TRUE_HEIGHT_PHYSICAL_RADIUS_PRICES_R3
import TOD2_NORM_ACTUAL_ARBITRARY_HEIGHT_PLANE_WITH_SLOPE

/-! Transfer a true native scalar coefficient and its ordinary
first axis words to the identical lifted plane. The Jacobian
only spends the actual first derivative of v. -/
namespace EMClassification
open Set Filter Function RadialLiftIVP
open scoped Topology ContDiff
noncomputable section
set_option maxRecDepth 4640
set_option maxHeartbeats 4200000
local notation "E" => SpaceModel
local notation "U" => NormTransverseCylinder
local notation "X" => NormPlane

theorem norm_actual_same_physical_graph_native_scalar_one_word
    (g:E→ℝ) (g₀:ℝ) (Z:ℝ) (v:X→ℝ) (x:X)
    (m A K L:ℝ) (z0:0<Z) (big:A<Z/2) (m0:0≤m) (k0:0≤K) (l0:0≤L)
    (vr:ContDiff ℝ 2 v) (amp:∀y,|v y|≤normTransverseRadius Z y/4)
    (slope:∀j:Fin 2,|fderiv ℝ v x (normTruePlanarEndpointAxis j)|≤L)
    (B:∀y:E,A<‖y‖→DifferentiableAt ℝ g y ∧ |g y-g₀|≤K*‖y‖^(-m:ℝ) ∧
      ∀j:Ix3,|fderiv ℝ g y (endUnitAxis j)|≤K*‖y‖^(-(m+1):ℝ)) :
    let J := normPhysicalUnscaledTransverseCollar Z v
    let R := normTransverseRadius Z x
    |g (J (0,x))-g₀|≤K*2^m*R^(-m:ℝ) ∧
    |fderiv ℝ (fun w:ℝ=>g (J (w,x))) 0 1|≤K*2^(m+1:ℝ)*R^(-(m+1):ℝ) ∧
      ∀j:Fin 2,|fderiv ℝ (fun y:X=>g (J (0,y))) x (normTruePlanarEndpointAxis j)|≤
        (1+L)*K*2^(m+1:ℝ)*R^(-(m+1):ℝ) := by
  intro J R
  let P := normPhysicalTransverseCollarPoint Z v (0,x)
  have pEq : P=J (0,x) := by
    have a := norm_actual_physical_unscaled_same_collar Z z0 v (0,x)
    have c : normNormalizedFromPhysicalTransverse Z (0,x)=(0,x) := by simp [normNormalizedFromPhysicalTransverse]
    rw [c] at a
    exact a
  have open0 : (0,x)∈normOriginalTransverseUnitCollar (1/4) := by
    change (0:ℝ)∈Ioo (-(1/4)) (1/4)
    norm_num
  have pr := norm_physical_normalized_collar_stays_far Z z0 v (0,x) amp open0
  have far : A<‖J (0,x)‖ := pEq ▸ big.trans_le pr.1
  have r0 : 0<R := norm_transverse_radius_positive Z z0 x
  have pay (k:ℝ) (hk:0≤k) : ‖J (0,x)‖^(-k:ℝ)≤2^k*R^(-k:ℝ) :=
    norm_physical_height_power_transfer R ‖J (0,x)‖ k r0 (pEq ▸ pr.2.1) hk
  obtain ⟨reg,gV,gD⟩ := B (J (0,x)) far
  have eq : normOriginalPlanarPhysicalPoint x (Z+v x)=J (0,x) := by simp [J,normPhysicalUnscaledTransverseCollar]
  have reg₀ : DifferentiableAt ℝ g (normOriginalPlanarPhysicalPoint x (Z+v x)) := eq.symm ▸ reg
  have G (j:Ix3) : |fderiv ℝ g (J (0,x)) (endUnitAxis j)|≤K*2^(m+1:ℝ)*R^(-(m+1):ℝ) :=
    (gD j).trans ((mul_le_mul_of_nonneg_left (pay (m+1) (by positivity)) k0).trans_eq (by ring))
  refine ⟨gV.trans ((mul_le_mul_of_nonneg_left (pay m m0) k0).trans_eq (by ring)),?_,?_⟩
  · have a := (norm_actual_physical_graph_f_derivative_reads_same_f g Z v x 0 (vr.differentiable (by decide) x) reg₀).1
    rw [eq] at a
    have D : fderiv ℝ (fun w:ℝ=>g (J (w,x))) 0 1=fderiv ℝ g (J (0,x)) (endUnitAxis 2) := a
    rw [D]
    exact G 2
  · intro j
    let w := normTruePlanarEndpointAxis j
    have jp : normOriginalPlanarPhysicalPoint w 0=endUnitAxis j.castSucc := by
      fin_cases j <;> simp [w,normTruePlanarEndpointAxis,normOriginalPlanarPhysicalPoint]
    have a := (norm_actual_physical_graph_f_derivative_reads_same_f g Z v x w (vr.differentiable (by decide) x) reg₀).2
    rw [eq] at a
    have D : fderiv ℝ (fun y:X=>g (J (0,y))) x w=
        fderiv ℝ g (J (0,x)) (endUnitAxis j.castSucc)+
          (fderiv ℝ v x w)*fderiv ℝ g (J (0,x)) (endUnitAxis 2) := by
      change fderiv ℝ (fun y:X=>g (J (0,y))) x w=
        fderiv ℝ g (J (0,x)) (normOriginalPlanarPhysicalPoint w 0)+
          (fderiv ℝ v x w)*fderiv ℝ g (J (0,x)) (endUnitAxis 2) at a
      rwa [jp] at a
    change |fderiv ℝ (fun y:X=>g (J (0,y))) x w|≤_
    rw [D]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact (add_le_add (G j.castSucc)
      (mul_le_mul (slope j) (G 2) (abs_nonneg _) l0)).trans_eq (by ring)

end
end EMClassification
#print axioms EMClassification.norm_actual_same_physical_graph_native_scalar_one_word
