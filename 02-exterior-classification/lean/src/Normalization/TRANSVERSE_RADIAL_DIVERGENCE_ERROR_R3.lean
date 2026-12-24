import TOD2_NORM_TRANSVERSE_ROTATION_R2
import TOD2_NORM_ACTUAL_RADIAL_DIVERGENCE_R5

/-! The error between the actual final test CᵀJV and V costs
only one coefficient derivative. It has exactly the positive
lapse integration weight R^(-2-δ), not a larger power. -/
namespace EMClassification
open Matrix Set Filter Function
open scoped Matrix BigOperators
noncomputable section
set_option maxRecDepth 4220
set_option maxHeartbeats 2100000

def normPlanarBasis (i : Fin 2) : NormPlane := if i=0 then (1,0) else (0,1)
def normPlanarFamilyRead (v : NormPlane) (i : Fin 2) : ℝ := if i=0 then v.1 else v.2

theorem norm_planar_act_actual_divergence
    (E : NormPlane→TransverseMatrix) (V : NormPlane→NormPlane) (x : NormPlane)
    (dE : ∀i j,DifferentiableAt ℝ (fun y=>E y i j) x) (dV : DifferentiableAt ℝ V x) :
    normDiv (fun y=>normTransverseAct (E y) (V y)) x=
      ∑i:Fin 2,∑j:Fin 2,(
        (fderiv ℝ (fun y=>E y i j) x (normPlanarBasis i))*normPlanarFamilyRead (V x) j+
        E x i j*normPlanarFamilyRead ((fderiv ℝ V x) (normPlanarBasis i)) j) := by
  let q := fun z:NormPlane=>normTransverseAct (E z) (V z)
  let V₀ := fun z=>(V z).1
  let V₁ := fun z=>(V z).2
  let C := fun i j=>fun z:NormPlane=>E z i j
  have h₀ : HasFDerivAt V₀ ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ V x)) x :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp x dV.hasFDerivAt
  have h₁ : HasFDerivAt V₁ ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ V x)) x :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp x dV.hasFDerivAt
  have P₀ := (((dE 0 0).hasFDerivAt.mul h₀).add ((dE 0 1).hasFDerivAt.mul h₁))
  have P₁ := (((dE 1 0).hasFDerivAt.mul h₀).add ((dE 1 1).hasFDerivAt.mul h₁))
  have qD : HasFDerivAt q _ x := P₀.prodMk P₁
  change normDiv q x=_
  unfold normDiv
  rw [qD.fderiv]
  simp [Fin.sum_univ_two,normPlanarBasis,normPlanarFamilyRead,
    _root_.add_apply,_root_.smul_apply,V₀,V₁,ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.comp_apply,smul_eq_mul]
  ring

theorem norm_planar_vector_act_matrix_error_price
    (E : NormPlane→TransverseMatrix) (V : NormPlane→NormPlane) (x : NormPlane)
    (dE : ∀i j,DifferentiableAt ℝ (fun y=>E y i j) x) (dV : DifferentiableAt ℝ V x)
    (R δ K : ℝ) (r : 0<R) (k : 0≤K)
    (E₀ : ∀i j,|E x i j|≤K*R^(-δ:ℝ))
    (E₁ : ∀i j,|fderiv ℝ (fun y=>E y i j) x (normPlanarBasis i)|≤K*R^(-1-δ:ℝ))
    (v₀ : ‖V x‖≤R⁻¹) (v₁ : ‖fderiv ℝ V x‖≤9*(R^2)⁻¹) :
    |normDiv (fun y=>normTransverseAct (E y) (V y)) x|≤40*K*R^(-2-δ:ℝ) := by
  have rv (v : NormPlane) (i : Fin 2) : |normPlanarFamilyRead v i|≤‖v‖ := by
    rw [Prod.norm_def]
    fin_cases i
    · exact (by rw [Real.norm_eq_abs];exact le_max_left _ _)
    · exact (by rw [Real.norm_eq_abs];exact le_max_right _ _)
  have ij (i : Fin 2) : ‖normPlanarBasis i‖=1 := by
    fin_cases i <;> norm_num [normPlanarBasis,Prod.norm_def]
  let W := R^(-2-δ:ℝ)
  have P (i j : Fin 2) : |(fderiv ℝ (fun y=>E y i j) x (normPlanarBasis i))*normPlanarFamilyRead (V x) j|≤K*W := by
    rw [abs_mul]
    refine (mul_le_mul (E₁ i j) ((rv (V x) j).trans v₀) (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [←Real.rpow_neg_one, mul_assoc,←Real.rpow_add r]
    congr 2
    ring
  have D (i : Fin 2) : ‖(fderiv ℝ V x) (normPlanarBasis i)‖≤9*(R^2)⁻¹ := by
    have Z := (fderiv ℝ V x).le_opNorm (normPlanarBasis i)
    rw [ij,mul_one] at Z
    exact Z.trans v₁
  have Q (i j : Fin 2) : |E x i j*normPlanarFamilyRead ((fderiv ℝ V x) (normPlanarBasis i)) j|≤9*K*W := by
    rw [abs_mul]
    refine (mul_le_mul (E₀ i j) ((rv _ j).trans (D i)) (abs_nonneg _) (by positivity)).trans_eq ?_
    have E' : (R^2)⁻¹=R^(-2:ℝ) := by rw [Real.rpow_neg r.le,Real.rpow_two]
    rw [E',show (K*R^(-δ:ℝ))*(9*R^(-2:ℝ))=(9*K)*(R^(-δ:ℝ)*R^(-2:ℝ)) by ring,
      ←Real.rpow_add r]
    congr 2
    ring
  rw [norm_planar_act_actual_divergence E V x dE dV]
  calc
    _≤∑i:Fin 2,|∑j:Fin 2,(
      (fderiv ℝ (fun y=>E y i j) x (normPlanarBasis i))*normPlanarFamilyRead (V x) j+
        E x i j*normPlanarFamilyRead ((fderiv ℝ V x) (normPlanarBasis i)) j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _≤∑_i:Fin 2,∑_j:Fin 2,(K*W+9*K*W) := Finset.sum_le_sum (fun i _=>
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum (fun j _=>(abs_add_le _ _).trans (add_le_add (P i j) (Q i j)))))
    _=40*K*R^(-2-δ:ℝ) := by simp [W];ring

end
end EMClassification
#print axioms EMClassification.norm_planar_act_actual_divergence
#print axioms EMClassification.norm_planar_vector_act_matrix_error_price

