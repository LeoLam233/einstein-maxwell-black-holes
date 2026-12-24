import TOD2_NORM_TRANSVERSE_RADIAL_DIVERGENCE_ERROR_R3
import TOD2_NORM_ACTUAL_LINEAR_COEFFICIENT_FIRST_PRICE

/-! Estimate the two actual divergence coefficients of the
D multiplier using only C and ∂C. The scalar c is read
from the (0,0) entry of -C², so it introduces no new field. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped Matrix BigOperators Topology
noncomputable section
set_option maxRecDepth 4700
set_option maxHeartbeats 4350000

def normActualPlanarSquareFactor (C:NormPlane→TransverseMatrix) (x:NormPlane) : ℝ :=
  -((C x*C x) 0 0)

theorem norm_same_planar_divergence_multiplier_coefficient_prices
    (C:NormPlane→TransverseMatrix) (x:NormPlane) (K R:ℝ) (k0:0≤K) (r0:0<R)
    (r:‖x‖≤R) (h:∀i j,DifferentiableAt ℝ (fun y=>C y i j) x)
    (V:∀i j,|C x i j|≤K)
    (W:∀i j k,|fderiv ℝ (fun y=>C y i j) x (normPlanarBasis k)|≤K/R) :
    let c := normActualPlanarSquareFactor C
    let X := fun y=>normTransverseAct (C y)ᵀ y
    DifferentiableAt ℝ c x ∧ |c x|≤2*K^2 ∧
    |normDiv (fun y=>c y • y) x|≤12*K^2 ∧
    |normDiv X x|≤8*K := by
  intro c X
  have req (a b:ℝ) (ha:|a|≤K/R) (hb:|b|≤R) : |a*b|≤K := by
    rw [abs_mul]
    refine (mul_le_mul ha hb (abs_nonneg _) (div_nonneg k0 r0.le)).trans_eq ?_
    field_simp [r0.ne']
  have nx (i:Fin 2) : |normPlanarFamilyRead x i|≤R := by
    apply le_trans _ r
    rw [Prod.norm_def]
    fin_cases i
    · exact (le_max_left _ _)
    · exact (le_max_right _ _)
  have T (k:Fin 2) := norm_actual_finite_linear_expression_first_price
    (fun i:Fin 2=>fun y=>C y 0 i) (fun i=>fun y=>C y i 0) x (normPlanarBasis k)
    K (K/R) K (K/R) k0 (div_nonneg k0 r0.le) (h 0) (fun i=>h i 0) (V 0)
    (fun i=>W 0 i k) (fun i=>V i 0) (fun i=>W i 0 k)
  let F := fun y:NormPlane=>∑i:Fin 2,C y 0 i*C y i 0
  have cf : c= -F := rfl
  have regF : DifferentiableAt ℝ F x := (T 0).1
  have cc : DifferentiableAt ℝ c x := cf.symm ▸ regF.neg
  have cV : |c x|≤2*K^2 := by
    rw [cf]
    change |-F x|≤_
    rw [abs_neg]
    exact (T 0).2.1.trans_eq (by norm_num;ring)
  have cW (k:Fin 2) : |fderiv ℝ c x (normPlanarBasis k)|≤4*K^2/R := by
    have D : fderiv ℝ c x= -(fderiv ℝ F x) := by
      rw [cf]
      exact regF.hasFDerivAt.neg.fderiv
    rw [D,_root_.neg_apply,abs_neg]
    exact (T k).2.2.trans_eq (by norm_num;ring)
  have ct (k:Fin 2) : |(fderiv ℝ c x (normPlanarBasis k))*normPlanarFamilyRead x k|≤4*K^2 := by
    rw [abs_mul]
    refine (mul_le_mul (cW k) (nx k) (abs_nonneg _) (by positivity)).trans_eq ?_
    field_simp [r0.ne']
  refine ⟨cc,cV,?_,?_⟩
  · have d := norm_div_smul (U:=id) cc differentiableAt_id
    have u := ct 0
    have v := ct 1
    have term : |c x*2|≤4*K^2 := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)];linarith only [cV]
    change normDiv (fun y=>c y • y) x=_ at d
    rw [d,norm_div_id]
    unfold normDot normGrad
    change |fderiv ℝ c x (1,0)*x.1+fderiv ℝ c x (0,1)*x.2+c x*2|≤_
    let k₁ := fderiv ℝ c x (1,0)*x.1
    let k₂ := fderiv ℝ c x (0,1)*x.2
    have a := (abs_add_le (k₁+k₂) (c x*2)).trans (add_le_add (abs_add_le k₁ k₂) le_rfl)
    change |k₁+k₂+c x*2|≤_
    change |k₁|≤_ at u
    change |k₂|≤_ at v
    linarith only [a,u,v,term]
  · have d := norm_planar_act_actual_divergence (fun y=>(C y)ᵀ) id x (fun i j=>h j i) differentiableAt_id
    change normDiv X x=_ at d
    rw [d]
    have B (i j:Fin 2) : |normPlanarFamilyRead (ContinuousLinearMap.id ℝ NormPlane (normPlanarBasis i)) j|≤1 := by
      fin_cases i <;> fin_cases j <;> norm_num [normPlanarBasis,normPlanarFamilyRead]
    simp only [(hasFDerivAt_id x).fderiv,Matrix.transpose_apply,id_eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑i:Fin 2,|∑j:Fin 2,(fderiv ℝ (fun y=>C y j i) x (normPlanarBasis i)*normPlanarFamilyRead x j+
          C x j i*normPlanarFamilyRead (ContinuousLinearMap.id ℝ NormPlane (normPlanarBasis i)) j)|≤
          ∑i:Fin 2,∑j:Fin 2,2*K := by
        apply Finset.sum_le_sum
        intro i _
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        apply Finset.sum_le_sum
        intro j _
        have p := req _ _ (W j i i) (nx j)
        have q : |C x j i*normPlanarFamilyRead (ContinuousLinearMap.id ℝ NormPlane (normPlanarBasis i)) j|≤K := by
          rw [abs_mul]
          exact (mul_le_mul (V j i) (B i j) (abs_nonneg _) k0).trans_eq (by ring)
        exact (abs_add_le _ _).trans ((add_le_add p q).trans_eq (by ring))
      _=8*K := by norm_num;ring

end
end EMClassification
#print axioms EMClassification.norm_same_planar_divergence_multiplier_coefficient_prices
