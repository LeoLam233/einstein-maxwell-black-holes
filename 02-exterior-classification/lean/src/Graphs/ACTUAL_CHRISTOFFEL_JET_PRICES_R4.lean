import TOD4_GRAPH_ACTUAL_OBSERVER_MATRIX_JETS_R4
import TOD2_NORM_WEIGHTED_FINITE_AFFINE_JETS_R2

/-! Coordinate Christoffels and their real first jet with the
exact ambient inverse cost. Only the original two derivatives
of g and first derivative of its actual inverse occur. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix
open scoped Matrix Topology BigOperators ContDiff
noncomputable section

local notation "D" => @normActualOrdinaryPartial SpaceTimeModel _ _

def graphChristoffelNumerator (G : Cov2) (r i j : Ix4) (x : SpaceTimeModel) : ℝ :=
  chartPartial (fun y=>G y r j) x i+chartPartial (fun y=>G y r i) x j-
    chartPartial (fun y=>G y i j) x r

theorem actualGraph_christoffel_numerator_prices
    (G : Cov2) (x : SpaceTimeModel) (k r i j : Ix4) (b : ℝ)
    (hG : ∀ a d,ContDiffAt ℝ 2 (fun y=>G y a d) x)
    (hD : ∀ a d l,|chartPartial (fun y=>G y a d) x l|≤b)
    (hDD : ∀ a d l,|D (fun y=>chartPartial (fun z=>G z a d) y l) (eAxis k) x|≤b) :
    let P := graphChristoffelNumerator G r i j
    DifferentiableAt ℝ P x ∧ |P x|≤3*b ∧ |D P (eAxis k) x|≤3*b := by
  let U := fun y=>chartPartial (fun z=>G z r j) y i
  let V := fun y=>chartPartial (fun z=>G z r i) y j
  let W := fun y=>chartPartial (fun z=>G z i j) y r
  have hU : DifferentiableAt ℝ U x := norm_actual_ordinary_partial_C1 _ x (eAxis i) (hG r j)
  have hV : DifferentiableAt ℝ V x := norm_actual_ordinary_partial_C1 _ x (eAxis j) (hG r i)
  have hW : DifferentiableAt ℝ W x := norm_actual_ordinary_partial_C1 _ x (eAxis r) (hG i j)
  have tri (u v w : ℝ) : |u+v-w|≤|u|+|v|+|w| :=
    (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have val := (tri (U x) (V x) (W x)).trans (add_le_add (add_le_add (hD r j i) (hD r i j)) (hD i j r))
  change DifferentiableAt ℝ (fun y=>U y+V y-W y) x ∧
    |U x+V x-W x|≤3*b ∧ |D (fun y=>U y+V y-W y) (eAxis k) x|≤3*b
  refine ⟨(hU.add hV).sub hW,val.trans_eq (by ring),?_⟩
  have q := congrArg (fun L : SpaceTimeModel→L[ℝ]ℝ=>L (eAxis k)) (fderiv_fun_sub (hU.add hV) hW)
  change D (fun y=>U y+V y-W y) (eAxis k) x=
    D (fun y=>U y+V y) (eAxis k) x-D W (eAxis k) x at q
  rw [q,norm_actual_ordinary_partial_add U V x (eAxis k) hU hV]
  exact ((tri _ _ _).trans (add_le_add (add_le_add (hDD r j i) (hDD r i j)) (hDD i j r))).trans_eq (by ring)

theorem actualGraph_christoffel_actual_two_prices
    (G : Cov2) (x : SpaceTimeModel) (a i j k : Ix4) (b C₀ C₁ : ℝ)
    (_hb : 0≤b) (hC₀ : 0≤C₀) (hC₁ : 0≤C₁)
    (hG : ∀ p q,ContDiffAt ℝ 2 (fun y=>G y p q) x)
    (hD : ∀ p q l,|chartPartial (fun y=>G y p q) x l|≤b)
    (hDD : ∀ p q l,|D (fun y=>chartPartial (fun z=>G z p q) y l) (eAxis k) x|≤b)
    (invReg : ∀ p q,DifferentiableAt ℝ (fun y=>(G y)⁻¹ p q) x)
    (invVal : ∀ p q,|(G x)⁻¹ p q|≤C₀)
    (invDer : ∀ p q,|D (fun y=>(G y)⁻¹ p q) (eAxis k) x|≤C₁) :
    |christoffel G x a i j|≤6*C₀*b ∧
      |D (fun y=>christoffel G y a i j) (eAxis k) x|≤6*(C₁+C₀)*b := by
  let P (r : Ix4) := graphChristoffelNumerator G r i j
  let E (r : Ix4) := fun y=>(G y)⁻¹ a r*P r y
  let W := fun y=>∑ r : Ix4,E r y
  have H (r : Ix4) := actualGraph_christoffel_numerator_prices G x k r i j b hG hD hDD
  have EReg (r : Ix4) : DifferentiableAt ℝ (E r) x := (invReg a r).mul (H r).1
  have wReg : DifferentiableAt ℝ W x := DifferentiableAt.fun_sum (fun r _=>EReg r)
  have vP (r : Ix4) : |E r x|≤C₀*(3*b) := by
    change |(G x)⁻¹ a r*P r x|≤_
    rw [abs_mul]
    exact mul_le_mul (invVal a r) (H r).2.1 (abs_nonneg _) hC₀
  have dP (r : Ix4) : |D (E r) (eAxis k) x|≤(C₁+C₀)*(3*b) := by
    rw [norm_actual_ordinary_partial_mul _ _ x (eAxis k) (invReg a r) (H r).1]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul]
    have h₁ := mul_le_mul (invDer a r) (H r).2.1 (abs_nonneg _) hC₁
    have h₂ := mul_le_mul (invVal a r) (H r).2.2 (abs_nonneg _) hC₀
    exact (add_le_add h₁ h₂).trans_eq (by ring)
  have fw : (fun y=>christoffel G y a i j)=fun y=>(1/2:ℝ)*W y := by
    funext y
    change W y/2=(1/2:ℝ)*W y
    ring
  have e : D (fun y=>(1/2:ℝ)*W y) (eAxis k) x=(1/2:ℝ)*D W (eAxis k) x := by
    rw [norm_actual_ordinary_partial_mul (fun _ : SpaceTimeModel=>(1/2:ℝ)) W x (eAxis k)
      (differentiableAt_const _) wReg]
    simp [normActualOrdinaryPartial]
  have fw₀ : christoffel G x a i j=(1/2:ℝ)*W x := congrFun fw x
  rw [fw₀,fw,e]
  change |(1/2:ℝ)*W x|≤6*C₀*b ∧ |(1/2:ℝ)*D (fun y=>∑ r : Ix4,E r y) (eAxis k) x|≤_
  rw [norm_actual_partial_finite_sum _ _ x _ (fun r _=>EReg r)]
  constructor
  · rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
    change (1/2:ℝ)*|∑ r : Ix4,E r x|≤_
    have hh := (Finset.abs_sum_le_sum_abs _ (Finset.univ : Finset Ix4)).trans (Finset.sum_le_sum (fun r _=>vP r))
    exact (mul_le_mul_of_nonneg_left hh (by norm_num)).trans_eq
      (by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring)
  · rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
    have hh := (Finset.abs_sum_le_sum_abs _ (Finset.univ : Finset Ix4)).trans (Finset.sum_le_sum (fun r _=>dP r))
    exact (mul_le_mul_of_nonneg_left hh (by norm_num)).trans_eq
      (by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_christoffel_numerator_prices
#print axioms EMClassification.Tod4.actualGraph_christoffel_actual_two_prices
