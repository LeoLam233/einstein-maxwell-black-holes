import TOD4_GRAPH_ACTUAL_OBSERVER_MATRIX_JETS_R4
import TOD2_NORM_FINITE_TWO_JET_SUM_R3

/-! C30R §7 order reserve: given uniform original g and inverse
entries at the point and two derivatives of g, charge both actual
inverse jets with dimension 4. No higher inverse jet is an input. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix
open scoped Matrix Topology BigOperators ContDiff
noncomputable section

def graphMatrixPrice (A : Matrix Ix4 Ix4 ℝ) (U : ℝ) : Prop :=
  ∀ i j,|A i j|≤U

theorem graphMatrixPrice_add (A B : Matrix Ix4 Ix4 ℝ) (u v : ℝ)
    (hA : graphMatrixPrice A u) (hB : graphMatrixPrice B v) :
    graphMatrixPrice (A+B) (u+v) := by
  intro i j
  rw [Matrix.add_apply]
  exact (abs_add_le _ _).trans (add_le_add (hA i j) (hB i j))

theorem graphMatrixPrice_neg (A : Matrix Ix4 Ix4 ℝ) (u : ℝ)
    (hA : graphMatrixPrice A u) : graphMatrixPrice (-A) u := by
  intro i j
  simpa only [Matrix.neg_apply,abs_neg] using hA i j

theorem graphMatrixPrice_mul (A B : Matrix Ix4 Ix4 ℝ) (u v : ℝ) (hu : 0≤u)
    (hA : graphMatrixPrice A u) (hB : graphMatrixPrice B v) :
    graphMatrixPrice (A*B) (4*u*v) := by
  intro i j
  rw [Matrix.mul_apply]
  calc
    _ ≤ ∑ k : Ix4,|A i k * B k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Ix4,u*v := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul]
      exact mul_le_mul (hA i k) (hB k j) (abs_nonneg _) hu
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

theorem actualGraph_observer_inverse_jet_price
    (A : Cov2) (O : Set SpaceTimeModel) (hO : IsOpen O)
    (hA : ∀ i j,ContDiffOn ℝ ∞ (fun y=>A y i j) O)
    (hInv : ∀x∈O,IsUnit (A x).det) (x u v : SpaceTimeModel) (hx : x∈O)
    (a b : ℝ) (ha : 0≤a) (hb : 0≤b)
    (hB : graphMatrixPrice (A x)⁻¹ b)
    (hU : graphMatrixPrice (graphMetricD A x u) a)
    (hV : graphMatrixPrice (graphMetricD A x v) a)
    (hUV : graphMatrixPrice (graphMetricDD A x u v) a) :
    let B := fun y=>(A y)⁻¹
    let F := 16*b^2*a
    graphMatrixPrice (graphMetricD B x u) F ∧
      graphMatrixPrice (graphMetricD B x v) F ∧
      graphMatrixPrice (graphMetricDD B x u v) (4*b*(4*a*b+8*a*F)) := by
  let B := fun y=>(A y)⁻¹
  let F := 16*b^2*a
  have first (w : SpaceTimeModel) (hw : graphMatrixPrice (graphMetricD A x w) a) :
      graphMatrixPrice (graphMetricD B x w) F := by
    change graphMatrixPrice (graphMetricD (fun y=>(A y)⁻¹) x w) F
    rw [actualGraph_matrix_inverse_first A O hO hA hInv x w hx]
    have h := graphMatrixPrice_mul ((A x)⁻¹*graphMetricD A x w) (A x)⁻¹ (4*b*a) b
      (by positivity) (graphMatrixPrice_mul _ _ b a hb hB hw) hB
    exact (show 4*(4*b*a)*b=F by dsimp [F];ring) ▸ graphMatrixPrice_neg _ _ h
  have h₁ := first u hU
  have h₂ := first v hV
  refine ⟨h₁,h₂,?_⟩
  have e₁ := graphMatrixPrice_mul (graphMetricDD A x u v) (B x) a b ha hUV hB
  have e₂ := graphMatrixPrice_mul (graphMetricD A x u) (graphMetricD B x v) a F ha hU h₂
  have e₃ := graphMatrixPrice_mul (graphMetricD A x v) (graphMetricD B x u) a F ha hV h₁
  have e := graphMatrixPrice_add _ _ _ _ (graphMatrixPrice_add _ _ _ _ e₁ e₂) e₃
  have S := graphMatrixPrice_mul (B x) _ b _ hb hB e
  have S' := graphMatrixPrice_neg _ _ S
  have inv₂ := actualGraph_matrix_inverse_second A O hO hA hInv x u v hx
  change graphMetricDD B x u v = -(B x*(graphMetricDD A x u v*B x+
    graphMetricD A x u*graphMetricD B x v+graphMetricD A x v*graphMetricD B x u)) at inv₂
  rw [inv₂]
  exact (show 4*b*(4*a*b+4*a*F+4*a*F)=4*b*(4*a*b+8*a*F) by ring) ▸ S'

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.graphMatrixPrice_mul
#print axioms EMClassification.Tod4.actualGraph_observer_inverse_jet_price
