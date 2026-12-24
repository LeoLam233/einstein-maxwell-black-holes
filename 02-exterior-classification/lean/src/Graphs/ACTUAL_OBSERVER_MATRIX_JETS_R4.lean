import TOD2_NORM_AF_INVERSE_DERIV_R2
import TOD2_NORM_ACTUAL_ORDINARY_SECOND_PRODUCT_R2
import TOD2_NORM_FINITE_TWO_JET_SUM_R3

/-! The temporal observer needs no derivative hypothesis on the
inverse ambient metric. Its genuine first and second jets are
determined by the same written matrix equation g·g⁻¹=I. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix
open scoped Matrix Topology BigOperators ContDiff
noncomputable section

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I] [DecidableEq I]

abbrev graphOrdinaryDerivative := @normActualOrdinaryPartial E _ _
local notation "D" => @normActualOrdinaryPartial E _ _

def graphMetricD (A : E→Matrix I I ℝ) (x u : E) : Matrix I I ℝ :=
  fun i j=>D (fun y=>A y i j) u x

def graphMetricDD (A : E→Matrix I I ℝ) (x u v : E) : Matrix I I ℝ :=
  fun i j=>D (D (fun y=>A y i j) u) v x

theorem actualGraph_matrix_inverse_first
    (A : E→Matrix I I ℝ) (O : Set E) (hO : IsOpen O)
    (hA : ∀ i j,ContDiffOn ℝ ∞ (fun y=>A y i j) O)
    (hInv : ∀x∈O,IsUnit (A x).det) (x u : E) (hx : x∈O) :
    graphMetricD (fun y=>(A y)⁻¹) x u= -((A x)⁻¹*graphMetricD A x u*(A x)⁻¹) := by
  let L := normCutLine x u
  have h0 : L 0=x := by simp [L,normCutLine]
  have near : ∀ᶠ t in 𝓝 (0:ℝ),L t∈O := by
    have q : O∈𝓝 (L 0) := h0.symm ▸ hO.mem_nhds hx
    exact (normCutLine_jet x u).continuousAt.eventually q
  have hB := actualMatrix_inverse_coefficient_contDiffOn O A hA (fun y hy=>(hInv y hy).ne_zero)
  have dA (i j : I) : HasDerivAt (fun t=>A (L t) i j) (graphMetricD A x u i j) 0 :=
    norm_cut_line_derivative _ (A:=u)
      (((hA i j).contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp))
  have dB (i j : I) : HasDerivAt (fun t=>(A (L t))⁻¹ i j)
      (graphMetricD (fun y=>(A y)⁻¹) x u i j) 0 :=
    norm_cut_line_derivative _ (A:=u)
      (((hB i j).contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp))
  have Q := norm_actual_matrix_inverse_derivative (A ∘ L) 0
    (graphMetricD A x u) (graphMetricD (fun y=>(A y)⁻¹) x u) dA dB
    (near.mono fun y hy=>hInv (L y) hy)
  simpa only [Function.comp_apply,h0] using Q

omit [DecidableEq I] in
theorem actualGraph_scalar_second_sum
    (f : I→E→ℝ) (x u v : E) (hf : ∀ i,ContDiffAt ℝ 2 (f i) x) :
    D (D (fun y=>∑ i : I,f i y) u) v x=∑ i : I,D (D (f i) u) v x := by
  have hNear : ∀ᶠ y in 𝓝 x,∀ i,ContDiffAt ℝ 2 (f i) y :=
    Filter.eventually_all.2 (fun i=>(hf i).eventually (by decide))
  have he : D (fun y=>∑ i : I,f i y) u=ᶠ[𝓝 x] fun y=>∑ i : I,D (f i) u y := by
    filter_upwards [hNear] with y hy
    unfold normActualOrdinaryPartial
    rw [fderiv_fun_sum (fun i _=>(hy i).differentiableAt (by decide)),_root_.sum_apply]
  have h := congrArg (fun L : E→L[ℝ]ℝ=>L v) he.fderiv_eq
  change D (D (fun y=>∑ i : I,f i y) u) v x=D (fun y=>∑ i : I,D (f i) u y) v x at h
  rw [h]
  exact norm_actual_partial_finite_sum Finset.univ (fun i=>D (f i) u) x v
    (fun i _=>norm_actual_ordinary_partial_C1 (f i) x u (hf i))

omit [DecidableEq I] in
theorem actualGraph_matrix_second_mul
    (A B : E→Matrix I I ℝ) (x u v : E)
    (hA : ∀ i j,ContDiffAt ℝ 2 (fun y=>A y i j) x)
    (hB : ∀ i j,ContDiffAt ℝ 2 (fun y=>B y i j) x) :
    graphMetricDD (fun y=>A y*B y) x u v =
      graphMetricDD A x u v*B x + graphMetricD A x u*graphMetricD B x v +
      graphMetricD A x v*graphMetricD B x u + A x*graphMetricDD B x u v := by
  ext i j
  simp only [graphMetricDD,graphMetricD,Matrix.add_apply,Matrix.mul_apply,←Finset.sum_add_distrib]
  rw [actualGraph_scalar_second_sum (fun k y=>A y i k*B y k j) x u v (fun k=>(hA i k).mul (hB k j))]
  apply Finset.sum_congr rfl
  intro k _
  exact norm_actual_ordinary_second_partial_mul _ _ x u v (hA i k) (hB k j)

theorem actualGraph_matrix_inverse_second
    (A : E→Matrix I I ℝ) (O : Set E) (hO : IsOpen O)
    (hA : ∀ i j,ContDiffOn ℝ ∞ (fun y=>A y i j) O)
    (hInv : ∀x∈O,IsUnit (A x).det) (x u v : E) (hx : x∈O) :
    let B := fun y=>(A y)⁻¹
    graphMetricDD B x u v =
      -(B x*(graphMetricDD A x u v*B x + graphMetricD A x u*graphMetricD B x v +
        graphMetricD A x v*graphMetricD B x u)) := by
  let B := fun y=>(A y)⁻¹
  have zer (i j : I) (z : E) (hz : z∈O) : D (fun y=>(A y*B y) i j) u z=0 := by
    have q : (fun y=>(A y*B y) i j)=ᶠ[𝓝 z] fun _=>(1 : Matrix I I ℝ) i j :=
      (hO.eventually_mem hz).mono (fun y hy=>congrArg (fun K : Matrix I I ℝ=>K i j)
        (Matrix.mul_nonsing_inv (A y) (hInv y hy)))
    unfold normActualOrdinaryPartial
    rw [q.fderiv_eq]
    simp
  have hD : graphMetricDD (fun y=>A y*B y) x u v=0 := by
    ext i j
    have q : D (fun y=>(A y*B y) i j) u=ᶠ[𝓝 x] fun _=>(0:ℝ) :=
      (hO.eventually_mem hx).mono (zer i j)
    change D (D (fun y=>(A y*B y) i j) u) v x=0
    have T := congrArg (fun L : E→L[ℝ]ℝ=>L v) q.fderiv_eq
    change D (D (fun y=>(A y*B y) i j) u) v x=D (fun _=>(0:ℝ)) v x at T
    rw [T]
    unfold normActualOrdinaryPartial
    simp
  have hB := actualMatrix_inverse_coefficient_contDiffOn O A hA (fun y hy=>(hInv y hy).ne_zero)
  have Q := actualGraph_matrix_second_mul A B x u v
    (fun i j=>((hA i j).contDiffAt (hO.mem_nhds hx)).of_le (by simp))
    (fun i j=>((hB i j).contDiffAt (hO.mem_nhds hx)).of_le (by simp))
  rw [hD] at Q
  let S := graphMetricDD A x u v*B x + graphMetricD A x u*graphMetricD B x v +
    graphMetricD A x v*graphMetricD B x u
  change 0=S+A x*graphMetricDD B x u v at Q
  have W : A x*graphMetricDD B x u v= -S := eq_neg_of_add_eq_zero_right Q.symm
  change graphMetricDD B x u v= -(B x*S)
  calc
    _ = (B x)*(A x*graphMetricDD B x u v) := by
      rw [←Matrix.mul_assoc,Matrix.nonsing_inv_mul (A x) (hInv x hx),Matrix.one_mul]
    _ = _ := by rw [W,Matrix.mul_neg]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_matrix_inverse_first
#print axioms EMClassification.Tod4.actualGraph_matrix_second_mul
#print axioms EMClassification.Tod4.actualGraph_matrix_inverse_second
