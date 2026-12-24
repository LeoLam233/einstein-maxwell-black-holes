import TOD4_TOD5_GRAPH_ACTUAL_ORIGINAL_ORBIT_NEAR_FLAT_MATRIX_POSITIVE_CHAMBER_R4
import TOD4_GRAPH_ACTUAL_OUTER_SEMANTIC_SAME_WEAK_PRESSURE_HEIGHT_R2
import TOD2_NORM_AF_MATRIX_R5

open Set Filter Function Metric Matrix
open scoped Topology Matrix ContDiff BigOperators
namespace EMClassification.Tod4
noncomputable section

/-- The covariant stationary four-metric at the flat AF end in the standard Cartesian chart. -/
def c30rAFMinkowski : Matrix Ix4 Ix4 ℝ :=
  diagonal (fun i => if i=0 then -1 else 1)

theorem c30r_AFMinkowski_det : c30rAFMinkowski.det= -1 := by
  rw [c30rAFMinkowski,Matrix.det_diagonal,Fin.prod_univ_succ]
  simp

theorem c30r_AFMinkowski_inv : c30rAFMinkowski⁻¹=c30rAFMinkowski := by
  have d : c30rAFMinkowski.det≠0 := by rw [c30r_AFMinkowski_det]; norm_num
  have t : c30rAFMinkowski*c30rAFMinkowski=1 := by
    rw [c30rAFMinkowski,Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i=j
    · subst j
      by_cases k : i=0 <;> simp [Matrix.diagonal_apply,Matrix.one_apply,k]
    · simp [Matrix.diagonal_apply,Matrix.one_apply,h]
  calc
    _ = c30rAFMinkowski⁻¹*(c30rAFMinkowski*c30rAFMinkowski) := by rw [t,Matrix.mul_one]
    _ = _ := by rw [←mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr d),Matrix.one_mul]

/-- One spacetime-matrix neighborhood works for all truncated annuli and all graph
slopes. The input is the actual *covariant* metric, not a bound on a candidate inverse. -/
theorem c30r_covariant_AF_flat_neighborhood :
    ∃ ε>0, ∀ G : Matrix Ix4 Ix4 ℝ, dist (fun i j => G i j) (fun i j => c30rAFMinkowski i j) ≤ ε →
      G.det∈Ioo (-2:ℝ) (-1/2) ∧ G 0 0 < -1/2 ∧
      ∀ i j,|G⁻¹ i j-c30rAFMinkowski i j|<1/6 := by
  let A := Ix4 → Ix4 → ℝ
  let e : A := fun i j => c30rAFMinkowski i j
  let Γ : A → Matrix Ix4 Ix4 ℝ := Matrix.of
  let d : A → ℝ := fun x=>(Γ x).det
  have g (i j : Ix4) : ContDiff ℝ ∞ (fun x : A => Γ x i j) := by
    exact ((ContinuousLinearMap.proj j : (Ix4→ℝ)→L[ℝ]ℝ).comp
      (ContinuousLinearMap.proj i : A→L[ℝ](Ix4→ℝ))).contDiff
  have ge : Γ e=c30rAFMinkowski := Matrix.ext (fun _ _=>rfl)
  have de : d e= -1 := by change (Γ e).det = -1; rw [ge,c30r_AFMinkowski_det]
  have cd : Continuous d := (contDiffOn_univ.mp
    (actualMatrix_det_contDiffOn univ Γ (fun i j=>(g i j).contDiffOn))).continuous
  let O := {x : A | d x<0}
  have oO : IsOpen O := isOpen_lt cd continuous_const
  have eo : e∈O := by change d e<0; linarith only [de]
  have D : ∀ᶠ x in 𝓝 e, d x∈Ioo (-2:ℝ) (-1/2) := by
    apply cd.continuousAt.tendsto.eventually
    apply isOpen_Ioo.mem_nhds
    rw [de]; constructor <;> norm_num
  have g00 : Γ e 0 0= -1 := by rw [ge]; simp [c30rAFMinkowski]
  have Z : ∀ᶠ x in 𝓝 e,Γ x 0 0 < -1/2 := by
    have t : Γ e 0 0 < -1/2 := by rw [g00]; norm_num
    exact ((g 0 0).continuous.continuousAt (x:=e)).tendsto.eventually (Iio_mem_nhds t)
  have inv (i j : Ix4) : ∀ᶠ x in 𝓝 e, |(Γ x)⁻¹ i j - c30rAFMinkowski i j|<1/6 := by
    let f : A→ℝ := fun x=>(Γ x)⁻¹ i j
    have hf : ContDiffOn ℝ ∞ f O := actualMatrix_inverse_coefficient_contDiffOn O Γ
      (fun a b=>(g a b).contDiffOn) (fun x hx=>(show d x<0 from hx).ne) i j
    have hf0 : f e = c30rAFMinkowski i j := by dsimp only [f]; rw [ge,c30r_AFMinkowski_inv]
    have NN := (hf.continuousOn.continuousAt (oO.mem_nhds eo)).tendsto.eventually
      (ball_mem_nhds (f e) (by norm_num : (0:ℝ)<1/6))
    filter_upwards [NN] with x hx
    change |f x-c30rAFMinkowski i j|<1/6
    simpa only [Metric.mem_ball, Real.dist_eq, hf0] using hx
  have I : ∀ᶠ x in 𝓝 e,∀ i j,|(Γ x)⁻¹ i j-c30rAFMinkowski i j|<1/6 :=
    Filter.eventually_all.mpr (fun i=>Filter.eventually_all.mpr (inv i))
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp (D.and (Z.and I))
  refine ⟨r/2,by positivity,fun G hG=>?_⟩
  exact h (hG.trans_lt (by linarith))

/-- In a common AF neighborhood the mixed inverse column is of the *fast* order
of the covariant mixed column. A crude bound on the inverse would lose one power
of r here and would not be square integrable on three-dimensional annuli. -/
theorem c30r_covariant_mixed_column_retains_fast_decay
    (G : Matrix Ix4 Ix4 ℝ) (D : G.det≠0) (tt : G 0 0< -1/2)
    (qsp : ∀ i j : Ix3,|G⁻¹ i.succ j.succ| ≤ 2)
    (a : ℝ) (ha : 0≤a) (mix : ∀ i : Ix3, |G i.succ 0|≤a) :
    ∀ i : Ix3, |G⁻¹ i.succ 0| ≤ 12*a := by
  have m : G⁻¹ * G=1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr D)
  intro i
  have col := congrArg (fun A : Matrix Ix4 Ix4 ℝ => A i.succ 0) m
  change (G⁻¹ * G) i.succ 0 = (1:Matrix Ix4 Ix4 ℝ) i.succ 0 at col
  rw [Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply_ne (Fin.succ_ne_zero i)] at col
  have q : |G⁻¹ i.succ 0| * |G 0 0| ≤ 6*a := by
    rw [←abs_mul,show G⁻¹ i.succ 0 * G 0 0 = -(∑ j : Ix3,G⁻¹ i.succ j.succ * G j.succ 0) by linarith only [col], abs_neg]
    calc
      _ ≤ ∑ j : Ix3, |G⁻¹ i.succ j.succ * G j.succ 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Ix3, (2:ℝ)*a := Finset.sum_le_sum (fun j _=>by
        rw [abs_mul]; exact mul_le_mul (qsp i j) (mix j) (abs_nonneg _) (by norm_num))
      _ = 6*a := by simp; ring
  have lb : 1/2≤|G 0 0| := (by linarith only [tt,neg_le_abs (G 0 0)])
  have e := (mul_le_mul_of_nonneg_left lb (abs_nonneg (G⁻¹ i.succ 0))).trans q
  linarith only [e]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30r_covariant_AF_flat_neighborhood
#print axioms EMClassification.Tod4.c30r_covariant_mixed_column_retains_fast_decay
