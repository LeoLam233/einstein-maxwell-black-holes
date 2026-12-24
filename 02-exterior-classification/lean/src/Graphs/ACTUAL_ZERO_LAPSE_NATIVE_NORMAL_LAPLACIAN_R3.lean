import TOD4_GRAPH_ACTUAL_LAPSE_STRICT_MAXIMUM_SOURCE_R4
import TOD4_GRAPH_ACTUAL_ZERO_LAPSE_PAIR_TRACE_SPLIT

/-! True inverse-metric contractions at a written normal point:
the actual connection trace and the first inverse-metric jets
vanish, leaving precisely the written diagonal derivatives.
The same fact serves the differentiated maximal trace in Codazzi. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualGraph_normal_chart_same_inverse_row_derivative
    (I : SpaceModel→Matrix Ix3 Ix3 ℝ) (K : SpaceModel→Ix3→ℝ)
    (x u : SpaceModel) (i : Ix3)
    (atI : I x=1)
    (DI : ∀ j,DifferentiableAt ℝ (fun y=>I y i j) x)
    (DI0 : ∀ j,fderiv ℝ (fun y=>I y i j) x u=0)
    (DK : ∀ j,DifferentiableAt ℝ (fun y=>K y j) x) :
    fderiv ℝ (fun y=>∑ j : Ix3,I y i j*K y j) x u=
      fderiv ℝ (fun y=>K y i) x u := by
  have d (j : Ix3) : DifferentiableAt ℝ (fun y=>I y i j*K y j) x := (DI j).mul (DK j)
  rw [fderiv_fun_sum (u:=(Finset.univ : Finset Ix3)) (fun j _=>d j),_root_.sum_apply]
  have Z (j : Ix3) :
      fderiv ℝ (fun y=>I y i j*K y j) x u=
      (if i=j then (1:ℝ) else 0)*fderiv ℝ (fun y=>K y j) x u := by
    have D' : HasFDerivAt (fun y=>I y i j*K y j)
      (I x i j • (fderiv ℝ (fun y=>K y j) x)+K x j • (fderiv ℝ (fun y=>I y i j) x)) x :=
      (DI j).hasFDerivAt.mul (DK j).hasFDerivAt
    rw [D'.fderiv]
    simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,DI0,atI,Matrix.one_apply,mul_zero,add_zero]
  simp_rw [Z,ite_mul,one_mul,zero_mul]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]

theorem actualGraph_normal_chart_maximal_trace_derivative_zero
    (I B : SpaceModel→Matrix Ix3 Ix3 ℝ) (x u : SpaceModel)
    (atI : I x=1)
    (DI : ∀ i j,DifferentiableAt ℝ (fun y=>I y i j) x)
    (DI0 : ∀ i j,fderiv ℝ (fun y=>I y i j) x u=0)
    (DB : ∀ i j,DifferentiableAt ℝ (fun y=>B y i j) x)
    (maximal : (fun y=>∑ i : Ix3,∑ j : Ix3,I y i j*B y i j)=ᶠ[𝓝 x] fun _=>(0:ℝ)) :
    ∑ i : Ix3,fderiv ℝ (fun y=>B y i i) x u=0 := by
  have Hd (i : Ix3) : DifferentiableAt ℝ (fun y=>∑ j : Ix3,I y i j*B y i j) x :=
    DifferentiableAt.fun_sum (fun j _=>(DI i j).mul (DB i j))
  have H : fderiv ℝ (fun y=>∑ i : Ix3,∑ j : Ix3,I y i j*B y i j) x=
      fderiv ℝ (fun _ : SpaceModel=>(0:ℝ)) x := maximal.fderiv_eq
  rw [fderiv_fun_sum (u:=(Finset.univ : Finset Ix3)) (fun i _=>Hd i)] at H
  have Hr := congrArg (fun L : SpaceModel→L[ℝ]ℝ=>L u) H
  rw [_root_.sum_apply,(hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) x).fderiv,_root_.zero_apply] at Hr
  have O (i : Ix3) : fderiv ℝ (fun y=>∑ j : Ix3,I y i j*B y i j) x u=
      fderiv ℝ (fun y=>B y i i) x u :=
    actualGraph_normal_chart_same_inverse_row_derivative I (fun y j=>B y i j)
      x u i atI (DI i) (DI0 i) (DB i)
  simpa only [O] using Hr

theorem actualGraph_normal_chart_laplacian_is_same_physical_diagonal_hessian
    (h : SpatialCov2) (f : SpaceModel→ℝ) (x : SpaceModel)
    (I : actualHorizontalInverseMetric h x=1)
    (DH : ∀ i j,DifferentiableAt ℝ (fun y=>actualHorizontalInverseMetric h y i j) x)
    (D0 : ∀ i j,fderiv ℝ (fun y=>actualHorizontalInverseMetric h y i j) x (endUnitAxis i)=0)
    (F : ∀ j,DifferentiableAt ℝ (fun y=>fderiv ℝ f y (endUnitAxis j)) x)
    (Γ : ∀ i j,normCutIntrinsicGamma h x (endUnitAxis i) (endUnitAxis j) i=0) :
    actualHorizontalIntrinsicLaplacian h f x=
      ∑ i : Ix3,fderiv ℝ (fun y=>fderiv ℝ f y (endUnitAxis i)) x (endUnitAxis i) := by
  unfold actualHorizontalIntrinsicLaplacian actualHorizontalIntrinsicDivergence normCutSpatialPartial
  simp only [Γ,zero_mul,Finset.sum_const_zero,add_zero]
  apply Finset.sum_congr rfl
  intro i _
  unfold contactCoordinateRaised
  simp only [actualHorizontal_axes_same_as_intrinsic]
  exact actualGraph_normal_chart_same_inverse_row_derivative (actualHorizontalInverseMetric h)
    (fun y j=>fderiv ℝ f y (endUnitAxis j)) x (endUnitAxis i) i I (DH i) (D0 i) F

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_normal_chart_same_inverse_row_derivative
#print axioms EMClassification.Tod4.actualGraph_normal_chart_maximal_trace_derivative_zero
#print axioms EMClassification.Tod4.actualGraph_normal_chart_laplacian_is_same_physical_diagonal_hessian
