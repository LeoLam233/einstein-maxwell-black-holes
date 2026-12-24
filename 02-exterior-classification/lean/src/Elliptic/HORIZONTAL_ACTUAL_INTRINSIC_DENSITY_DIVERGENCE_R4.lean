import TOD4_HORIZONTAL_ACTUAL_DENSITY_JACOBI_R3
import TOD2_NORM_SPATIAL_CHRISTOFFEL
import TOD4_HORIZONTAL_CONTACT_ACTUAL_ROUGH_LOG_R7

/-! The exact quotient-density divergence uses the same actual
three-dimensional Levi-Civita connection as the Gauss/cut proofs. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section

def actualHorizontalChartDensity (h : SpatialCov2) (x : SpaceModel) : ℝ :=
  Real.sqrt (h x).det

def actualHorizontalRaisedMetricDirectional
    (h : SpatialCov2) (x : SpaceModel) (k : Ix3) : Matrix Ix3 Ix3 ℝ :=
  let D : Matrix Ix3 Ix3 ℝ := fun i j=>normCutSpatialPartial (fun y=>h y i j) x k
  (h x)⁻¹*D

def actualHorizontalIntrinsicDivergence
    (h : SpatialCov2) (Z : SpaceModel→Ix3→ℝ) (x : SpaceModel) : ℝ :=
  ∑ i : Ix3,(normCutSpatialPartial (fun y=>Z y i) x i+
    ∑ k : Ix3,normCutIntrinsicGamma h x (endUnitAxis i) (endUnitAxis k) i * Z x k)

theorem actualHorizontal_axes_same_as_intrinsic (i : Ix3) :
    horizontalSpatialAxis i=endUnitAxis i := by
  apply PiLp.ext
  intro k
  change (if k=i then (1:ℝ) else 0)=(if i=k then (1:ℝ) else 0)
  by_cases h : i=k <;> simp [h,eq_comm]

theorem actualHorizontal_intrinsic_trace_from_metric_derivative
    (h : SpatialCov2) (x : SpaceModel) (k : Ix3)
    (hs : ∀ᶠ y in 𝓝 x,(h y).transpose=h y) :
    (∑ i : Ix3,normCutIntrinsicGamma h x (endUnitAxis i) (endUnitAxis k) i)=
      (1/2)*(∑ i : Ix3,actualHorizontalRaisedMetricDirectional h x k i i) := by
  let g := (h x)⁻¹
  let D := fun i j k=>normCutSpatialPartial (fun y=>h y i j) x k
  have hs₀ : (h x).transpose=h x := hs.self_of_nhds
  have symmetric (i j : Ix3) : g i j=g j i := by
    have Q := congrArg (fun m : Matrix Ix3 Ix3 ℝ=>m j i)
      (show g.transpose=g by rw [show g=(h x)⁻¹ from rfl,Matrix.transpose_nonsing_inv,hs₀])
    exact Q
  have dSym (i j l : Ix3) : D i j l=D j i l := by
    have hy : (fun y=>h y i j)=ᶠ[𝓝 x] fun y=>h y j i := by
      filter_upwards [hs] with y hy
      exact congrArg (fun m : Matrix Ix3 Ix3 ℝ=>m j i) hy
    exact congrArg (fun L : SpaceModel→L[ℝ]ℝ=>L (endUnitAxis l)) hy.fderiv_eq
  have cancel : (∑ i : Ix3,∑ j : Ix3,g i j*D k j i)=∑ i : Ix3,∑ j : Ix3,g i j*D i k j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [symmetric j i,dSym k i]
  simp_rw [norm_original_true_spatial_Christoffel_axes]
  change (∑ i : Ix3,∑ j : Ix3,g i j*(D k j i+D i j k-D i k j)/2)=_
  simp_rw [mul_sub,mul_add,sub_div,add_div,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ←Finset.sum_div,cancel]
  have md : (∑ i : Ix3,actualHorizontalRaisedMetricDirectional h x k i i) =
      ∑ i : Ix3,∑ j : Ix3,g i j*D i j k := by
    apply Finset.sum_congr rfl
    intro i _
    let L : Matrix Ix3 Ix3 ℝ := fun p q=>D p q k
    change (g*L) i i=∑ j : Ix3,g i j*D i j k
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j _
    change g i j*D j i k=g i j*D i j k
    rw [dSym]
  rw [md]
  ring

theorem actualHorizontal_density_chart_partial
    (h : SpatialCov2) (x : SpaceModel) (k : Ix3) (hx : 0<(h x).det)
    (hD : ∀ i j,DifferentiableAt ℝ (fun y=>h y i j) x) :
    DifferentiableAt ℝ (actualHorizontalChartDensity h) x ∧
      normCutSpatialPartial (actualHorizontalChartDensity h) x k=
        (actualHorizontalChartDensity h x/2)*
          (∑ i : Ix3,actualHorizontalRaisedMetricDirectional h x k i i) := by
  let P := fun t=>h (normCutLine x (endUnitAxis k) t)
  let D : Matrix Ix3 Ix3 ℝ := fun i j=>normCutSpatialPartial (fun y=>h y i j) x k
  have P₀ : P 0=h x := by simp [P,normCutLine]
  have pD (i j : Ix3) : HasDerivAt (fun t=>P t i j) (D i j) 0 :=
    norm_cut_line_derivative (fun y=>h y i j) (A:=endUnitAxis k) (hD i j)
  let δ := fun y => (h y).det
  have Dt : DifferentiableAt ℝ δ x := by
    let f (i j : Ix3) (y : SpaceModel) : ℝ := h y i j
    have T (i j k l m n : Ix3) : DifferentiableAt ℝ (fun y=>f i j y*f k l y*f m n y) x :=
      ((hD i j).mul (hD k l)).mul (hD m n)
    have hPoly := ((((T 0 0 1 1 2 2).sub (T 0 0 1 2 2 1)).sub (T 0 1 1 0 2 2)).add
      (T 0 1 1 2 2 0)).add (T 0 2 1 0 2 1) |>.sub (T 0 2 1 1 2 0)
    have E : δ=(fun y : SpaceModel => f 0 0 y * f 1 1 y * f 2 2 y - f 0 0 y * f 1 2 y * f 2 1 y -
        f 0 1 y * f 1 0 y * f 2 2 y + f 0 1 y * f 1 2 y * f 2 0 y + f 0 2 y * f 1 0 y * f 2 1 y -
        f 0 2 y * f 1 1 y * f 2 0 y) := funext (fun y=>Matrix.det_fin_three (h y))
    rw [E]
    exact hPoly
  have R : DifferentiableAt ℝ (actualHorizontalChartDensity h) x := Dt.sqrt hx.ne'
  refine ⟨R,?_⟩
  have H := actualHorizontal_density_three_Jacobi P D (by rwa [P₀]) pD
  rw [P₀] at H
  exact (norm_cut_line_derivative _ (A:=endUnitAxis k) R).unique H

theorem actualHorizontal_density_divergence_true
    (h : SpatialCov2) (Z : SpaceModel→Ix3→ℝ) (x : SpaceModel)
    (hx : 0<(h x).det) (hD : ∀ i j,DifferentiableAt ℝ (fun y=>h y i j) x)
    (hs : ∀ᶠ y in 𝓝 x,(h y).transpose=h y)
    (hZ : ∀ i,DifferentiableAt ℝ (fun y=>Z y i) x) :
    (∑ i : Ix3,fderiv ℝ (fun y=>actualHorizontalChartDensity h y*Z y i) x (horizontalSpatialAxis i))=
      actualHorizontalChartDensity h x*actualHorizontalIntrinsicDivergence h Z x := by
  let ρ := actualHorizontalChartDensity h
  let Γ := fun i k=>normCutIntrinsicGamma h x (endUnitAxis i) (endUnitAxis k) i
  let D := fun f i=>normCutSpatialPartial f x i
  have E (i : Ix3) : D ρ i=ρ x*(∑ j : Ix3,Γ j i) := by
    rw [show D ρ i=normCutSpatialPartial ρ x i from rfl,(actualHorizontal_density_chart_partial h x i hx hD).2]
    change _=ρ x*(∑ j : Ix3,normCutIntrinsicGamma h x (endUnitAxis j) (endUnitAxis i) j)
    rw [actualHorizontal_intrinsic_trace_from_metric_derivative h x i hs]
    ring
  have F (i : Ix3) :
      fderiv ℝ (fun y=>ρ y*Z y i) x (horizontalSpatialAxis i)=
        ρ x*D (fun y=>Z y i) i+(ρ x*(∑ j : Ix3,Γ j i))*Z x i := by
    have P := ((actualHorizontal_density_chart_partial h x i hx hD).1.hasFDerivAt.mul
      (hZ i).hasFDerivAt).fderiv
    rw [actualHorizontal_axes_same_as_intrinsic,show fderiv ℝ (fun y=>ρ y*Z y i) x=_ from P]
    simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul]
    change ρ x*D (fun y=>Z y i) i+Z x i*D ρ i=_
    rw [E]
    ring
  change (∑ i : Ix3,fderiv ℝ (fun y=>ρ y*Z y i) x (horizontalSpatialAxis i))=
    ρ x*(∑ i : Ix3,(D (fun y=>Z y i) i+∑ k : Ix3,Γ i k*Z x k))
  simp only [F,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm (f:=fun i j : Ix3=>ρ x*Γ j i*Z x i)]
  simp only [mul_add,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualHorizontal_intrinsic_trace_from_metric_derivative
#print axioms EMClassification.Tod4.actualHorizontal_density_chart_partial
#print axioms EMClassification.Tod4.actualHorizontal_density_divergence_true