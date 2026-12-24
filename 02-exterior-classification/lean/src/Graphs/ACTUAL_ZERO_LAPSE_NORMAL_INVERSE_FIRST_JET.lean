import TOD4_GRAPH_ACTUAL_ZERO_LAPSE_NATIVE_NORMAL_LAPLACIAN_R3
import GEODESIC_ACTUAL_MATRIX_INVERSE_REGULARITY_R2

/-! In the actual quadratic normal chart the vanishing metric
jet pays the inverse and Christoffel jets needed for the
genuine local Killing-Jacobi equation. No independent inverse
or compatibility field is introduced. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix Metric
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualGraph_normal_chart_produces_true_inverse_and_connection_traces
    (h : SpatialCov2) (O : Set SpaceModel) (o : IsOpen O) (x : SpaceModel) (X : x∈O)
    (hn : h x=1)
    (hc : ∀ i j,ContDiffOn ℝ ∞ (fun y=>h y i j) O)
    (hd : ∀ y∈O,(h y).det≠0)
    (hz : ∀ i j a,fderiv ℝ (fun y=>h y i j) x a=0) :
    actualHorizontalInverseMetric h x=1 ∧
    (∀ i j,DifferentiableAt ℝ (fun y=>actualHorizontalInverseMetric h y i j) x) ∧
    (∀ i j a,fderiv ℝ (fun y=>actualHorizontalInverseMetric h y i j) x a=0) ∧
    (∀ i j k,normCutIntrinsicGamma h x (endUnitAxis i) (endUnitAxis j) k=0) := by
  let I := actualHorizontalInverseMetric h
  have H : ∀ i j,DifferentiableAt ℝ (fun y=>h y i j) x :=
    fun i j=>((hc i j).contDiffAt (o.mem_nhds X)).differentiableAt (by simp)
  have hi (i j : Ix3) : DifferentiableAt ℝ (fun y=>I y i j) x :=
    ((actualMatrix_inverse_coefficient_contDiffOn O h hc hd i j).contDiffAt (o.mem_nhds X)).differentiableAt (by simp)
  have I₀ : I x=1 := by
    change (h x)⁻¹=1
    simp [hn]
  have z (i j : Ix3) (a : SpaceModel) : fderiv ℝ (fun y=>I y i j) x a=0 := by
    have e : (fun y=>∑ k : Ix3,h y i k*I y k j)=ᶠ[𝓝 x]
        (fun _ : SpaceModel=>(1:Matrix Ix3 Ix3 ℝ) i j) := by
      filter_upwards [o.eventually_mem X] with y Y
      change (h y*(h y)⁻¹) i j=(1:Matrix Ix3 Ix3 ℝ) i j
      rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hd y Y))]
    have d : fderiv ℝ (fun y=>∑ k : Ix3,h y i k*I y k j) x=
        fderiv ℝ (fun _ : SpaceModel=>(1:Matrix Ix3 Ix3 ℝ) i j) x := e.fderiv_eq
    have v := congrArg (fun L : SpaceModel→L[ℝ]ℝ=>L a) d
    rw [(hasFDerivAt_const (𝕜:=ℝ) ((1:Matrix Ix3 Ix3 ℝ) i j) x).fderiv,_root_.zero_apply] at v
    rwa [actualGraph_normal_chart_same_inverse_row_derivative h (fun y k=>I y k j)
      x a i hn (H i) (fun k=>hz i k a) (fun k=>hi k j)] at v
  refine ⟨I₀,hi,z,?_⟩
  intro i j k
  rw [norm_original_true_spatial_Christoffel_axes]
  simp only [normCutSpatialPartial,hz,add_zero,sub_zero,zero_div,mul_zero,Finset.sum_const_zero]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_normal_chart_produces_true_inverse_and_connection_traces
