import TOD4_GRAPH_ACTUAL_NATIVE_JACOBI_SCALAR_COVARIANCE_R2
import integration_tod3.StationaryActualGenericChartMetric

/-! Smoothness of the actual three-dimensional Christoffels and
actual volume-weighted gradient needed when returning the
normal-chart equation to the same original section. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix
open EMClassification.Tod3.SpinClifford EMClassification.Tod3.SwitchedFlux
open scoped Topology ContDiff BigOperators
noncomputable section

private theorem actualGraph_spatial_smooth_fin_sum
    {I V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (O : Set SpaceModel) (s : Finset I) (f : I→SpaceModel→V)
    (D : ∀ i∈s,ContDiffOn ℝ ∞ (f i) O) :
    ContDiffOn ℝ ∞ (fun y=>∑ i∈s,f i y) O := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (contDiffOn_const (c:=(0:V)))
  | insert i s H R =>
    simp only [Finset.sum_insert H]
    exact (D i (Finset.mem_insert_self _ _)).add
      (R (fun j J=>D j (Finset.mem_insert_of_mem J)))

theorem actualGraph_native_spatial_connection_smooth
    (h : SpatialCov2) (O : Set SpaceModel) (Oo : IsOpen O)
    (hC : ∀ i k,ContDiffOn ℝ ∞ (fun y=>h y i k) O)
    (hD : ∀ y∈O,(h y).det≠0) (a b : SpaceModel) :
    ContDiffOn ℝ ∞ (fun y=>normCutIntrinsicGamma h y a b) O := by
  have D (a : SpaceModel) (i k : Ix3) :
      ContDiffOn ℝ ∞ (fun y=>endMatrixDiff h y a i k) O := by
    change ContDiffOn ℝ ∞ (fun y=>fderiv ℝ (fun z=>h z i k) y a) O
    exact ((hC i k).fderiv_of_isOpen Oo (by simp)).clm_apply contDiffOn_const
  have pair (c u v : SpaceModel) :
      ContDiffOn ℝ ∞ (fun y=>endMatrixPair (endMatrixDiff h y c) u v) O := by
    unfold endMatrixPair
    apply actualGraph_spatial_smooth_fin_sum
    intro i _
    apply actualGraph_spatial_smooth_fin_sum
    intro k _
    exact ((D c i k).mul contDiffOn_const).mul contDiffOn_const
  have S (k : Ix3) : ContDiffOn ℝ ∞ (fun y=>normCutKoszulCov h y a b k) O :=
    (((pair a b (endUnitAxis k)).add (pair b a (endUnitAxis k))).sub
      (pair (endUnitAxis k) a b)).div contDiffOn_const (fun _ _=>by norm_num)
  let V := fun y i=>((h y)⁻¹).mulVec (normCutKoszulCov h y a b) i
  have VC (i : Ix3) : ContDiffOn ℝ ∞ (fun y=>V y i) O := by
    unfold V Matrix.mulVec dotProduct
    apply actualGraph_spatial_smooth_fin_sum
    intro k _
    exact (actualMatrix_inverse_coefficient_contDiffOn O h hC hD i k).mul (S k)
  have E : (fun y=>normCutIntrinsicGamma h y a b)=(fun y=>∑ i : Ix3,V y i • endUnitAxis i) := by
    funext y
    exact (sum_smul_endUnitAxis (normCutIntrinsicGamma h y a b)).symm
  rw [E]
  exact actualGraph_spatial_smooth_fin_sum O Finset.univ _ (fun i _=>(VC i).smul contDiffOn_const)

theorem actualGraph_native_same_raised_gradient_and_current_smooth
    (h : SpatialCov2) (q : SpaceModel→ℝ) (O : Set SpaceModel) (Oo : IsOpen O)
    (hC : ∀ i k,ContDiffOn ℝ ∞ (fun y=>h y i k) O)
    (hP : ∀ y∈O,0<(h y).det) (qC : ContDiffOn ℝ ∞ q O) :
    (∀ i,ContDiffOn ℝ ∞ (fun y=>actualGraphNativeWrittenGradient h q y i) O) ∧
      ∀ i,ContDiffOn ℝ ∞ (fun y=>actualNativeSpatialVolumeCurrent h
        (actualGraphNativeWrittenGradient h q) y i) O := by
  have I := actualMatrix_inverse_coefficient_contDiffOn O h hC (fun x X=>(hP x X).ne')
  have D (i : Ix3) : ContDiffOn ℝ ∞ (fun y=>normCutSpatialPartial q y i) O :=
    (qC.fderiv_of_isOpen Oo (by simp)).clm_apply contDiffOn_const
  have V (i : Ix3) : ContDiffOn ℝ ∞ (fun y=>actualGraphNativeWrittenGradient h q y i) O := by
    unfold actualGraphNativeWrittenGradient Matrix.mulVec dotProduct
    exact actualGraph_spatial_smooth_fin_sum O Finset.univ _ (fun k _=>(I i k).mul (D k))
  have ρ : ContDiffOn ℝ ∞ (actualHorizontalChartDensity h) O :=
    (actualMatrix_det_contDiffOn O h hC).sqrt (fun x X=>(hP x X).ne')
  exact ⟨V,fun i=>ρ.mul (V i)⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_native_spatial_connection_smooth
#print axioms EMClassification.Tod4.actualGraph_native_same_raised_gradient_and_current_smooth
