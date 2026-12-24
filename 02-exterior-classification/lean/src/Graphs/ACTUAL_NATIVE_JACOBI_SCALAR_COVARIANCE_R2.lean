import TOD4_GRAPH_ACTUAL_ZERO_LAPSE_NATIVE_LAPLACIAN_COVARIANCE_R2
import TOD4_GRAPH_ACTUAL_NORMAL_SHAPE_TWOTRACES_RECHART_R2
import TOD2_NORM_ACTUAL_RICCI_HAMILTONIAN_SLOTS

/-! The zero-lapse Jacobi equation is a scalar equation on the
same induced metric, and its two lower-order terms survive
the real non-affine spatial rechart. Neither a coordinate
Ricci diagonal nor a bare Euclidean Hessian is substituted. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix
open EMClassification.Tod3.SpinClifford EMClassification.Tod3.SwitchedFlux
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualGraph_same_native_and_intrinsic_laplacian
    (h : SpatialCov2) (q : SpaceModel→ℝ) (x : SpaceModel)
    (P : 0<(h x).det)
    (D : ∀ i j,DifferentiableAt ℝ (fun y=>h y i j) x)
    (S : ∀ᶠ y in 𝓝 x,(h y).transpose=h y)
    (qD : ∀ i,DifferentiableAt ℝ (fun y=>actualGraphNativeWrittenGradient h q y i) x) :
    actualGraphNativeWrittenLaplacian h q x=actualHorizontalIntrinsicLaplacian h q x := by
  let Z := actualGraphNativeWrittenGradient h q
  have E : Z=contactCoordinateRaised (actualHorizontalInverseMetric h) q := by
    funext y i
    unfold Z actualGraphNativeWrittenGradient contactCoordinateRaised Matrix.mulVec dotProduct
    simp only [actualHorizontal_axes_same_as_intrinsic,normCutSpatialPartial,actualHorizontalInverseMetric]
  have H := actualHorizontal_density_divergence_true h Z x P D S qD
  simp_rw [actualHorizontal_axes_same_as_intrinsic] at H
  change actualSpatialCoordinateDivergence (actualNativeSpatialVolumeCurrent h Z) x=
    actualHorizontalChartDensity h x*actualHorizontalIntrinsicDivergence h Z x at H
  unfold actualGraphNativeWrittenLaplacian actualHorizontalIntrinsicLaplacian
  change actualSpatialCoordinateDivergence (actualNativeSpatialVolumeCurrent h Z) x /
    actualHorizontalChartDensity h x=actualHorizontalIntrinsicDivergence h
      (contactCoordinateRaised (actualHorizontalInverseMetric h) q) x
  rw [H,←E]
  exact mul_div_cancel_left₀ _ (Real.sqrt_pos.2 P).ne'

def actualGraphSameNormalRicci
    (G : Cov2) (j n : SpaceModel→SpaceTimeModel) (x : SpaceModel) : ℝ :=
  ∑ i : Ix4,∑ k : Ix4,n x i*ricci G (j x) i k*n x k

theorem actualGraph_normal_Ricci_value_independent_of_spatial_frame
    (G : Cov2) (j n : SpaceModel→SpaceTimeModel) (x : SpaceModel)
    (e : Ix4→SpaceTimeModel) (E : e 0=n x) :
    normActualHamiltonianRicci G (j x) e 0 0=actualGraphSameNormalRicci G j n x := by
  unfold normActualHamiltonianRicci normFramePullMat normFrameRows actualGraphSameNormalRicci
  change (∑ k : Ix4,(∑ i : Ix4,e 0 i*ricci G (j x) i k)*e 0 k)=_
  rw [E]
  simp_rw [Finset.sum_mul]
  exact Finset.sum_comm

theorem actualGraph_normal_pair_lapse_and_Ricci_rechart
    (G : Cov2) (j n : SpaceModel→SpaceTimeModel) (T : SpaceTimeModel→SpaceTimeModel)
    (F : SpaceModel→SpaceModel) (x : SpaceModel) :
    -chartB G ((j∘F) x) ((n∘F) x) (T ((j∘F) x))=
      -chartB G (j (F x)) (n (F x)) (T (j (F x))) ∧
    actualGraphSameNormalRicci G (j∘F) (n∘F) x=actualGraphSameNormalRicci G j n (F x) :=
  ⟨rfl,rfl⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_same_native_and_intrinsic_laplacian
#print axioms EMClassification.Tod4.actualGraph_normal_Ricci_value_independent_of_spatial_frame
#print axioms EMClassification.Tod4.actualGraph_normal_pair_lapse_and_Ricci_rechart