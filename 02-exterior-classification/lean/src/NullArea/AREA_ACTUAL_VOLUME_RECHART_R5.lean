import NULL_AREA_VOLUME_PULLBACK
import NULL_AREA_ACTUAL_WEIGHTED_DIVERGENCE_R3
import RAY_ACTUAL_PHASE_JET_R2
import DOC_ACTUAL_CHART_CENTER_TENSOR_R3

open Set Filter Function
open scoped Topology Manifold BigOperators
namespace EMClassification
noncomputable section

def fluxTransferMatrix (L : SpaceTimeModel →L[ℝ] SpaceTimeModel) : Matrix Ix4 Ix4 ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun Ix4 ℝ).toBasis
    (EuclideanSpace.basisFun Ix4 ℝ).toBasis L.toLinearMap

theorem fluxTransferMatrix_apply (L : SpaceTimeModel →L[ℝ] SpaceTimeModel) (a b : Ix4) :
    fluxTransferMatrix L a b = L (eAxis b) a := by
  rw [fluxTransferMatrix,LinearMap.toMatrix_apply]
  simp only [eAxis_eq_orthonormalBasis]
  rfl

theorem fluxTransferMatrix_det (L : SpaceTimeModel →L[ℝ] SpaceTimeModel) :
    (fluxTransferMatrix L).det = L.det :=
  LinearMap.det_toMatrix _ _

theorem fluxTransferMatrix_pair (G : Cov2) (z : SpaceTimeModel)
    (L : SpaceTimeModel →L[ℝ] SpaceTimeModel) (i j : Ix4) :
    ((fluxTransferMatrix L).transpose * G z * fluxTransferMatrix L) i j =
    chartB G z (L (eAxis i)) (L (eAxis j)) := by
  rw [chartB_eval]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,fluxTransferMatrix_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

set_option maxHeartbeats 800000 in
/-- The true unsigned Lorentz density satisfies the exact coordinate
Jacobian rule on every overlap of actual spacetime charts. -/
theorem ClassificationInput.chartVolume_rechart
    (H : ClassificationInput (M:=M) (S:=S)) {p q y : M}
    (hp : y ∈ (extChartAt STModel p).source)
    (hq : y ∈ (extChartAt STModel q).source) :
    let z := extChartAt STModel p y
    let z' := H.rechart p q z
    chartVolumeDensity (coordTensor H.g p) z =
      |(fderiv ℝ (H.rechart p q) z).det| * chartVolumeDensity (coordTensor H.g q) z' := by
  let z := extChartAt STModel p y
  let z' := H.rechart p q z
  let L := fderiv ℝ (H.rechart p q) z
  let G := coordTensor H.g p
  let G' := coordTensor H.g q
  have hm : G z = (fluxTransferMatrix L).transpose * G' z' * fluxTransferMatrix L := by
    ext i j
    rw [fluxTransferMatrix_pair,← chartB_axes G z i j]
    have hIso : WrittenIsometryAt G G' (H.rechart p q) z := H.rechart_iso hp hq
    exact (hIso.pair (eAxis i) (eAxis j)).symm
  change chartVolumeDensity G z = |L.det| * chartVolumeDensity G' z'
  unfold chartVolumeDensity
  rw [hm,chartVolume_pullback,fluxTransferMatrix_det]

end
end EMClassification
#print axioms EMClassification.fluxTransferMatrix_pair
#print axioms EMClassification.ClassificationInput.chartVolume_rechart
