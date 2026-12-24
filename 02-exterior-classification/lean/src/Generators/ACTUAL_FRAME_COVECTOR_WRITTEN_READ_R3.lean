import GEODESIC_ACTUAL_NORMAL_STATION

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]

/-- Actual chart writing of the covector that fixes the screen
representative of the normalized original generator. -/
def horizonFrameWrittenCovector (lam : (x : M) → TVec x →L[ℝ] ℝ)
    (p : M) (z : SpaceTimeModel) : SpaceTimeModel →L[ℝ] ℝ :=
  let e := extChartAt STModel p
  (lam (e.symm z)).comp (mfderiv STModel STModel e.symm z)

def horizonFrameWrittenGenerator (L : (x : M) → TVec x)
    (p : M) (z : SpaceTimeModel) : SpaceTimeModel :=
  let e := extChartAt STModel p
  chartForward p (e.symm z) (L (e.symm z))

theorem horizon_frame_written_covector_physical_read
    (lam : (x : M) → TVec x →L[ℝ] ℝ)
    (p x : M) (hx : x ∈ (extChartAt STModel p).source) (u : TVec x) :
    horizonFrameWrittenCovector lam p (extChartAt STModel p x) (chartForward p x u) =
      lam x u := by
  let e := extChartAt STModel p
  have h : e.symm (e x) = x := e.left_inv hx
  change lam (e.symm (e x)) (chartBackward p x (chartForward p x u)) = lam x u
  rw [chartBackward_forward p x hx u,h]

omit [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M] in
theorem horizon_frame_written_generator_physical_read
    (L : (x : M) → TVec x) (p x : M) (hx : x ∈ (extChartAt STModel p).source) :
    horizonFrameWrittenGenerator L p (extChartAt STModel p x) = chartForward p x (L x) := by
  let e := extChartAt STModel p
  change chartForward p (e.symm (e x)) (L (e.symm (e x))) = chartForward p x (L x)
  rw [e.left_inv hx]

theorem horizon_frame_written_constraint
    (lam : (x : M) → TVec x →L[ℝ] ℝ) (L : (x : M) → TVec x)
    (p x : M) (hx : x ∈ (extChartAt STModel p).source) :
    horizonFrameWrittenCovector lam p (extChartAt STModel p x)
      (horizonFrameWrittenGenerator L p (extChartAt STModel p x)) = lam x (L x) := by
  rw [horizon_frame_written_generator_physical_read L p x hx,
    horizon_frame_written_covector_physical_read lam p x hx]

end
end EMClassification
#print axioms EMClassification.horizon_frame_written_covector_physical_read
#print axioms EMClassification.horizon_frame_written_generator_physical_read
#print axioms EMClassification.horizon_frame_written_constraint
