import integration_tod3.RestActualSpatialSectionPhysicalSign
import integration_tod3.RestActualOriginalGraphTimeShear
import integration_tod3.StationaryActualAffineChartTensor

/-! The augmented section frame is the ordinary Jacobian of an
actual stationary product parametrization. Invertibility is
therefore read from the same physical chart, not imposed as a
new positivity property of a spatial matrix. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function Tod4 SpinClifford ChartCovariance Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {M S Y : Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace Y]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
variable {H : ClassificationInput (M:=M) (S:=S)} {A : ActualSpatialMetricAtlas Y} {ι : Y→M}

theorem RestActualSpatialSectionCoordinates.frame_reads_actual_stationary_chart
    (P : RestActualSpatialSectionCoordinates A ι H.outside) (p : Y) (y : SpaceModel)
    (hy : y∈(A.chart p).target) (f : SpaceTimeModel→SpaceTimeModel)
    (hf : DifferentiableAt ℝ f (restTimeWrittenSlice 0 y))
    (slice : P.read p=ᶠ[𝓝 y](f ∘ restTimeWrittenSlice 0))
    (flow : (fun t : ℝ=>f (restTimeWrittenSlice 0 y+t • eAxis 0))=ᶠ[𝓝 0]
      (fun t=>chartWrittenFlow H.flow (P.anchor p) (t,f (restTimeWrittenSlice 0 y)))) :
    P.frameAt p y=actualChartJacobian f (restTimeWrittenSlice 0 y) := by
  let z := restTimeWrittenSlice 0 y
  have fy : P.read p y=f z := slice.eq_of_nhds
  have S : fderiv ℝ (P.read p) y=(fderiv ℝ f z).comp restSpatialToSpaceTime :=
    ((hf.hasFDerivAt.comp y (rest_time_written_slice_hasFDerivAt 0 y)).congr_of_eventuallyEq slice).fderiv
  have T : fderiv ℝ f z (eAxis 0)=writtenGenerator H.flow (P.anchor p) (f z) :=
    actual_affine_chart_time_is_original H (P.anchor p) f z hf (fy ▸ (P.read_mem hy).1) flow
  ext a i
  rw [actual_axis_jacobian f z hf]
  refine Fin.cases ?_ (fun j=>?_) i
  · change writtenGenerator H.flow (P.anchor p) (P.read p y) a=(fderiv ℝ f z (eAxis 0)) a
    rw [fy,T]
  · change fderiv ℝ (P.read p) y (endUnitAxis j) a=(fderiv ℝ f z (eAxis j.succ)) a
    rw [S,ContinuousLinearMap.comp_apply]
    have E : restSpatialToSpaceTime (endUnitAxis j)=eAxis j.succ := by
      apply PiLp.ext
      intro i
      refine Fin.cases ?_ (fun k=>?_) i
      · change 0=(eAxis j.succ) 0
        simp [eAxis,Ne.symm (Fin.succ_ne_zero j)]
      · change endUnitAxis j k=(eAxis j.succ) k.succ
        simp [endUnitAxis,eAxis,eq_comm]
    rw [E]

theorem RestActualSpatialSectionCoordinates.ambient_frame_rank_from_physical_inverse
    (P : RestActualSpatialSectionCoordinates A ι H.outside) (p : Y) (y : SpaceModel)
    (hy : y∈(A.chart p).target) (f g : SpaceTimeModel→SpaceTimeModel)
    (hf : DifferentiableAt ℝ f (restTimeWrittenSlice 0 y))
    (hg : DifferentiableAt ℝ g (f (restTimeWrittenSlice 0 y)))
    (inverse : g ∘ f=ᶠ[𝓝 (restTimeWrittenSlice 0 y)] id)
    (slice : P.read p=ᶠ[𝓝 y](f ∘ restTimeWrittenSlice 0))
    (flow : (fun t : ℝ=>f (restTimeWrittenSlice 0 y+t • eAxis 0))=ᶠ[𝓝 0]
      (fun t=>chartWrittenFlow H.flow (P.anchor p) (t,f (restTimeWrittenSlice 0 y)))) :
    (P.frameAt p y).det≠0 := by
  let z := restTimeWrittenSlice 0 y
  rw [P.frame_reads_actual_stationary_chart p y hy f hf slice flow]
  have d := (hg.hasFDerivAt.comp z hf.hasFDerivAt)
  have K := (d.congr_of_eventuallyEq inverse.symm).fderiv
  rw [fderiv_id] at K
  have E : (writtenCoordMatrix (fderiv ℝ g (f z))).det*(writtenCoordMatrix (fderiv ℝ f z)).det=1 := by
    have T := congrArg (fun L : SpaceTimeModel→L[ℝ]SpaceTimeModel=>(writtenCoordMatrix L).det) K
    rw [writtenCoordMatrix_mul,Matrix.det_mul,writtenCoordMatrix_id,Matrix.det_one] at T
    exact T.symm
  have J : actualChartJacobian f z=writtenCoordMatrix (fderiv ℝ f z) := by
    ext i j
    rw [actual_axis_jacobian f z hf]
    rfl
  rw [J]
  intro no
  rw [no,mul_zero] at E
  exact zero_ne_one E

#print axioms RestActualSpatialSectionCoordinates.frame_reads_actual_stationary_chart
#print axioms RestActualSpatialSectionCoordinates.ambient_frame_rank_from_physical_inverse
end
end EMClassification.Tod3.RestHarmonic
