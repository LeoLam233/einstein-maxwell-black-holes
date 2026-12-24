import integration_tod3.RestActualNativeSectionAmbientFrame
import integration_tod3.RestActualSpatialSectionFrameRank

/-! Native transversality is read from an actual local stationary
product map and its actual inverse around the chosen point.
There is no global ambient chart condition on the spatial end. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 790000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem rest_mass_actual_native_section_frame_is_true_product_Jacobian
    (H : ClassificationInput (M:=M) (S:=S)) (s : SpaceModel→M) (a : M) (y : SpaceModel)
    (f : SpaceTimeModel→SpaceTimeModel) (hf : DifferentiableAt ℝ f (restTimeWrittenSlice 0 y))
    (source : s y∈(extChartAt STModel a).source)
    (read : ((extChartAt STModel a) ∘ s)=ᶠ[𝓝 y](f ∘ restTimeWrittenSlice 0))
    (flow : (fun t : ℝ=>f (restTimeWrittenSlice 0 y+t • eAxis 0))=ᶠ[𝓝 0]
      (fun t=>chartWrittenFlow H.flow a (t,f (restTimeWrittenSlice 0 y)))) :
    restMassActualNativeSectionAmbientFrame H s a y=actualChartJacobian f (restTimeWrittenSlice 0 y) := by
  let e := extChartAt STModel a
  let z := restTimeWrittenSlice 0 y
  have F : e (s y)=f z := read.eq_of_nhds
  have S : fderiv ℝ (e ∘ s) y=(fderiv ℝ f z).comp restSpatialToSpaceTime :=
    ((hf.hasFDerivAt.comp y (rest_time_written_slice_hasFDerivAt 0 y)).congr_of_eventuallyEq read).fderiv
  have T : fderiv ℝ f z (eAxis 0)=writtenGenerator H.flow a (f z) :=
    actual_affine_chart_time_is_original H a f z hf (F ▸ e.map_source source) flow
  ext i j
  rw [actual_axis_jacobian f z hf]
  refine Fin.cases ?_ (fun j=>?_) j
  · change writtenGenerator H.flow a (e (s y)) i=(fderiv ℝ f z (eAxis 0)) i
    rw [F,T]
  · change fderiv ℝ (e ∘ s) y (endUnitAxis j) i=(fderiv ℝ f z (eAxis j.succ)) i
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

theorem rest_mass_actual_native_section_frame_rank_from_true_local_inverse
    (H : ClassificationInput (M:=M) (S:=S)) (s : SpaceModel→M) (a : M) (y : SpaceModel)
    (f g : SpaceTimeModel→SpaceTimeModel) (hf : DifferentiableAt ℝ f (restTimeWrittenSlice 0 y))
    (hg : DifferentiableAt ℝ g (f (restTimeWrittenSlice 0 y)))
    (inverse : g ∘ f=ᶠ[𝓝 (restTimeWrittenSlice 0 y)] id)
    (source : s y∈(extChartAt STModel a).source)
    (read : ((extChartAt STModel a) ∘ s)=ᶠ[𝓝 y](f ∘ restTimeWrittenSlice 0))
    (flow : (fun t : ℝ=>f (restTimeWrittenSlice 0 y+t • eAxis 0))=ᶠ[𝓝 0]
      (fun t=>chartWrittenFlow H.flow a (t,f (restTimeWrittenSlice 0 y)))) :
    (restMassActualNativeSectionAmbientFrame H s a y).det≠0 := by
  let z := restTimeWrittenSlice 0 y
  rw [rest_mass_actual_native_section_frame_is_true_product_Jacobian H s a y f hf source read flow]
  have d := hg.hasFDerivAt.comp z hf.hasFDerivAt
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

#print axioms rest_mass_actual_native_section_frame_is_true_product_Jacobian
#print axioms rest_mass_actual_native_section_frame_rank_from_true_local_inverse
end
end EMClassification.Tod3.RestHarmonic
