import integration_tod3.RestActualSameGraphLapseOuterFlux
import integration_tod3.StationaryActualTimeChartBasis

/-! Same actual adapted spacetime coordinates for all original graph translates:
the physical point is (t+v(x),x), and its true Jacobian is the graph shear. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function Tod4 SpinClifford ChartCovariance StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

def restActualGraphProjection : SpaceTimeModel →L[ℝ] SpaceModel :=
  (ContinuousLinearMap.snd ℝ ℝ SpaceModel).comp actualAxisRepack.toContinuousLinearMap

theorem rest_actual_graph_projection_reads (z : SpaceTimeModel) (i : Ix3) :
    restActualGraphProjection z i=z i.succ := rfl

theorem rest_actual_graph_projection_axis0 :
    restActualGraphProjection (eAxis 0)=0 := by
  apply PiLp.ext
  intro i
  rw [rest_actual_graph_projection_reads]
  change (if i.succ=(0:Ix4) then (1:ℝ) else 0)=0
  simp

theorem rest_actual_graph_projection_axes (i : Ix3) :
    restActualGraphProjection (eAxis i.succ)=endUnitAxis i := by
  apply PiLp.ext
  intro j
  rw [rest_actual_graph_projection_reads]
  change (if j.succ=i.succ then (1:ℝ) else 0)=(if i=j then 1 else 0)
  simp only [Fin.succ_inj,eq_comm]

theorem rest_actual_graph_projection_slice (t : ℝ) (x : SpaceModel) :
    restActualGraphProjection (restTimeWrittenSlice t x)=x := by
  apply PiLp.ext
  intro i
  rw [rest_actual_graph_projection_reads,(rest_time_written_slice_reads t x i).2]

def restActualGraphTimeShear (v : SpaceModel→ℝ) (z : SpaceTimeModel) : SpaceTimeModel :=
  z+(v (restActualGraphProjection z)) • eAxis 0

theorem rest_actual_graph_time_shear_really_translates (v : SpaceModel→ℝ)
    (t : ℝ) (x : SpaceModel) :
    restActualGraphTimeShear v (restTimeWrittenSlice t x)=restTimeWrittenSlice (t+v x) x := by
  unfold restActualGraphTimeShear
  rw [rest_actual_graph_projection_slice]
  unfold restTimeWrittenSlice
  rw [add_smul]
  abel

theorem rest_actual_graph_time_shear_smooth (v : SpaceModel→ℝ) (S : Set SpaceModel)
    (h : ContDiffOn ℝ ∞ v S) :
    ContDiffOn ℝ ∞ (restActualGraphTimeShear v) (restActualGraphProjection ⁻¹' S) := by
  unfold restActualGraphTimeShear
  exact contDiffOn_id.add ((h.comp restActualGraphProjection.contDiff.contDiffOn (fun _ hy=>hy)).smul
    contDiffOn_const)

theorem rest_actual_graph_time_shear_true_Jacobian (v : SpaceModel→ℝ) (z : SpaceTimeModel)
    (hv : DifferentiableAt ℝ v (restActualGraphProjection z)) :
    actualChartJacobian (restActualGraphTimeShear v) z=
      normRestStationaryShear (fun i=>normCutSpatialPartial v (restActualGraphProjection z) i) := by
  let P := restActualGraphProjection
  let vd := (fderiv ℝ v (P z)).comp P
  have h := hv.hasFDerivAt.comp z P.hasFDerivAt
  have E0 : (fun y=>restActualGraphTimeShear v y 0)=(fun y=>y 0+v (P y)) := by
    funext y
    change y 0+v (P y)*(1:ℝ)=_
    rw [mul_one]
  have ES (i : Ix3) :
      (fun y=>restActualGraphTimeShear v y i.succ)=(fun y : SpaceTimeModel=>y i.succ) := by
    funext y
    change y i.succ+v (P y)*(if i.succ=(0:Ix4) then (1:ℝ) else 0)=_
    simp
  have D0 : HasFDerivAt (fun y : SpaceTimeModel=>y 0+v (P y)) (axisRead 0+vd) z :=
    (axisRead 0).hasFDerivAt.add h
  ext a b
  refine Fin.cases ?_ (fun i=>?_) a
  · change chartPartial (fun y=>restActualGraphTimeShear v y 0) z b=_
    unfold chartPartial
    rw [E0,D0.fderiv]
    refine Fin.cases ?_ (fun j=>?_) b
    · change (axisRead 0) (eAxis 0)+(fderiv ℝ v (P z)) (P (eAxis 0))=1
      rw [show P (eAxis 0)=0 from rest_actual_graph_projection_axis0,map_zero,add_zero]
      rfl
    · change (axisRead 0) (eAxis j.succ)+(fderiv ℝ v (P z)) (P (eAxis j.succ))=
        normCutSpatialPartial v (P z) j
      rw [show P (eAxis j.succ)=endUnitAxis j from rest_actual_graph_projection_axes j]
      have H : (axisRead 0) (eAxis j.succ)=0 := by
        change (if (0:Ix4)=j.succ then (1:ℝ) else 0)=0
        rw [ite_eq_right (Fin.succ_ne_zero j).symm]
      rw [H,zero_add]
      rfl
  · change chartPartial (fun y=>restActualGraphTimeShear v y i.succ) z b=_
    unfold chartPartial
    rw [ES i]
    change fderiv ℝ (axisRead i.succ) z (eAxis b)=_
    rw [(axisRead i.succ).hasFDerivAt.fderiv]
    refine Fin.cases ?_ (fun j=>?_) b
    · change (if i.succ=(0:Ix4) then (1:ℝ) else 0)=0
      simp
    · change (if i.succ=j.succ then (1:ℝ) else 0)=(1:Matrix Ix3 Ix3 ℝ) i j
      simp [Matrix.one_apply]

theorem rest_actual_graph_original_metric_constant_along_true_time_fiber
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V) (x : SpaceModel)
    (a b : ℝ) (S : ∀ t∈Set.uIcc a b,restTimeWrittenSlice t x∈V) :
    C.metric (restTimeWrittenSlice b x)=C.metric (restTimeWrittenSlice a x) := by
  ext i j
  let u := fun t=>C.metric (restTimeWrittenSlice t x) i j
  have D (t : ℝ) (ht : t∈Set.uIcc a b) :
      HasFDerivAt u (0:ℝ→L[ℝ]ℝ) t := by
    let z := restTimeWrittenSlice t x
    let F := fun y=>C.metric y i j
    have fd : DifferentiableAt ℝ F z :=
      (((C.metricSmooth i j) z (S t ht)).contDiffAt (C.isOpen.mem_nhds (S t ht))).differentiableAt (by simp)
    have H := ((hasDerivAt_id' t).smul_const (eAxis 0)).add_const (restSpatialToSpaceTime x)
    have A : HasDerivAt (fun r=>restTimeWrittenSlice r x) (eAxis 0) t := by
      simpa only [restTimeWrittenSlice,one_smul] using H
    have d := fd.hasFDerivAt.comp_hasDerivAt t A
    have h0 : fderiv ℝ F z (eAxis 0)=0 := C.stationaryMetric z (S t ht) i j
    change HasDerivAt u (fderiv ℝ F z (eAxis 0)) t at d
    rw [h0] at d
    simpa using d.hasFDerivAt
  have bd (t : ℝ) (ht : t∈Set.uIcc a b) : ‖fderiv ℝ u t-(0:ℝ→L[ℝ]ℝ)‖≤0 := by
    rw [(D t ht).fderiv,sub_zero,norm_zero]
  have d := (convex_uIcc a b).norm_image_sub_le_of_norm_fderiv_le'
    (fun t ht=>(D t ht).differentiableAt) bd (left_mem_uIcc) (right_mem_uIcc)
  have H : ‖u b-u a‖≤0 := by simpa using d
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm H (norm_nonneg _)))

#print axioms rest_actual_graph_time_shear_really_translates
#print axioms rest_actual_graph_time_shear_smooth
#print axioms rest_actual_graph_time_shear_true_Jacobian
#print axioms rest_actual_graph_original_metric_constant_along_true_time_fiber
end
end EMClassification.Tod3.RestHarmonic
