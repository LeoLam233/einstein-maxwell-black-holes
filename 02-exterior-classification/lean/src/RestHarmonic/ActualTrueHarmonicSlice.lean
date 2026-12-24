import integration_tod3.RestActualWrittenHarmonicEinstein
import TOD4_SCHAUDER_ACTUAL_HESSIAN_FULL_TRACE_L2_R2

/-! Slot-preserving inclusion of the original affine stationary
slice into the written spacetime chart. All radial Cauchy data
are in this actual chart, not a second chosen Cartesian field. -/
namespace EMClassification.Tod3.RestHarmonic
open Filter Set Tod4
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

def restSpatialToSpaceTimeLinear : SpaceModel→ₗ[ℝ] SpaceTimeModel where
  toFun x := WithLp.toLp 2 (Fin.cons 0 (fun i : Ix3=>x i))
  map_add' x y := by
    apply PiLp.ext
    intro i
    refine Fin.cases ?_ (fun j=>?_) i
    · change (0:ℝ)=0+0
      simp
    · rfl
  map_smul' r x := by
    apply PiLp.ext
    intro i
    refine Fin.cases ?_ (fun j=>?_) i
    · change (0:ℝ)=r*0
      simp
    · rfl

def restSpatialToSpaceTime : SpaceModel→L[ℝ]SpaceTimeModel :=
  restSpatialToSpaceTimeLinear.toContinuousLinearMap

def restTimeWrittenSlice (s : ℝ) (y : SpaceModel) : SpaceTimeModel :=
  s • eAxis 0+restSpatialToSpaceTime y

theorem rest_spatial_to_true_axes (k : Ix3) :
    restSpatialToSpaceTime (endUnitAxis k)=eAxis k.succ := by
  apply PiLp.ext
  intro i
  refine Fin.cases ?_ (fun j=>?_) i
  · change (0:ℝ)=(if (0:Ix4)=k.succ then 1 else 0)
    split
    · rename_i h
      exact False.elim (Fin.succ_ne_zero k h.symm)
    · rfl
  · change (if k=j then (1:ℝ) else 0)=(if j.succ=k.succ then 1 else 0)
    simp only [Fin.succ_inj,eq_comm]

theorem rest_time_written_slice_reads (s : ℝ) (y : SpaceModel) (i : Ix3) :
    restTimeWrittenSlice s y 0=s ∧ restTimeWrittenSlice s y i.succ=y i := by
  constructor
  · change s*(1:ℝ)+0=s
    ring
  · change s*(if i.succ=(0:Ix4) then (1:ℝ) else 0)+y i=y i
    simp

theorem rest_time_written_slice_hasFDerivAt (s : ℝ) (x : SpaceModel) :
    HasFDerivAt (restTimeWrittenSlice s) restSpatialToSpaceTime x :=
  restSpatialToSpaceTime.hasFDerivAt.const_add _

theorem rest_actual_on_same_slice_spatial_derivative
    (f : SpaceTimeModel→ℝ) (s : ℝ) (x : SpaceModel)
    (h : DifferentiableAt ℝ f (restTimeWrittenSlice s x)) (k : Ix3) :
    graphDir (endUnitAxis k) (fun y=>f (restTimeWrittenSlice s y)) x=
      chartPartial f (restTimeWrittenSlice s x) k.succ := by
  have D := h.hasFDerivAt.comp x (rest_time_written_slice_hasFDerivAt s x)
  change HasFDerivAt (fun y=>f (restTimeWrittenSlice s y)) _ x at D
  unfold graphDir chartPartial
  rw [D.fderiv,ContinuousLinearMap.comp_apply,rest_spatial_to_true_axes]

theorem rest_actual_cut_field_same_spatial_derivative
    (f : SpaceTimeModel→ℝ) (W : SpaceModel→ℝ) (c s : ℝ) (x : SpaceModel)
    (h : DifferentiableAt ℝ f (restTimeWrittenSlice s x))
    (e : W=ᶠ[𝓝 x] (fun y=>f (restTimeWrittenSlice s y)-c)) (k : Ix3) :
    graphDir (endUnitAxis k) W x=chartPartial f (restTimeWrittenSlice s x) k.succ := by
  have D := h.hasFDerivAt.comp x (rest_time_written_slice_hasFDerivAt s x)
  change HasFDerivAt (fun y=>f (restTimeWrittenSlice s y)) _ x at D
  have G := (D.sub (hasFDerivAt_const c x)).fderiv
  change fderiv ℝ (fun y=>f (restTimeWrittenSlice s y)-c) x=_ at G
  unfold graphDir
  rw [e.fderiv_eq]
  change fderiv ℝ (fun y=>f (restTimeWrittenSlice s y)-c) x (endUnitAxis k)=_
  rw [G,sub_zero,ContinuousLinearMap.comp_apply,rest_spatial_to_true_axes]
  rfl

#print axioms rest_spatial_to_true_axes
#print axioms rest_time_written_slice_reads
#print axioms rest_actual_cut_field_same_spatial_derivative
end
end EMClassification.Tod3.RestHarmonic
