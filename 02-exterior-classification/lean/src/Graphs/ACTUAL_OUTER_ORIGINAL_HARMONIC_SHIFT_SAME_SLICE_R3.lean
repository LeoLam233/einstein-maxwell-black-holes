import integration_tod3.RestActualHarmonicOrbitShiftExact
import integration_tod3.StationaryActualTimeChartBasis
import TOD4_GRAPH_ACTUAL_OUTER_HARMONIC_SHIFT_CANCELLATION_R3

/-! The original harmonic spacetime chart removes the actual
shift divergence on its own physical spatial slice. This
adapter uses the true selected time slice and the same
orbit metric and shift, not a second normalization. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix TopologicalSpace
open EMClassification.Tod3.RestHarmonic EMClassification.Tod3.ChartCovariance
open EMClassification.Tod3.StationaryRicci EMClassification.Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

def actualGraphOuterTimeSlice (t : ℝ) (x : SpaceModel) : SpaceTimeModel :=
  actualAxisRepack.symm (t,x)

theorem actualGraph_outer_same_time_slice_directional
    (t : ℝ) (v : SpaceTimeModel→ℝ) (x : SpaceModel) (i : Ix3)
    (V : DifferentiableAt ℝ v (actualGraphOuterTimeSlice t x)) :
    normCutSpatialPartial (v∘actualGraphOuterTimeSlice t) x i=
      chartPartial v (actualGraphOuterTimeSlice t x) i.succ := by
  let L := actualAxisRepack.symm.toContinuousLinearMap.comp
    ((0 : SpaceModel→L[ℝ]ℝ).prod (ContinuousLinearMap.id ℝ SpaceModel))
  have r : HasFDerivAt (actualGraphOuterTimeSlice t) L x := by
    have H := actualAxisRepack.symm.toContinuousLinearMap.hasFDerivAt.comp x
      ((hasFDerivAt_const (𝕜:=ℝ) t x).prodMk (hasFDerivAt_id (𝕜:=ℝ) x))
    exact H
  have e : L (endUnitAxis i)=eAxis i.succ := by
    change actualAxisRepack.symm (0,endUnitAxis i)=eAxis i.succ
    apply PiLp.ext
    intro j
    refine Fin.cases ?_ (fun k=>?_) j
    · change (0:ℝ)=(if 0=i.succ then 1 else 0)
      rw [ite_eq_right (Fin.succ_ne_zero i).symm]
    · change (endUnitAxis i) k=(if k.succ=i.succ then 1 else 0)
      by_cases eq : i=k <;> simp [endUnitAxis,eq,eq_comm]
  unfold normCutSpatialPartial chartPartial
  rw [(V.hasFDerivAt.comp x r).fderiv,ContinuousLinearMap.comp_apply,e]

set_option maxHeartbeats 1700000 in
theorem actualGraph_original_harmonic_shift_divergence_zero_on_same_slice
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V) (t : ℝ) (x : SpaceModel)
    (hx : actualGraphOuterTimeSlice t x∈V) :
    let γ := restActualPhysicalOrbitMetric C.metric ∘ actualGraphOuterTimeSlice t
    let θ := restActualPhysicalOrbitShift C.metric ∘ actualGraphOuterTimeSlice t
    actualHorizontalIntrinsicDivergence γ (actualGraphOuterRaisedShift γ θ) x=0 := by
  intro γ θ
  let S := actualGraphOuterTimeSlice t
  let g := restActualPhysicalOrbitMetric C.metric
  let q := restActualPhysicalOrbitShift C.metric
  let U := actualGraphOuterRaisedShift γ θ
  let Z := fun y i=>∑ j : Ix3,((g y)⁻¹) i j*q y j
  let D := fun y=>Real.sqrt (g y).det
  have P (y : SpaceTimeModel) (hy : y∈V) : 0<(g y).det :=
    rest_actual_same_orbit_metric_determinant_positive C.metric y (neg_pos.mpr (C.timelike y hy))
      (C.negativeDet y hy) (C.symmetric y)
  have gC (i j : Ix3) : ContDiffOn ℝ ∞ (fun y=>g y i j) V := by
    change ContDiffOn ℝ ∞ (fun y=>-(C.metric y 0 0)*C.metric y i.succ j.succ+
      C.metric y 0 i.succ*C.metric y 0 j.succ) V
    exact ((C.metricSmooth 0 0).neg.mul (C.metricSmooth i.succ j.succ)).add
      ((C.metricSmooth 0 i.succ).mul (C.metricSmooth 0 j.succ))
  have qC (j : Ix3) : ContDiffOn ℝ ∞ (fun y=>q y j) V := by
    change ContDiffOn ℝ ∞ (fun y=>-(C.metric y 0 j.succ)/(-(C.metric y 0 0))) V
    exact ((C.metricSmooth 0 j.succ).neg.div (C.metricSmooth 0 0).neg
      (fun y hy=>neg_ne_zero.mpr (C.timelike y hy).ne))
  have Zc (i : Ix3) : ContDiffOn ℝ ∞ (fun y=>Z y i) V := by
    have B (j : Ix3) : ContDiffOn ℝ ∞ (fun y=>((g y)⁻¹) i j*q y j) V :=
      (actualMatrix_inverse_coefficient_contDiffOn V g gC (fun y hy=>(P y hy).ne') i j).mul (qC j)
    simpa only [Z,Fin.sum_univ_three] using ((B 0).add (B 1)).add (B 2)
  have Dc : ContDiffOn ℝ ∞ D V :=
    (actualMatrix_det_contDiffOn V g gC).sqrt (fun y hy=>(P y hy).ne')
  have Sd : DifferentiableAt ℝ S x := by
    exact (actualAxisRepack.symm.differentiableAt.comp x
      (differentiableAt_const t |>.prodMk differentiableAt_id))
  have hD (i j : Ix3) : DifferentiableAt ℝ (fun y=>γ y i j) x :=
    (((gC i j).contDiffAt (C.isOpen.mem_nhds hx)).differentiableAt (by simp)).comp x Sd
  have hU (i : Ix3) : DifferentiableAt ℝ (fun y=>U y i) x :=
    (((Zc i).contDiffAt (C.isOpen.mem_nhds hx)).differentiableAt (by simp)).comp x Sd
  have hsym : ∀ᶠ y in 𝓝 x,(γ y).transpose=γ y := by
    apply Eventually.of_forall
    intro y
    ext i j
    have H := congrArg (fun M : Matrix Ix4 Ix4 ℝ=>M j.succ i.succ) (C.symmetric (S y))
    change -(C.metric (S y) 0 0)*C.metric (S y) j.succ i.succ+
      C.metric (S y) 0 j.succ*C.metric (S y) 0 i.succ =
        -(C.metric (S y) 0 0)*C.metric (S y) i.succ j.succ+
          C.metric (S y) 0 i.succ*C.metric (S y) 0 j.succ
    change C.metric (S y) i.succ j.succ=C.metric (S y) j.succ i.succ at H
    rw [H]
    ring
  have row (i : Ix3) :
      fderiv ℝ (fun y=>actualHorizontalChartDensity γ y*U y i) x (horizontalSpatialAxis i)=
        chartPartial (fun y=>D y*Z y i) (S x) i.succ := by
    rw [actualHorizontal_axes_same_as_intrinsic]
    exact actualGraph_outer_same_time_slice_directional t _ x i
      ((((Dc.mul (Zc i)).contDiffAt (C.isOpen.mem_nhds hx)).differentiableAt (by simp)))
  have H := actualHorizontal_density_divergence_true γ U x (P _ hx) hD hsym hU
  simp_rw [row] at H
  have N := rest_actual_exact_harmonic_time_removes_actual_orbit_shift_divergence C (S x) hx
  change (D (S x))⁻¹*(∑ i : Ix3,chartPartial (fun y=>D y*Z y i) (S x) i.succ)=0 at N
  have D0 : 0<D (S x) := Real.sqrt_pos.mpr (P _ hx)
  have Z0 := (mul_eq_zero.mp N).resolve_left (inv_ne_zero D0.ne')
  rw [Z0] at H
  change actualHorizontalIntrinsicDivergence γ U x=0
  exact (mul_eq_zero.mp H.symm).resolve_left D0.ne'

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_outer_same_time_slice_directional
#print axioms EMClassification.Tod4.actualGraph_original_harmonic_shift_divergence_zero_on_same_slice