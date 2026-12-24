import integration_tod3.RestActualPhysicalSphereFluxLimits
import integration_tod3.RestActualExteriorDivergenceTest

/-! The exact angular charge vectors are genuinely divergence-free
on the common stationary cut. Both fields use the original same
orientation; the magnetic current is not a second PDE solution. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric MeasureTheory Tod4 SpinClifford ChartCovariance StationaryRicci Recovery
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

theorem rest_actual_same_Hodge_twoform_smooth_on_written_chart
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V) (m : Bool) (a b : Ix4) :
    ContDiffOn ℝ ∞ (fun z=>C.twoForm m z a b) V := by
  cases m
  · exact C.fieldSmooth a b
  · let g := C.metric
    let F := C.faraday
    have det := actualMatrix_det_contDiffOn V g C.metricSmooth
    have root : ContDiffOn ℝ ∞ (fun z=>Real.sqrt (-(g z).det)) V :=
      det.neg.sqrt (fun z hz=>neg_ne_zero.mpr (C.negativeDet z hz).ne)
    have iv (i j : Ix4) : ContDiffOn ℝ ∞ (fun y=>(g y)⁻¹ i j) V :=
      actualMatrix_inverse_coefficient_contDiffOn V g C.metricSmooth
        (fun y hy=>(C.negativeDet y hy).ne) i j
    have raise (i j : Ix4) : ContDiffOn ℝ ∞ (fun y=>raiseTwo g F y i j) V := by
      unfold raiseTwo
      exact ContDiffOn.sum (fun a _=>ContDiffOn.sum (fun b _=>((iv i a).mul (iv j b)).mul (C.fieldSmooth a b)))
    change ContDiffOn ℝ ∞ (fun y=>C.orientation*hodgeTwo g F y a b) V
    apply ContDiffOn.mul contDiffOn_const
    unfold hodgeTwo
    exact (root.div_const 2).mul (ContDiffOn.sum (fun i _=>ContDiffOn.sum
      (fun j _=>contDiffOn_const.mul (raise i j))))

theorem rest_actual_same_Hodge_twoform_closed_on_written_chart
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V) (m : Bool)
    (z : SpaceTimeModel) (hz : z∈V) (a b c : Ix4) :
    exteriorDerivative (C.twoForm m) z a b c=0 := by
  cases m
  · exact (C.physical z hz).2.1 a b c
  · let g := C.metric
    let F := C.faraday
    let σ := C.orientation
    have E (i j k : Ix4) :
        chartPartial (fun y=>C.twoForm true y j k) z i=σ*chartPartial (fun y=>hodgeTwo g F y j k) z i :=
      actual_partial_const_mul σ _ z i (actual_hodge_chartSlot_differentiable g F V C.isOpen
        C.metricSmooth C.fieldSmooth C.negativeDet z hz j k)
    unfold exteriorDerivative
    rw [E,E,E,←mul_add,←mul_add]
    exact mul_eq_zero.mpr (Or.inr ((C.physical z hz).2.2 a b c))

def restActualCyclicCutCurrent (B : Cov2) (τ σ : ℝ) (i : Ix3) (x : SpaceModel) : ℝ :=
  σ*restActualCyclicSpatial B (restTimeWrittenSlice τ x) i

theorem rest_actual_same_cut_true_cyclic_divergence
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V) (m : Bool)
    (τ : ℝ) (x : SpaceModel) (hx : restTimeWrittenSlice τ x∈V) :
    (∑ i : Ix3,normCutSpatialPartial (restActualCyclicCutCurrent (C.twoForm m) τ C.orientation i) x i)=0 := by
  let z := restTimeWrittenSlice τ x
  let σ := C.orientation
  let B := C.twoForm m
  have p (i a b : Ix3) :
      normCutSpatialPartial (fun y=>σ*B (restTimeWrittenSlice τ y) a.succ b.succ) x i=
        σ*chartPartial (fun y=>B y a.succ b.succ) z i.succ := by
    have D : DifferentiableAt ℝ (fun y=>B y a.succ b.succ) z :=
      (((rest_actual_same_Hodge_twoform_smooth_on_written_chart C m a.succ b.succ) z hx).contDiffAt
        (C.isOpen.mem_nhds hx)).differentiableAt (by simp)
    have E := rest_actual_on_same_slice_spatial_derivative (fun y=>σ*B y a.succ b.succ) τ x (D.const_mul σ) i
    calc
      _=chartPartial (fun y=>σ*B y a.succ b.succ) z i.succ := E
      _=_ := actual_partial_const_mul σ _ _ _ D
  have F := rest_actual_same_Hodge_twoform_closed_on_written_chart C m z hx 1 2 3
  unfold exteriorDerivative at F
  rw [Fin.sum_univ_three]
  change normCutSpatialPartial (fun y=>σ*B (restTimeWrittenSlice τ y) (Fin.succ (1:Ix3)) (Fin.succ (2:Ix3))) x 0+
      normCutSpatialPartial (fun y=>σ*B (restTimeWrittenSlice τ y) (Fin.succ (2:Ix3)) (Fin.succ (0:Ix3))) x 1+
      normCutSpatialPartial (fun y=>σ*B (restTimeWrittenSlice τ y) (Fin.succ (0:Ix3)) (Fin.succ (1:Ix3))) x 2=0
  rw [p 0 1 2,p 1 2 0,p 2 0 1,←mul_add,←mul_add]
  exact mul_eq_zero.mpr (Or.inr F)

theorem rest_actual_same_cut_cyclic_current_C1
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V) (m : Bool)
    (τ : ℝ) (x : SpaceModel) (hx : restTimeWrittenSlice τ x∈V) (i : Ix3) :
    ContDiffAt ℝ 1 (restActualCyclicCutCurrent (C.twoForm m) τ C.orientation i) x := by
  let B := C.twoForm m
  have p (a b : Ix4) : ContDiffAt ℝ 1 (fun y=>C.orientation*B (restTimeWrittenSlice τ y) a b) x := by
    have D := ((rest_actual_same_Hodge_twoform_smooth_on_written_chart C m a b) _ hx).contDiffAt
      (C.isOpen.mem_nhds hx)
    have ψ : ContDiffAt ℝ ∞ (restTimeWrittenSlice τ) x :=
      (contDiff_const.add restSpatialToSpaceTime.contDiff).contDiffAt
    exact (contDiffAt_const.mul (D.comp x ψ)).of_le (by simp)
  fin_cases i
  · exact p 2 3
  · exact p 3 1
  · exact p 1 2

#print axioms rest_actual_same_Hodge_twoform_smooth_on_written_chart
#print axioms rest_actual_same_Hodge_twoform_closed_on_written_chart
#print axioms rest_actual_same_cut_true_cyclic_divergence
#print axioms rest_actual_same_cut_cyclic_current_C1
end
end EMClassification.Tod3.RestHarmonic
