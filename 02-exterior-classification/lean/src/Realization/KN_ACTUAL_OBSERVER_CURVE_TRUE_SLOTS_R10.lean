
import TOD2_REALIZATION_KN_ACTUAL_BL_NATIVE_PHYSICAL_METRIC_R7
import TOD2_REALIZATION_KN_ACTUAL_GLOBAL_AXIAL_ROTATION

/-! The observer is the derivative of a genuine native KN exterior
curve, with its own radius and initial point fixed. The Cartesian
sphere velocities are differentiated without excluding the poles. -/
namespace EMClassification.KNConverse
open Set Filter Function
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false

def knActualBLObserverCurve (P:Parameters) (x:KNExteriorCarrier P) (s:ℝ) : KNExteriorCarrier P :=
  let w0:=horizonShift P x.2.1.val (actualAxisSquare x.2.2.val)
  (x.1+s,x.2.1,knRotateUnitDirection (w0*s) x.2.2)

theorem kn_actual_BL_observer_curve_starts_at_same_original_point
    (P:Parameters) (x:KNExteriorCarrier P) : knActualBLObserverCurve P x 0=x := by
  simp [knActualBLObserverCurve,kn_actual_unit_direction_rotation_zero]

theorem kn_actual_BL_observer_curve_read_native_real_derivatives
    (P:Parameters) (x:KNExteriorCarrier P) :
    let J:=knActualBLObserverSlots P x.2.1.val x.2.2.val
    ∀ i:Fin 5,HasDerivAt (knExteriorGenuineObservations P i∘knActualBLObserverCurve P x)
      (knActualNativeObservable J.1.1 J.1.2 J.2 i) 0 := by
  intro J i
  let w0:=horizonShift P x.2.1.val (actualAxisSquare x.2.2.val)
  let n:=x.2.2.val
  have a : HasDerivAt (fun s:ℝ=>w0*s) w0 0 := by
    simpa only [id_eq,mul_one] using ((hasDerivAt_id (0:ℝ)).const_mul w0)
  have s : HasDerivAt (fun t:ℝ=>Real.sin (w0*t)) w0 0 := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (w0*0)).comp (0:ℝ) a
  have c : HasDerivAt (fun t:ℝ=>Real.cos (w0*t)) 0 0 := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos (w0*0)).comp (0:ℝ) a
  refine Fin.cases ?_ (fun j=>?_) i
  · exact (hasDerivAt_id (0:ℝ)).const_add x.1
  refine Fin.cases (hasDerivAt_const 0 x.2.1.val) (fun k=>?_) j
  fin_cases k
  · change HasDerivAt (fun t=>Real.cos (w0*t)*n 0-Real.sin (w0*t)*n 1) (w0*(-n 1)) 0
    have D := (c.mul_const (n 0)).sub (s.mul_const (n 1))
    have D' : HasDerivAt ((fun y:ℝ=>Real.cos (w0*y)*n 0)-(fun y=>Real.sin (w0*y)*n 1)) (w0*(-n 1)) 0 := by
      apply D.congr_deriv
      ring
    exact D'.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun _=>rfl))
  · change HasDerivAt (fun t=>Real.sin (w0*t)*n 0+Real.cos (w0*t)*n 1) (w0*n 0) 0
    have D := (s.mul_const (n 0)).add (c.mul_const (n 1))
    have D' : HasDerivAt ((fun y:ℝ=>Real.sin (w0*y)*n 0)+(fun y=>Real.cos (w0*y)*n 1)) (w0*n 0) 0 := by
      apply D.congr_deriv
      ring
    exact D'.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun _=>rfl))
  · change HasDerivAt (fun _:ℝ=>n 2) (w0*0) 0
    simpa only [mul_zero] using hasDerivAt_const (0:ℝ) (n 2)

section
variable (P:Parameters) [ChartedSpace SpaceTimeModel (KNExteriorCarrier P)]

def knActualNativeBLObserver (x:KNExteriorCarrier P) : TVec x :=
  velocity (knActualBLObserverCurve P x) 0

theorem kn_actual_manifold_BL_observer_has_its_own_true_slots
    (x:KNExteriorCarrier P)
    (C:MDifferentiableAt RModel STModel (knActualBLObserverCurve P x) 0)
    (D:∀ i:Fin 5,MDifferentiableAt STModel RModel (knExteriorGenuineObservations P i) x) :
    knActualNativeBLVelocity P x (knActualNativeBLObserver P x)=
      knActualBLObserverSlots P x.2.1.val x.2.2.val := by
  let c:=knActualBLObserverCurve P x
  let V:=knActualNativeBLObserver P x
  let J:=knActualNativeBLVelocity P x V
  let W:=knActualBLObserverSlots P x.2.1.val x.2.2.val
  have cx : c 0=x := kn_actual_BL_observer_curve_starts_at_same_original_point P x
  have R (i:Fin 5) : knActualNativeObservable J.1.1 J.1.2 J.2 i=
      knActualNativeObservable W.1.1 W.1.2 W.2 i := by
    have DD : MDifferentiableAt STModel RModel (knExteriorGenuineObservations P i) (c 0) := cx.symm ▸ D i
    have h := actual_manifold_observable_along_same_piece_has_chart_derivative c
      (knExteriorGenuineObservations P i) 0 C DD
    have E := (kn_actual_BL_observer_curve_read_native_real_derivatives P x i).deriv
    have F := h.deriv
    change deriv (knExteriorGenuineObservations P i∘c) 0=knActualNativeObservable W.1.1 W.1.2 W.2 i at E
    change deriv (knExteriorGenuineObservations P i∘c) 0=
      mfderiv STModel RModel (knExteriorGenuineObservations P i) (c 0) V at F
    rw [cx] at F
    rw [(kn_actual_full_native_velocity_reads_true_scalar_differentials P x V).2.2.2 i]
    exact F.symm.trans E
  exact Prod.ext (Prod.ext (R 0) (R 1)) (funext (fun i=>R i.succ.succ))

end
end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_BL_observer_curve_starts_at_same_original_point
#print axioms EMClassification.KNConverse.kn_actual_BL_observer_curve_read_native_real_derivatives
#print axioms EMClassification.KNConverse.kn_actual_manifold_BL_observer_has_its_own_true_slots
