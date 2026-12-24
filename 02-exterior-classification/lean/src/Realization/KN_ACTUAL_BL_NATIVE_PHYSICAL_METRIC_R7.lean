
import TOD2_REALIZATION_KN_ACTUAL_WHOLE_SPHERE_OBSERVER_CLOCK_R7
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_PRODUCT_OBSERVATIONS_R2
import TOD2_REALIZATION_ACTUAL_MANIFOLD_CLOCK_OBSERVABLE_GEOMETRY_R4

/-! The four-dimensional KN metric is written by composing the exact
five native scalar differential observations. Thus the causal rates
use the same actual tangent bilinear form, not an independent
coordinate velocity. This definition is regular at either pole. -/
namespace EMClassification.KNConverse
open Set Function
open scoped Manifold
noncomputable section
set_option autoImplicit false

variable (P:Parameters) [ChartedSpace SpaceTimeModel (KNExteriorCarrier P)]

def knActualNativeBLVelocity (x:KNExteriorCarrier P) : TVec x→L[ℝ]KNModelVelocity :=
  let D:=fun i:Fin 5=>mfderiv STModel RModel (knExteriorGenuineObservations P i) x
  ((D 0).prod (D 1)).prod (ContinuousLinearMap.pi fun i:Fin 3=>D i.succ.succ)

def knActualNativeBLMetric : MetricField (KNExteriorCarrier P) :=
  fun x=>by
    change SpaceTimeModel→L[ℝ]SpaceTimeModel→L[ℝ]ℝ
    let J : SpaceTimeModel→L[ℝ]KNModelVelocity:=knActualNativeBLVelocity P x
    let r:=x.2.1.val
    let n:=x.2.2.val
    let B:=knActualWholeSphereExteriorBilinear (radialA P r) P.spin (radialDelta P r) n
    exact ((ContinuousLinearMap.compL ℝ SpaceTimeModel KNModelVelocity ℝ).flip J).comp (B.comp J)

theorem kn_actual_full_native_velocity_reads_true_scalar_differentials
    (x:KNExteriorCarrier P) (v:TVec x) :
    let J:=knActualNativeBLVelocity P x v
    J.1.1=mfderiv STModel RModel (knExteriorGenuineObservations P 0) x v ∧
      J.1.2=mfderiv STModel RModel (knExteriorGenuineObservations P 1) x v ∧
      (∀ i:Fin 3,J.2 i=mfderiv STModel RModel (knExteriorGenuineObservations P i.succ.succ) x v) ∧
      ∀ i:Fin 5,knActualNativeObservable J.1.1 J.1.2 J.2 i=
        mfderiv STModel RModel (knExteriorGenuineObservations P i) x v := by
  refine ⟨rfl,rfl,fun _=>rfl,?_⟩
  intro i
  refine Fin.cases rfl (fun j=>?_) i
  exact Fin.cases rfl (fun _=>rfl) j

theorem kn_actual_BL_metric_true_native_square
    (x:KNExteriorCarrier P) (v:TVec x) :
    let J:=knActualNativeBLVelocity P x v
    knActualNativeBLMetric P x v v=actualKNAmbientSphereSquare P x.2.1.val J.1.1 J.1.2 x.2.2.val J.2 := by
  intro J
  have S : actualSphereSquare x.2.2.val=1 := by
    simpa only [actualSphereSquare,spatialDot,Fin.sum_univ_three,←pow_two] using x.2.2.property
  exact kn_actual_whole_sphere_BL_metric_is_same_causal_square P _ _ J S

theorem kn_actual_same_native_BL_cone_prices_all_true_slots_and_log_radius
    (x:KNExteriorCarrier P) (V v:TVec x)
    (observer:knActualNativeBLVelocity P x V=knActualBLObserverSlots P x.2.1.val x.2.2.val)
    (C:knActualNativeBLMetric P x v v≤0)
    (F:knActualNativeBLMetric P x v V<0) :
    let dt:=actualManifoldClockScalarDifferential (knExteriorGenuineObservations P 0) x v
    let dr:=actualManifoldClockScalarDifferential (knExteriorGenuineObservations P 1) x v
    0<dt ∧ |dr|≤dt ∧ |dr|/(x.2.1.val-outer P)≤(1/P.M)*dt ∧
      ∀ i:Fin 5,|actualManifoldClockScalarDifferential (knExteriorGenuineObservations P i) x v|≤
        knActualNativeObservableClockCost P*dt := by
  intro dt dr
  let J:=knActualNativeBLVelocity P x v
  let r:=x.2.1.val
  let n:=x.2.2.val
  have N : actualSphereSquare n=1 := by
    simpa only [n,actualSphereSquare,spatialDot,Fin.sum_univ_three,←pow_two] using x.2.2.property
  change knActualWholeSphereExteriorBilinear (radialA P r) P.spin (radialDelta P r)
    n J (knActualNativeBLVelocity P x V)<0 at F
  rw [observer] at F
  have T0 : 0<dt := kn_actual_BL_same_observer_causes_clock_order P r n J N x.2.1.property F
  rw [kn_actual_BL_metric_true_native_square P x v] at C
  change actualKNAmbientSphereSquare P r dt dr n J.2≤0 at C
  have ⟨Cr,Cl,_⟩ := kn_actual_causal_clock_speed_without_reparametrization P r dt dr n J.2
    N x.2.1.property T0 C
  refine ⟨T0,Cr,Cl,?_⟩
  intro i
  exact ((congrArg abs ((kn_actual_full_native_velocity_reads_true_scalar_differentials P x v).2.2.2 i)).symm.le).trans
    (kn_actual_five_native_observables_speed_from_same_physical_cone P r dt dr n J.2 N x.2.1.property T0 C i)

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_full_native_velocity_reads_true_scalar_differentials
#print axioms EMClassification.KNConverse.kn_actual_BL_metric_true_native_square
#print axioms EMClassification.KNConverse.kn_actual_same_native_BL_cone_prices_all_true_slots_and_log_radius
