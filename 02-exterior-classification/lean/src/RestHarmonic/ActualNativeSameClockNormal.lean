import integration_tod3.RestActualNativeJacobiForceCovariance
import integration_tod3.RestActualGraphNativeAdaptedLapse

/-! The normal used in every native adapted chart is the same unit
normal to the original graph leaves. Equality of the actual normalized
time coordinate suffices; no independent vector-frame gluing is needed. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000

theorem rest_mass_actual_same_clock_normal_and_lapse_covary
    (G H : Cov2) (x y : SpaceTimeModel) (L : SpaceTimeModel→L[ℝ]SpaceTimeModel)
    (onto : Function.Surjective L)
    (isom : ∀ a b,chartB H y (L a) (L b)=chartB G x a b)
    (clock : ∀ a : SpaceTimeModel,L a 0=a 0)
    (CG : MetricConnectionAt G x) (CH : MetricConnectionAt H y)
    (GN : (G x).det<0) (HN : (H y).det<0)
    (GS : 0<(restMassPhysicalSpatialBlock G x).det)
    (HS : 0<(restMassPhysicalSpatialBlock H y).det) :
    restMassTrueGraphLapse H y=restMassTrueGraphLapse G x ∧
      restMassTrueGraphNormal H y=L (restMassTrueGraphNormal G x) := by
  let n := restMassTrueGraphNormal G
  let n' := restMassTrueGraphNormal H
  let N := restMassTrueGraphLapse G
  let N' := restMassTrueGraphLapse H
  obtain ⟨N0,_,un,lo⟩ := rest_mass_true_graph_normal_really_future_and_unit G x CG GN GS
  obtain ⟨_,_,_,lo'⟩ := rest_mass_true_graph_normal_really_future_and_unit H y CH HN HS
  have E (w : SpaceTimeModel) : chartB H y (L (n x)) w= -N x*w 0 := by
    obtain ⟨u,rfl⟩ := onto w
    rw [isom,clock]
    exact rest_mass_foliation_normal_covector_reads_time G n N x u lo
  have P (i : Ix3) : chartB H y (L (n x)) (eAxis i.succ)=0 := by
    rw [E]
    change -N x*(if (0:Ix4)=i.succ then 1 else 0)=_
    rw [ite_eq_right (Fin.succ_ne_zero i).symm,mul_zero]
  have Htime : chartB H y (L (n x)) (eAxis 0)= -N x := by
    rw [E]
    change -N x*(1:ℝ)=_
    rw [mul_one]
  have unit : chartB H y (L (n x)) (L (n x))= -1 :=
    (isom _ _).trans un
  have Nsame : N' y=N x := by
    have e := rest_mass_actual_positive_lapse_is_unique_for_same_unit_normal H y CH HN HS
      (L (n x)) unit P (Htime.symm ▸ neg_lt_zero.mpr N0)
    rwa [Htime,neg_neg] at e
  refine ⟨Nsame,?_⟩
  apply rest_mass_actual_written_metric_right_slot_nondegenerate H y _ _ (isUnit_iff_ne_zero.mpr HN.ne)
  intro w
  calc
    _=chartB H y (n' y) w := CH.symm _ _
    _= -N' y*w 0 := rest_mass_foliation_normal_covector_reads_time H n' N' y w lo'
    _= -N x*w 0 := by rw [Nsame]
    _=chartB H y (L (n x)) w := (E w).symm
    _=_ := CH.symm _ _

theorem rest_mass_actual_first_slot_of_same_clock_jacobian
    (f : SpaceTimeModel→SpaceTimeModel) (x : SpaceTimeModel)
    (D : DifferentiableAt ℝ f x)
    (clock : (fun y=>f y 0)=ᶠ[𝓝 x](fun y : SpaceTimeModel=>y 0))
    (u : SpaceTimeModel) :
    fderiv ℝ f x u 0=u 0 := by
  have C := ((axisRead 0).hasFDerivAt.comp x D.hasFDerivAt).fderiv
  change fderiv ℝ (fun y=>f y 0) x=(axisRead 0).comp (fderiv ℝ f x) at C
  have line : fderiv ℝ (fun y : SpaceTimeModel=>y 0) x=axisRead 0 := (axisRead 0).fderiv
  have eq := C.symm.trans (clock.fderiv_eq.trans line)
  exact congrArg (fun L : SpaceTimeModel→L[ℝ]ℝ=>L u) eq

#print axioms rest_mass_actual_same_clock_normal_and_lapse_covary
#print axioms rest_mass_actual_first_slot_of_same_clock_jacobian
end
end EMClassification.Tod3.RestHarmonic
