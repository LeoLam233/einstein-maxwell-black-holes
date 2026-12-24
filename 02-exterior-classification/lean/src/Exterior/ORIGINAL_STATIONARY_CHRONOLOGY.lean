import DOC_STATIONARY_DOMAIN_R3
import STATIONARY_FUTURE_CORE_R2
import STATIONARY_ACTUAL_PAIRING_R5

namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The original input's actual stationary metric isometry preserves its true
future-timelike cone. The reference direction need only have the original
continuity; no equivariance of that direction is inserted. -/
theorem ClassificationInput.stationary_futureTimelike
    (H : ClassificationInput (M:=M) (S:=S)) (t : ℝ) (x : M) (w : TVec x)
    (hw : FutureTimelike H.g H.timeDirection x w) :
    FutureTimelike H.g H.timeDirection (H.flow.eval t x)
      (mfderiv STModel STModel (H.flow.eval t) x w) :=
  actual_stationary_future_of_pairing_continuous H.g H.timeDirection H.flow
    H.lorentz H.timelike_direction H.metric_stationary x w hw
    (stationary_true_metric_pairing_continuous H.g H.g_smooth H.timeDirection H.direction_continuous
      H.flow H.flow_smooth H.metric_stationary x w)
    t

theorem ClassificationInput.stationary_chronological
    (H : ClassificationInput (M:=M) (S:=S)) (t : ℝ) {p q : M}
    (hpq : Chronological H.g H.timeDirection p q) :
    Chronological H.g H.timeDirection (H.flow.eval t p) (H.flow.eval t q) :=
  chronological_actual_map H.g H.timeDirection (H.flow.eval t)
    (H.metric_stationary t).1.continuous
    (fun x => (H.metric_stationary t).1.contMDiffAt.mdifferentiableAt (by simp))
    (H.stationary_futureTimelike t) hpq

theorem ClassificationInput.outside_stationary
    (H : ClassificationInput (M:=M) (S:=S)) (t : ℝ) :
    Set.MapsTo (H.flow.eval t) H.outside H.outside :=
  stationaryPreservesActualDOC H.g H.timeDirection H.flow (endTail H.selectedEnd.ι H.R)
    H.stationary_chronological t

end EMClassification

#print axioms EMClassification.ClassificationInput.stationary_futureTimelike
#print axioms EMClassification.ClassificationInput.stationary_chronological
#print axioms EMClassification.ClassificationInput.outside_stationary
