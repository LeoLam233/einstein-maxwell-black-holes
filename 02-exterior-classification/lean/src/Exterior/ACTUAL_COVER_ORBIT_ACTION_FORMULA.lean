import DOC_ACTUAL_COVER_ORBIT_CLOCK_PATHS
import DOC_ACTUAL_PATHCLASS_COVER_FIBERS_R3

open Set
open scoped Manifold
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.actualCoverOrbitClock_zero
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.outside) :
    H.actualCoverOrbitClock x 0 = x :=
  Subtype.ext (H.flow.zero x.val)

theorem ClassificationInput.actualCoverOrbitClock_add
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.outside) (s t : ℝ) :
    H.actualCoverOrbitClock x (s+t) =
      H.actualCoverOrbitClock (H.actualCoverOrbitClock x t) s :=
  Subtype.ext (H.flow.add s t x.val)

/-- The lifted orbit appends the real stationary leg at the actual
current projected endpoint. The source cast is just stationarity at
time zero, not an independent choice of initial lift. -/
def ClassificationInput.actualCoverOrbitLeg
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.outside) (t : ℝ) :
    Path x (H.actualCoverOrbitClock x t) :=
  ((actualCoverClockLeg 0 t).map (H.actualCoverOrbitClock x).continuous).cast
    (H.actualCoverOrbitClock_zero x).symm rfl

noncomputable def ClassificationInput.actualCoverOrbitEval
    (H : ClassificationInput (M:=M) (S:=S)) (x0 : H.outside)
    (t : ℝ) (y : actualPathClassCover x0) : actualPathClassCover x0 :=
  ⟨H.actualCoverOrbitClock y.1 t,
    y.2.trans (Path.Homotopic.Quotient.mk (H.actualCoverOrbitLeg y.1 t))⟩

theorem ClassificationInput.actualCoverOrbitEval_projection
    (H : ClassificationInput (M:=M) (S:=S)) (x0 : H.outside)
    (t : ℝ) (y : actualPathClassCover x0) :
    actualPathClassProjection x0 (H.actualCoverOrbitEval x0 t y) =
      H.actualCoverOrbitClock (actualPathClassProjection x0 y) t := rfl

end EMClassification

#print axioms EMClassification.ClassificationInput.actualCoverOrbitClock_zero
#print axioms EMClassification.ClassificationInput.actualCoverOrbitClock_add
#print axioms EMClassification.ClassificationInput.actualCoverOrbitEval_projection
