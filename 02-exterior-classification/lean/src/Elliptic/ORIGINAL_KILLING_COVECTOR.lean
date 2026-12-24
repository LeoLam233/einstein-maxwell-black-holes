import TOD4_KOMAR_ACTUAL_TWO_R2
import TOD2_NORM_ACTUAL_KILLING_FLOW_R2
import TOD4_ACTUAL_MAXWELL_CLOSED_R3

/-! The physical chart Killing generator is exactly the generator
already used for the Maxwell potential; Hodge and Ricci branches do not
make independent time or orientation choices. -/
namespace EMClassification.Tod4
open Set Filter
open scoped Manifold Topology ContDiff BigOperators
noncomputable section
set_option maxRecDepth 3600
set_option maxHeartbeats 1900000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem stationaryWrittenGenerators_same
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) :
    normWrittenFlowV (H.normWrittenOriginalFlow p) = writtenGenerator H.flow p := by
  rfl

theorem originalKillingOne_reads_sameChartCovector
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (x : SpaceTimeModel)
    (hx : x ∈ (extChartAt STModel p).target) (i : Ix4) :
    writtenKillingOne (coordTensor H.g p) (writtenGenerator H.flow p) x i =
      physicalOneCoord H.g H.T p x (eAxis i) := by
  let e := extChartAt STModel p
  let V := writtenGenerator H.flow p
  let W : SpaceTimeModel → SpaceTimeModel := fun z =>
    mfderiv STModel 𝓘(ℝ,SpaceTimeModel) e (e.symm z) (H.T (e.symm z))
  have hV : V x = W x := writtenGenerator_eq_actual H p x hx
  calc
    _ = chartB (coordTensor H.g p) x (V x) (eAxis i) := rfl
    _ = chartB (coordTensor H.g p) x (W x) (eAxis i) := congrArg
      (fun z : SpaceTimeModel => chartB (coordTensor H.g p) x z (eAxis i)) hV
    _ = contractTwo (fun y a => W y a) (coordTensor H.g p) x i := by
      rw [chartB_argRightAxis]
      rfl
    _ = _ := chartPhysicalContraction_axes H.T H.g p x hx i


end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.stationaryWrittenGenerators_same
#print axioms EMClassification.Tod4.originalKillingOne_reads_sameChartCovector
