import TOD6_HORIZON_GENERATOR_ACTUAL_TRANSPORT_RECHART_JET_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_TRANSPORT_RADIAL_UNIQUE
import RAY_ACTUAL_FLIGHT_R2

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

open ClassificationInput

def generatorTransportOut (p : M) (q : GeneratorTransportState) :
    (M × SpaceTimeModel) × SpaceTimeModel :=
  (phaseOut p q.1,(phaseOut p (q.1.1,q.2)).2)

def generatorTransportIn (p : M) (q : (M × SpaceTimeModel) × SpaceTimeModel) :
    GeneratorTransportState :=
  (phaseIn p q.1,chartForward p q.1.1 q.2)

theorem generator_transport_in_out (p : M) (q : GeneratorTransportState)
    (hq : q.1.1 ∈ (extChartAt STModel p).target) :
    generatorTransportIn p (generatorTransportOut p q) = q := by
  apply Prod.ext
  · exact phaseIn_out p hq
  · exact congrArg (fun z : GeodesicState => z.2) (phaseIn_out p (z:=(q.1.1,q.2)) hq)

def generatorTransportRechart (F : SpaceTimeModel → SpaceTimeModel)
    (q : GeneratorTransportState) : GeneratorTransportState :=
  (stateMap F q.1,fderiv ℝ F q.1.1 q.2)

namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

theorem generator_transport_rechart_values (p q : M)
    {z : (M × SpaceTimeModel) × SpaceTimeModel}
    (hp : z.1.1 ∈ (extChartAt STModel p).source)
    (hq : z.1.1 ∈ (extChartAt STModel q).source) :
    generatorTransportRechart (H.rechart p q) (generatorTransportIn p z) =
      generatorTransportIn q z := by
  apply Prod.ext
  · exact H.rechart_state hp hq
  · have h := H.rechart_state (z:=(z.1.1,z.2)) hp hq
    exact congrArg (fun a : GeodesicState => a.2) h

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.generator_transport_in_out
#print axioms EMClassification.ClassificationInput.generator_transport_rechart_values