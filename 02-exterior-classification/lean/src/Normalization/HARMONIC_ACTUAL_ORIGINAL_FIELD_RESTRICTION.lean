import integration_tod3.RestActualBornHarmonicPhysicalChart

/-! Genuine restriction of the old physical rest data. Shrinking
the tail never replaces the metric, Maxwell field, potentials or
their oriented equations with a new witness. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false

def RestActualOriginalStationaryFields.restrict
    {O V:Set SpaceTimeModel} (P:RestActualOriginalStationaryFields O) (v:IsOpen V) (inc:V⊆O) :
    RestActualOriginalStationaryFields V :=
  { isOpen:=v
    g:=P.g
    F:=P.F
    a:=P.a
    b:=P.b
    σ:=P.σ
    sign:=P.sign
    gSmooth:=fun i j=>(P.gSmooth i j).mono inc
    FSmooth:=fun i j=>(P.FSmooth i j).mono inc
    aSmooth:=P.aSmooth.mono inc
    bSmooth:=P.bSmooth.mono inc
    sym:=P.sym
    alt:=fun x X=>P.alt x (inc X)
    neg:=fun x X=>P.neg x (inc X)
    timeNeg:=fun x X=>P.timeNeg x (inc X)
    frame:=fun x X=>P.frame x (inc X)
    stationary:=fun x X=>P.stationary x (inc X)
    aRead:=fun x X=>P.aRead x (inc X)
    bRead:=fun x X=>P.bRead x (inc X)
    physical:=fun x X=>P.physical x (inc X) }

end
end EMClassification.Tod3.RestHarmonic
#print axioms EMClassification.Tod3.RestHarmonic.RestActualOriginalStationaryFields.restrict

