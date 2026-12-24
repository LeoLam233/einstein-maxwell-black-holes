import C30RSeatEndsSmoothObserverGerm
import C30RSeatEndsOriginalOriginAtlas
import C30RSeatEndsPeriodicFrame
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

/-- The SINGLE full R20 angular action and a globally defined observer-normalized
mark have genuinely smooth affine receipts near every ordinary angular point. This
recovers smooth dependence of the local recut without postulating continuity of
any originally chosen family of signed edge marks. -/
def OriginalObserverAngularClockStatement
    {H:ClassificationInput (M:=M) (S:=S)}(S₁:OriginalC30RSignedDegreeSection H) :Prop:=
    let C:=edgeOf S₁.sectionSet
    ∃F:ℝ→C→C,Continuous (fun w:ℝ×C=>F w.1 w.2) ∧ (∀x,F 0 x=x) ∧ (∀s t x,F (s+t) x=F s (F t x)) ∧
      (∀(k:C→Bool×(M×SpaceTimeModel)),H.IntrinsicMixedFiniteSectionMark C k→∀s x,Relation.ReflTransGen H.OriginalSignedGeneratorReadStep ((k x).1,H.stationaryPhase s (k x).2) (k (F s x))) ∧
      ∀b:Bool,let Q:=if b then H else H.horizonTimeReverse
      ∃W:(m:M)→TVec m,(∀x:C,FutureTimelike Q.g Q.timeDirection x.val.point (W x.val.point)) ∧
       (∀m:M,∀z∈(extChartAt STModel m).target,ContDiffAt ℝ ∞ (writtenTime W m) z) ∧
       ∀(k:C→Bool×(M×SpaceTimeModel)),H.IntrinsicMixedFiniteSectionMark C k→
        let L:C→M×SpaceTimeModel:=fun x:C=>(x.val.point,horizonObserverNormalize (Q.g x.val.point) (k x).2.2 (W x.val.point))
        ∀u:C,u.val.point∈(if b then H.Hplus else H.Hminus)→
         let Y:=ℝ×ℝ;let E:=ℝ×Y
         ∃(A:OriginalNormalizedSmoothNullLeafRoom Q u.val.point)(O:Set Y)(N:Set C),IsOpen O ∧ IsOpen N ∧
          ∃(i:O≃ₜN)(y₀:O),y₀.val=0 ∧ (i y₀).val=u ∧
           ∃R:Y→C,R 0=u ∧ (∀y:O,R y.val=(i y).val) ∧
            let Z:=fun a:E=>(A.read (Q.flow.eval a.1 (A.toPhysical (0,(a.2,0))))).2.1
            ∃a:E→ℝ×ℝ,ContDiffAt ℝ ∞ a 0 ∧ ∀ᶠ w:E in 𝓝 0,
              F (orientedStationaryTime b w.1) (R w.2)=R (Z w) ∧
              ActualAffineRead Q (Q.stationaryPhase w.1 (L (R w.2))) (L (F (orientedStationaryTime b w.1) (R w.2))) (a w)

end
end EMClassification.C30RSeatEnds
