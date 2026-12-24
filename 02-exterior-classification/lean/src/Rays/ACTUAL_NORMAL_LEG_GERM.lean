import RAY_ACTUAL_FLIGHT_NORMAL_LEG_R3
import RAY_ACTUAL_BACKWARD_GERM_R4

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
noncomputable section
namespace NormalLeg

variable {H : ClassificationInput (M:=M) (S:=S)} {x0 : H.outside}
    {x y : actualPathClassCover x0} (L : H.NormalLeg x0 x y)

theorem backGerm_domain {r : ℝ} (hr : 0 < r) :
    (r,geodesicStateScale r⁻¹ L.stopState) ∈ reverseDomain L.D.ivp := by
  refine ⟨hr,?_⟩
  change geodesicStateScale (-r) (geodesicStateScale r⁻¹ L.stopState) ∈ L.D.ivp.domain
  rw [geodesicStateScale_mul_action, neg_mul, mul_inv_cancel₀ hr.ne']
  exact L.reverse_mem

theorem backGerm {r : ℝ} (hr : 0 < r) :
    H.BackwardGerm L.D.center L.D.center
      (r,phaseIn L.D.center (phaseScale r⁻¹ L.dstPhase)) L.D.ivp.reverseAt := by
  rw [phaseScale_read,L.dstPhase_eq]
  exact reverseAt_germ L.D.ivp (L.backGerm_domain hr) L.D.sub

theorem backGerm_val {r : ℝ} (hr : 0 < r) :
    L.D.ivp.reverseAt (r,phaseIn L.D.center (phaseScale r⁻¹ L.dstPhase)) =
      phaseIn L.D.center (phaseScale r⁻¹ L.srcPhase) := by
  let p := L.D.center
  let b : BeamCoordinates := (r,phaseIn p (phaseScale r⁻¹ L.dstPhase))
  have hd : b ∈ reverseDomain L.D.ivp := by
    dsimp only [b,p]
    rw [phaseScale_read,L.dstPhase_eq]
    exact L.backGerm_domain hr
  have ht : phaseOut p b.2 = phaseScale r⁻¹ L.dstPhase :=
    phaseOut_in _ (L.D.at_source L.dst)
  have hf := L.flight_scale hr
  rw [← ht] at hf
  have h := congrArg (phaseIn p) (reverseAt_eq_of_flight L.D.ivp hd L.D.sub hf)
  rw [phaseIn_out _ (L.backGerm hr).flight.self_of_nhds.1] at h
  exact h

end NormalLeg
end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.NormalLeg.backGerm_domain
#print axioms EMClassification.ClassificationInput.NormalLeg.backGerm
#print axioms EMClassification.ClassificationInput.NormalLeg.backGerm_val
