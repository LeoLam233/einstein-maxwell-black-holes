import RAY_ACTUAL_REVERSE_TIME_HOMOGENEITY_R2
import RAY_ACTUAL_FLIGHT_NORMAL_LEG_R3

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
namespace NormalLeg

variable {H : ClassificationInput (M:=M) (S:=S)} {x0 : H.outside}
    {x y : actualPathClassCover x0} (L : H.NormalLeg x0 x y)

theorem backGerm_phase_retreat {r : ℝ} {v : M × SpaceTimeModel}
    (hv : (r,phaseIn L.D.center v) ∈ reverseDomain L.D.ivp) :
    phaseOut L.D.center (L.D.ivp.reverseAt (r,phaseIn L.D.center v)) =
      phaseScale r⁻¹ (L.retreat (phaseScale r v)) := by
  let a := L.D.ivp.back (geodesicStateScale r (phaseIn L.D.center v))
  have ha : a.1 ∈ (extChartAt STModel L.D.center).target := by
    have h := reverseAt_target L.D.ivp hv L.D.sub
    rw [ActualChartIVP.reverseAt_eq_scaledBack] at h
    exact h
  rw [ActualChartIVP.reverseAt_eq_scaledBack]
  change phaseOut L.D.center (geodesicStateScale r⁻¹ a) = _
  rw [phaseOut_scale_of_target _ _ _ ha]
  simp only [a,retreat,comp_apply,phaseScale_read]

end NormalLeg
end ClassificationInput
end
end EMClassification

#print axioms EMClassification.ClassificationInput.NormalLeg.backGerm_phase_retreat

