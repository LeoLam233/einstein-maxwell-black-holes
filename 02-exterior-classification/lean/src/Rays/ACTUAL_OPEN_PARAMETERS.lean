import RAY_ACTUAL_PHYSICAL_CUT_R3
import RAY_ACTUAL_OPEN_COLLISION_R2
import RAY_ACTUAL_SPHERE_COVERAGE

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
noncomputable section

variable {H : ClassificationInput (M:=M) (S:=S)} {x₀ : H.outside}
    {R : ℝ} {hR : H.R < R} {time : ℝ}

def openRayParameters (x₀ : H.outside) (hR : H.R < R) (time : ℝ) :
    Set (ℝ × ActualEndUnitSphere) :=
  {b | 0 < b.1 ∧ ENNReal.ofReal b.1 < H.physicalRayCut x₀ hR time b.2}

theorem sphereRayEndpoint_injOn_open (hs : H.GoodSphere R) :
    InjOn (H.sphereRayEndpoint R time) (H.openRayParameters x₀ hR time) := by
  intro b hb d hd hEq
  have hb₁ : 0 < b.1 := hb.1
  have hd₁ : 0 < d.1 := hd.1
  obtain ⟨s,hsb,E,hEt,hEb,k,f,hE⟩ := (physicalRayCut_open hs hb₁).mp hb.2
  obtain ⟨t,htd,F,hFt,hFd,l,g,hF⟩ := (physicalRayCut_open hs hd₁).mp hd.2
  let B := H.pastPhase (b.1,H.sphereState time R b.2)
  let D := H.pastPhase (d.1,H.sphereState time R d.2)
  have hBF := hE.flight
  rw [← E.end_state,hEt,hEb] at hBF
  have hDF := hF.flight
  rw [← F.end_state,hFt,hFd] at hDF
  have hbD := pastFlightDomain_downward
    (H:=H) (a:=(s,H.sphereState time R b.2)) ⟨_,hBF⟩ hb₁.le hsb.le
  have hdD := pastFlightDomain_downward
    (H:=H) (a:=(t,H.sphereState time R d.2)) ⟨_,hDF⟩ hd₁.le htd.le
  have hbp : H.Flight b.1 B (H.sphereState time R b.2) := pastPhase_flight hbD
  have hdp : H.Flight d.1 D (H.sphereState time R d.2) := pastPhase_flight hdD
  rw [← hEt,← hEb,E.end_state] at hbp
  rw [← hFt,← hFd,F.end_state] at hdp
  have he : B.1 = D.1 := hEq
  have hdp' : H.Flight d.1 (B.1,D.2) (H.coverPoint x₀ F.finish,F.endTangent) := by
    rw [he,Prod.eta]
    exact hdp
  have hbp' : H.Flight b.1 (B.1,B.2) (H.coverPoint x₀ E.finish,E.endTangent) := hbp
  have heq := hE.open_intersection hF hs (hFt.trans hEt.symm) hb₁ hsb hd₁ htd.le hbp' hdp'
  exact Prod.ext heq.2 (hEb.symm.trans (heq.1.trans hFd))

end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.sphereRayEndpoint_injOn_open
