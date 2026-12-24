import RAY_ACTUAL_NORMAL_LEG_LABEL
import RAY_ACTUAL_FLIGHT_REFL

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
namespace ActualSphereRay

variable {H : ClassificationInput (M:=M) (S:=S)} {x0 : H.outside}
    {x : actualPathClassCover x0} {R : ℝ} {hR : H.R < R} {E : H.ActualSphereRay x0 hR}
    {s : ℝ} {k : SpaceTimeModel} {f : PhaseMap M}

theorem Shot.fixedLabel_flight (h : E.Shot x s k f) (hs : H.GoodSphere R) :
    ∃ p, ∃ F : SpaceModel → GeodesicState,
      ContDiffAt ℝ (1+1) F E.final.val ∧
      F E.final.val = phaseIn p (H.coverPoint x0 x,k) ∧
      H.coverPoint x0 x ∈ (extChartAt STModel p).source ∧
      ∀ᶠ a in 𝓝 E.final.val, a ∈ ActualEndUnitSphere →
        phaseOut p (F a) = f a ∧ H.Flight s (f a) (H.sphereState E.time R a) := by
  induction h with
  | @last x L r hr he =>
    let p := L.D.center
    let F := fun a => (E.beamTerminal p (0,a)).2
    let j := H.sphereState E.time R
    have hp : H.coverPoint x0 E.finish ∈ (extChartAt STModel p).source := L.D.at_source L.dst
    have hsm := E.beamTerminal_smooth (s:=0) p hs hp
    have hf : ContDiffAt ℝ (1+1) F E.final.val :=
      (((hsm.of_le (by simp)).comp E.final.val (contDiffAt_const.prodMk contDiffAt_id)).snd)
    have hv : F E.final.val = phaseIn p (H.coverPoint x0 E.finish,E.endTangent) :=
      congrArg Prod.snd (E.beamTerminal_val (s:=0) p hs hp)
    have hfl : ∀ᶠ a in 𝓝 E.final.val, a ∈ ActualEndUnitSphere →
        phaseOut p (F a) = j a ∧ H.Flight 0 (j a) (H.sphereState E.time R a) := by
      filter_upwards [E.beamTerminal_eventually_read p hs hp] with a ha
      intro hu
      have hb := ha hu
      change phaseOut p (E.beamTerminal p (0,a)).2 = j a ∧ _
      rw [hb.2 0,phaseOut_in _ hb.1]
      exact ⟨rfl,Flight.refl H _⟩
    obtain ⟨G,hG,hGv,hFlight⟩ :=
      normalLeg_compose_label (E:=E) (f:=j) L hr E.endTangent he hf hv hp hfl
    refine ⟨p,G,hG,hGv,L.D.at_source L.src,?_⟩
    simpa only [add_zero] using hFlight
  | @cons x y L r s k f tail hr he ih =>
    obtain ⟨p,F,hF,hval,hp,hfl⟩ := ih
    obtain ⟨G,hG,hGv,hFlight⟩ := normalLeg_compose_label (E:=E) L hr k he hF hval hp hfl
    refine ⟨L.D.center,G,hG,hGv,L.D.at_source L.src,?_⟩
    simpa only [add_comm r s] using hFlight

end ActualSphereRay
end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.ActualSphereRay.Shot.fixedLabel_flight
