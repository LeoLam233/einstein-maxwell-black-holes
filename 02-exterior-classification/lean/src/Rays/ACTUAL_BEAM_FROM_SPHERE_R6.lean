import RAY_ACTUAL_SHOT_GERM_R2
import RAY_ACTUAL_BEAM_TERMINAL_R3
import RAY_ACTUAL_PAST_DOMAIN_R2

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
    {x : actualPathClassCover x0} {R : ℝ} {hR : H.R < R} (E : H.ActualSphereRay x0 hR)
    {s : ℝ} {k : SpaceTimeModel} {f : PhaseMap M}

/-- Rays are a local smooth map in time and any ambient extension of the
sphere labels, with the values on genuine sphere labels prescribed by Flight. -/
theorem Shot.hasBeam {E : H.ActualSphereRay x0 hR} (h : E.Shot x s k f)
    (hs : H.GoodSphere R) :
    ∃ p, ∃ F : ℝ × SpaceModel → GeodesicState,
      ContDiffAt ℝ (1+1) F (s,E.final.val) ∧
      F (s,E.final.val) = phaseIn p (H.coverPoint x0 x,k) ∧
      (∀ᶠ b in 𝓝 (s,E.final.val), b.2 ∈ ActualEndUnitSphere →
        (F b).1 ∈ (extChartAt STModel p).target ∧
        H.Flight b.1 (phaseOut p (F b)) (H.sphereState E.time R b.2)) := by
  obtain ⟨p,q,g,hp,hq,hg,hv⟩ := h.hasGerm
  let F := g ∘ E.beamTerminal q
  let a : ℝ × SpaceModel := (s,E.final.val)
  have hval : E.beamTerminal q (s,E.final.val) = (s,phaseIn q E.terminalPhase) :=
    E.beamTerminal_val (s:=s) q hs hq
  have hsm := E.beamTerminal_smooth (s:=s) q hs hq
  have hg' := hg.smooth
  rw [← hval] at hg'
  refine ⟨p,F,hg'.comp a (hsm.of_le (by simp)),?_,?_⟩
  · rw [show F a = g (E.beamTerminal q a) from rfl,hval]
    exact hv
  have hlabel := E.beamTerminal_eventually_read q hs hq
  have hsnd : Tendsto (fun b : ℝ × SpaceModel => b.2) (𝓝 a) (𝓝 E.final.val) :=
    continuous_snd.continuousAt.tendsto
  have hread : ∀ᶠ (b : ℝ × SpaceModel) in 𝓝 a, b.2 ∈ ActualEndUnitSphere →
      (H.sphereState E.time R b.2).1 ∈ (extChartAt STModel q).source ∧
      ∀ t, (E.beamTerminal q (t,b.2)).2 = phaseIn q (H.sphereState E.time R b.2) :=
    hsnd.eventually hlabel
  have hgf := hg.flight
  rw [← hval] at hgf
  filter_upwards [hsm.continuousAt.tendsto.eventually hgf,hread] with b hb bq
  intro hlabel'
  have he : (E.beamTerminal q b).2 = phaseIn q (H.sphereState E.time R b.2) := (bq hlabel').2 b.1
  rw [he,phaseOut_in _ (bq hlabel').1] at hb
  exact hb

end ActualSphereRay
end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.ActualSphereRay.beamTerminal_smooth
#print axioms EMClassification.ClassificationInput.ActualSphereRay.beamTerminal_val
#print axioms EMClassification.ClassificationInput.ActualSphereRay.Shot.hasBeam

