import RAY_ACTUAL_BEAM_FROM_SPHERE_R6
import RAY_ACTUAL_SHOT_FIXED_LABEL_R2
import RAY_ACTUAL_SHOT_FLIGHT_R2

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

/-- The true joint-time beam and the original Jacobi shot match not
merely at the central label but as germs along the actual sphere. -/
theorem Shot.beam_match (h : E.Shot x s k f) (hs : H.GoodSphere R) :
    ∃ p, ∃ F : ℝ × SpaceModel → GeodesicState,
      H.coverPoint x0 x ∈ (extChartAt STModel p).source ∧
      ContDiffAt ℝ (1+1) F (s,E.final.val) ∧
      F (s,E.final.val) = phaseIn p (H.coverPoint x0 x,k) ∧
      (∀ᶠ b in 𝓝 (s,E.final.val), b.2 ∈ ActualEndUnitSphere →
        (F b).1 ∈ (extChartAt STModel p).target ∧
        H.Flight b.1 (phaseOut p (F b)) (H.sphereState E.time R b.2)) ∧
      (∀ᶠ a in 𝓝 E.final.val, a ∈ ActualEndUnitSphere → phaseOut p (F (s,a)) = f a) := by
  obtain ⟨p,F,hF,hv,hnear⟩ := h.hasBeam hs
  have hc := hnear.self_of_nhds E.final.property
  have hf := hc.2
  rw [E.end_state] at hf
  have he := hf.left h.flight
  have hp : H.coverPoint x0 x ∈ (extChartAt STModel p).source := by
    rw [← show (phaseOut p (F (s,E.final.val))).1 = H.coverPoint x0 x from congrArg Prod.fst he]
    exact (extChartAt STModel p).map_target hc.1
  refine ⟨p,F,hp,hF,hv,hnear,?_⟩
  obtain ⟨q,G,hG,hvG,hq,hnearG⟩ := h.fixedLabel_flight hs
  have hT : Tendsto (fun a : SpaceModel => (s,a)) (𝓝 E.final.val) (𝓝 (s,E.final.val)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [hT.eventually hnear,hnearG] with a ha ha'
  intro hu
  exact (ha hu).2.left (ha' hu).2

end ActualSphereRay
end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.ActualSphereRay.Shot.beam_match
