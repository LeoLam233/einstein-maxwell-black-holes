import RAY_ACTUAL_BEAM_PHASE_JET_R2
import RAY_ACTUAL_PHASE_JET_GERM
import RAY_ACTUAL_LABEL_CURVE_SMOOTH

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput
noncomputable section
variable {H : ClassificationInput (M:=M) (S:=S)} {p q : M} {s : ℝ}
    {F G : ℝ × SpaceModel → GeodesicState} (a : ActualEndUnitSphere)
    {v : SpaceModel}

theorem beam_label_jet_independent
    (hF : DifferentiableAt ℝ F (s,a.val)) (hG : DifferentiableAt ℝ G (s,a.val))
    (hp : (F (s,a.val)).1 ∈ (extChartAt STModel p).target)
    (hq : (G (s,a.val)).1 ∈ (extChartAt STModel q).target)
    (he : ∀ᶠ b in 𝓝 a.val, b ∈ ActualEndUnitSphere →
      phaseOut p (F (s,b)) = phaseOut q (G (s,b)))
    (hv : inner ℝ a.val v = 0) :
    beamPositionCLM p F (s,a.val) v = beamPositionCLM q G (s,a.val) v ∧
    H.beamCovCLM p F (s,a.val) v = H.beamCovCLM q G (s,a.val) v := by
  let c := actualSphereJet a v
  have hc := actualSphereJet_deriv a v
  have hc₀ : c 0 = a.val := actualSphereJet_zero _ _
  have ht : Tendsto c (𝓝 0) (𝓝 a.val) := hc₀ ▸ hc.continuousAt.tendsto
  have hE : (fun t => phaseOut q (G (s,c t))) =ᶠ[𝓝 0]
      fun t => phaseOut p (F (s,c t)) := by
    filter_upwards [ht.eventually he] with t ht'
    exact (ht' (actualSphereJet_mem a v hv t)).symm
  have hz := he.self_of_nhds a.property
  have h := (H.beamPhaseJet hF hp hc hc₀).congr hE
  rw [hz] at h
  exact h.unique (H.beamPhaseJet hG hq hc hc₀)

end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.beam_label_jet_independent
