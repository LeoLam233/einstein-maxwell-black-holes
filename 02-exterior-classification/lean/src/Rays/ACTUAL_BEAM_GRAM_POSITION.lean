import RAY_ACTUAL_BEAM_POSITION_INDEPENDENT_R4
import RAY_ACTUAL_BEAM_METRIC_READ
import RAY_ACTUAL_BEAM_FOCUSING_R6

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput
noncomputable section
namespace ActualSphereRay
variable {H : ClassificationInput (M:=M) (S:=S)} {p q : M} {s : ℝ}
    {F G : ℝ × SpaceModel → GeodesicState} (a : ActualEndUnitSphere)
    {v w : SpaceModel}

/-- The induced area depends only on the physical positions on actual
unit labels. In particular a smooth auxiliary velocity slot may be
used at time zero without changing the area density. -/
theorem beamGram_position_independent
    (hF : DifferentiableAt ℝ F (s,a.val)) (hG : DifferentiableAt ℝ G (s,a.val))
    (hp : (F (s,a.val)).1 ∈ (extChartAt STModel p).target)
    (hq : (G (s,a.val)).1 ∈ (extChartAt STModel q).target)
    (he : ∀ᶠ b in 𝓝 a.val, b ∈ ActualEndUnitSphere →
      (phaseOut p (F (s,b))).1 = (phaseOut q (G (s,b))).1)
    (hv : inner ℝ a.val v = 0) (hw : inner ℝ a.val w = 0) :
    beamGram H p F a.val v w s = beamGram H q G a.val v w s := by
  have hz := he.self_of_nhds a.property
  have hV := beam_label_position_independent (H:=H) a hF hG hp hq he hv
  have hW := beam_label_position_independent (H:=H) a hF hG hp hq he hw
  have readPair (u v : SpaceModel) :
      chartB (coordTensor H.g p) (F (s,a.val)).1 ((fderiv ℝ F (s,a.val) (0,u)).1)
        ((fderiv ℝ F (s,a.val) (0,v)).1) =
      H.g (phaseOut p (F (s,a.val))).1 (beamPositionCLM p F (s,a.val) u)
        (beamPositionCLM p F (s,a.val) v) := by
    rw [← beamPosition_written hp u,← beamPosition_written hp v]
    exact H.beam_metric_read hp _ _
  have readPair' (u v : SpaceModel) :
      chartB (coordTensor H.g q) (G (s,a.val)).1 ((fderiv ℝ G (s,a.val) (0,u)).1)
        ((fderiv ℝ G (s,a.val) (0,v)).1) =
      H.g (phaseOut q (G (s,a.val))).1 (beamPositionCLM q G (s,a.val) u)
        (beamPositionCLM q G (s,a.val) v) := by
    rw [← beamPosition_written hq u,← beamPosition_written hq v]
    exact H.beam_metric_read hq _ _
  unfold beamGram
  dsimp only
  rw [readPair v v, readPair v w, readPair w w, readPair' v v, readPair' v w, readPair' w w, hV,hW,hz]

end ActualSphereRay
end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.ActualSphereRay.beamGram_position_independent
