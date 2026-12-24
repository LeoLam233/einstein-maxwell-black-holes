import RAY_ACTUAL_FLIGHT_NORMAL_LEG_R3
import RAY_ACTUAL_SHOT_CORE

open Set Function Filter
open scoped Manifold Topology
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput

noncomputable section
namespace ActualSphereRay
variable {H : ClassificationInput (M:=M) (S:=S)} {x0 : H.outside}
    {x : actualPathClassCover x0} {R : ℝ} {hR : H.R < R} {E : H.ActualSphereRay x0 hR}
    {s : ℝ} {k : SpaceTimeModel} {f : PhaseMap M}

theorem Shot.flight (h : E.Shot x s k f) :
    H.Flight s (H.coverPoint x0 x,k) (H.coverPoint x0 E.finish,E.endTangent) := by
  induction h with
  | @last x L r hr he =>
    have he' : phaseScale r⁻¹ L.dstPhase = (H.coverPoint x0 E.finish,E.endTangent) := by
      refine Prod.ext rfl ?_
      change r⁻¹ • (show SpaceTimeModel from L.k1) = E.endTangent
      rw [he,inv_smul_smul₀ hr.ne']
    rw [← he']
    exact L.flight_scale hr
  | @cons x y L r s k f tail hr he ih =>
    have he' : phaseScale r⁻¹ L.dstPhase = (H.coverPoint x0 y,k) := by
      refine Prod.ext rfl ?_
      change r⁻¹ • (show SpaceTimeModel from L.k1) = k
      rw [he,inv_smul_smul₀ hr.ne']
    have hl := L.flight_scale hr
    rw [he'] at hl
    rw [add_comm s r]
    exact hl.comp ih

/-- A fixed terminal normalization removes the ambiguity in the phase
at equal affine times, including when different normal charts were used. -/
theorem Shot.tangent_eq {k' : SpaceTimeModel} {f' : PhaseMap M}
    (h : E.Shot x s k f) (h' : E.Shot x s k' f') : k = k' :=
  congrArg Prod.snd (h.flight.left h'.flight)

end ActualSphereRay
end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.ActualSphereRay.Shot.flight
#print axioms EMClassification.ClassificationInput.ActualSphereRay.Shot.tangent_eq
