import RAY_ACTUAL_NORMAL_LEG_GERM
import RAY_ACTUAL_BACKWARD_GERM_RECHART_R3
import RAY_ACTUAL_SHOT_CORE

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

def terminalPhase (E : H.ActualSphereRay x0 hR) : M × SpaceTimeModel :=
  (H.coverPoint x0 E.finish,E.endTangent)

theorem Shot.hasGerm (h : E.Shot x s k f) :
    ∃ p q g, H.coverPoint x0 x ∈ (extChartAt STModel p).source ∧
      E.terminalPhase.1 ∈ (extChartAt STModel q).source ∧
      H.BackwardGerm p q (s,phaseIn q E.terminalPhase) g ∧
      g (s,phaseIn q E.terminalPhase) = phaseIn p (H.coverPoint x0 x,k) := by
  induction h with
  | @last x L r hr he =>
    have hd : phaseScale r⁻¹ L.dstPhase = E.terminalPhase := by
      refine Prod.ext rfl ?_
      change r⁻¹ • (show SpaceTimeModel from L.k1) = E.endTangent
      rw [he,inv_smul_smul₀ hr.ne']
    refine ⟨L.D.center,L.D.center,L.D.ivp.reverseAt,L.D.at_source L.src,
      L.D.at_source L.dst,?_,?_⟩
    · rw [← hd]; exact L.backGerm hr
    · rw [← hd]; exact L.backGerm_val hr
  | @cons x y L r s k f tail hr he ih =>
    obtain ⟨p,q,g,hp,hq,hg,hv⟩ := ih
    let z := L.D.center
    let a : BeamCoordinates := (s,phaseIn q E.terminalPhase)
    let G := stateMap (H.rechart p z) ∘ g
    have hp' : (phaseOut p (g a)).1 ∈ (extChartAt STModel z).source := by
      rw [show g a = _ from hv,phaseOut_in _ hp]
      exact L.D.at_source L.dst
    have hg' : H.BackwardGerm z q a G := hg.rechartOutput hp'
    have hG : G a = phaseIn z (H.coverPoint x0 y,k) := by
      rw [show G a = stateMap (H.rechart p z) (g a) from rfl,show g a = _ from hv]
      exact H.rechart_state (z:=(H.coverPoint x0 y,k)) hp (L.D.at_source L.dst)
    have hd : phaseScale r⁻¹ L.dstPhase = (H.coverPoint x0 y,k) := by
      refine Prod.ext rfl ?_
      change r⁻¹ • (show SpaceTimeModel from L.k1) = k
      rw [he,inv_smul_smul₀ hr.ne']
    have he' : G a = phaseIn z (phaseScale r⁻¹ L.dstPhase) := hG.trans (congrArg (phaseIn z) hd).symm
    have hhead : H.BackwardGerm z z (r,G a) L.D.ivp.reverseAt := by
      rw [he']; exact L.backGerm hr
    let F := fun b : BeamCoordinates => L.D.ivp.reverseAt (b.1-s,G (s,b.2))
    refine ⟨z,q,F,L.D.at_source L.src,hq,?_,?_⟩
    · rw [add_comm s r]; exact hg'.comp_shift hhead
    · change L.D.ivp.reverseAt (s+r-s,G a) = _
      rw [add_comm s r,add_sub_cancel_right,he']
      exact L.backGerm_val hr

end ActualSphereRay
end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.ActualSphereRay.Shot.hasGerm

