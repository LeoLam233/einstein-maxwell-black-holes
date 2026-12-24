import RAY_ACTUAL_BEAM_LABEL_INDEPENDENT

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput
noncomputable section
variable {H : ClassificationInput (M:=M) (S:=S)}
    {z y : M × SpaceTimeModel} {c d : ℝ → M × SpaceTimeModel}
    {J P K Q : SpaceTimeModel}

theorem PhaseJet.position_unique (h : H.PhaseJet z J P c) (g : H.PhaseJet y K Q d)
    (he : (fun t => (c t).1) =ᶠ[𝓝 0] (fun t => (d t).1)) : J = K := by
  let p := z.1
  have hh : z.1 = y.1 := by
    simpa only [h.val,g.val] using he.eq_of_nhds
  have hp : z.1 ∈ (extChartAt STModel p).source := mem_extChartAt_source p
  obtain ⟨u,hu,hJ,_⟩ := h.read p hp
  obtain ⟨v,hv,hK,_⟩ := g.read p (hh ▸ hp)
  have he' : (fun t => (phaseIn p (c t)).1) =ᶠ[𝓝 0]
    (fun t => (phaseIn p (d t)).1) := he.fun_comp (extChartAt STModel p)
  have hu' : HasDerivAt (fun t => (phaseIn p (c t)).1) u.1 0 :=
    (ContinuousLinearMap.fst ℝ SpaceTimeModel SpaceTimeModel).hasFDerivAt.comp_hasDerivAt 0 hu
  have hv' : HasDerivAt (fun t => (phaseIn p (d t)).1) v.1 0 :=
    (ContinuousLinearMap.fst ℝ SpaceTimeModel SpaceTimeModel).hasFDerivAt.comp_hasDerivAt 0 hv
  have hev : u.1 = v.1 := hu'.unique (hv'.congr_of_eventuallyEq he')
  have heJ : chartForward p z.1 J = chartForward p z.1 K := by
    exact hJ.symm.trans (hev.trans (hK.trans (congrArg (fun x => chartForward p x K) hh.symm)))
  exact (chartBackward_forward p z.1 hp J).symm.trans
    ((congrArg (chartBackward p z.1) heJ).trans (chartBackward_forward p z.1 hp K))

variable {p q : M} {s : ℝ} {F G : ℝ × SpaceModel → GeodesicState}
    (a : ActualEndUnitSphere) {v : SpaceModel}

include H in
theorem beam_label_position_independent
    (hF : DifferentiableAt ℝ F (s,a.val)) (hG : DifferentiableAt ℝ G (s,a.val))
    (hp : (F (s,a.val)).1 ∈ (extChartAt STModel p).target)
    (hq : (G (s,a.val)).1 ∈ (extChartAt STModel q).target)
    (he : ∀ᶠ b in 𝓝 a.val, b ∈ ActualEndUnitSphere →
      (phaseOut p (F (s,b))).1 = (phaseOut q (G (s,b))).1)
    (hv : inner ℝ a.val v = 0) :
    beamPositionCLM p F (s,a.val) v = beamPositionCLM q G (s,a.val) v := by
  let c := actualSphereJet a v
  have hc := actualSphereJet_deriv a v
  have hc₀ : c 0 = a.val := actualSphereJet_zero _ _
  have ht : Tendsto c (𝓝 0) (𝓝 a.val) := hc₀ ▸ hc.continuousAt.tendsto
  have hE : (fun t => (phaseOut p (F (s,c t))).1) =ᶠ[𝓝 0]
      (fun t => (phaseOut q (G (s,c t))).1) := by
    filter_upwards [ht.eventually he] with t ht'
    exact ht' (actualSphereJet_mem a v hv t)
  exact (H.beamPhaseJet hF hp hc hc₀).position_unique (H.beamPhaseJet hG hq hc hc₀) hE

end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.PhaseJet.position_unique
#print axioms EMClassification.ClassificationInput.beam_label_position_independent
