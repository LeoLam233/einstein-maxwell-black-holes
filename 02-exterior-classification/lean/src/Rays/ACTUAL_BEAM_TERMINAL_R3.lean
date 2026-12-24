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
    {x : actualPathClassCover x0} {R : ℝ} {hR : H.R < R} (E : H.ActualSphereRay x0 hR)
    {s : ℝ} {k : SpaceTimeModel} {f : PhaseMap M}

def beamTerminal (q : M) (b : ℝ × SpaceModel) : ℝ × GeodesicState :=
  (b.1,(H.tailWrite q (E.time,R • b.2),H.helm q (E.time,R • b.2) b.2))

theorem beamTerminal_smooth (q : M) (hs : H.GoodSphere R)
    (hq : H.coverPoint x0 E.finish ∈ (extChartAt STModel q).source) :
    ContDiffAt ℝ ∞ (E.beamTerminal q) (s,E.final.val) := by
  have hq' : H.tailSweep (E.time,R • E.final.val) ∈ (extChartAt STModel q).source := by
    rw [← E.finish_read]
    exact hq
  have ht : ContDiffAt ℝ ∞ (fun a : SpaceModel => (E.time,R • a)) E.final.val :=
    contDiffAt_const.prodMk (contDiffAt_id.const_smul R)
  have hU := hR.trans_eq (H.actualSphereRadius_eq hR E.final).symm
  have hw := (H.tailWrite_smooth hU hq').comp E.final.val ht
  have hh := hs.helm_smooth E.final hq'
  exact contDiffAt_fst.prodMk ((hw.prodMk hh).comp (s,E.final.val) contDiffAt_snd)

theorem beamTerminal_val (q : M) (hs : H.GoodSphere R)
    (hq : H.coverPoint x0 E.finish ∈ (extChartAt STModel q).source) :
    E.beamTerminal q (s,E.final.val) = (s,phaseIn q (H.coverPoint x0 E.finish,E.endTangent)) := by
  have hq' : H.tailSweep (E.time,R • E.final.val) ∈ (extChartAt STModel q).source := by
    rw [← E.finish_read]
    exact hq
  have he : H.sphereState E.time R E.final = (H.coverPoint x0 E.finish,E.endTangent) := E.end_state
  unfold beamTerminal
  rw [← he,hs.state_read E.final hq']

theorem beamTerminal_eventually_read (q : M) (hs : H.GoodSphere R)
    (hq : H.coverPoint x0 E.finish ∈ (extChartAt STModel q).source) :
    ∀ᶠ label in 𝓝 E.final.val, label ∈ ActualEndUnitSphere →
      (H.sphereState E.time R label).1 ∈ (extChartAt STModel q).source ∧
      ∀ t, (E.beamTerminal q (t,label)).2 = phaseIn q (H.sphereState E.time R label) := by
  have hparam : ContinuousAt (fun a : SpaceModel => (E.time,R • a)) E.final.val :=
    continuousAt_const.prodMk (continuousAt_id.const_smul R)
  have hcont : ContinuousAt (fun a : SpaceModel => H.tailSweep (E.time,R • a)) E.final.val :=
    (H.tailSweep_smooth (hR.trans_eq (H.actualSphereRadius_eq hR E.final).symm)).continuousAt.comp
      (f:=fun a : SpaceModel => (E.time,R • a)) hparam
  rw [E.finish_read] at hq
  filter_upwards [hcont.eventually ((isOpen_extChartAt_source q).eventually_mem hq)]
    with label hsource
  intro hunit
  refine ⟨hsource,fun t => ?_⟩
  exact (hs.state_read (p:=q) ⟨label,hunit⟩ hsource).symm

end ActualSphereRay
end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.ActualSphereRay.beamTerminal_smooth
#print axioms EMClassification.ClassificationInput.ActualSphereRay.beamTerminal_val
#print axioms EMClassification.ClassificationInput.ActualSphereRay.beamTerminal_eventually_read
