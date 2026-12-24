import RAY_ACTUAL_BEAM_FOCUSING_R6
import RAY_ACTUAL_SPHERE_COVERAGE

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

variable {H : ClassificationInput (M:=M) (S:=S)} {x₀ : H.outside}
  {x : actualPathClassCover x₀} {R : ℝ} {hR : H.R < R}
  {E : H.ActualSphereRay x₀ hR} {s : ℝ} {k : SpaceTimeModel} {f : PhaseMap M}

theorem Shot.endpoint_germ (h : E.Shot E.start s k f) (hs : H.GoodSphere R) :
    ∃ p, ∃ F : ℝ × SpaceModel → GeodesicState, ContDiffAt ℝ (1+1) F (s,E.final.val) ∧
      ∀ᶠ b : ℝ × ActualEndUnitSphere in 𝓝 (s,E.final),
        (F (b.1,b.2.val)).1 ∈ (extChartAt STModel p).target ∧
        H.sphereRayEndpoint R E.time b = (extChartAt STModel p).symm (F (b.1,b.2.val)).1 := by
  obtain ⟨p,F,hF,_,hnear,_⟩ := h.actual_beam_gram_rate hs
  let j : ℝ × ActualEndUnitSphere → ℝ × SpaceModel := fun b => (b.1,b.2.val)
  have hj : Continuous j := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  refine ⟨p,F,hF,?_⟩
  have hj' : ContinuousAt j (s,E.final) := hj.continuousAt
  filter_upwards [hj'.tendsto.eventually hnear] with b hb
  obtain ⟨hp,hf⟩ := hb b.2.property
  exact ⟨hp,congrArg Prod.fst (pastPhase_eq (a:=(b.1,H.sphereState E.time R b.2)) hf)⟩

theorem Shot.endpoint_continuous (h : E.Shot E.start s k f) (hs : H.GoodSphere R) :
    ContinuousAt (H.sphereRayEndpoint R E.time) (s,E.final) := by
  obtain ⟨p,F,hF,hg⟩ := h.endpoint_germ hs
  let j : ℝ × ActualEndUnitSphere → ℝ × SpaceModel := fun b => (b.1,b.2.val)
  have hj : Continuous j := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hj' : ContinuousAt j (s,E.final) := hj.continuousAt
  have hF' : ContinuousAt (fun b => (F b).1) (j (s,E.final)) := hF.fst.continuousAt
  have hX : ContinuousAt (fun b => (F (j b)).1) (s,E.final) := hF'.comp hj'
  have hp := hg.self_of_nhds.1
  have hC := ((continuousOn_extChartAt_symm p).continuousAt
    ((isOpen_extChartAt_target p).mem_nhds hp)).comp (f:=fun b => (F (j b)).1) hX
  exact hC.congr (hg.mono fun _ hb => hb.2.symm)

end ActualSphereRay
end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.ActualSphereRay.Shot.endpoint_germ
#print axioms EMClassification.ClassificationInput.ActualSphereRay.Shot.endpoint_continuous
