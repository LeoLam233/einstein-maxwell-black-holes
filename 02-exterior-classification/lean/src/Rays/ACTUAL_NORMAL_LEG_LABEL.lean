import RAY_ACTUAL_BEAM_TERMINAL_R3
import RAY_ACTUAL_BACKWARD_GERM_RECHART_R3
import RAY_ACTUAL_NORMAL_LEG_GERM
import RAY_ACTUAL_GERM_RETREAT_MATCH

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
    {x y : actualPathClassCover x0} {R : ℝ} {hR : H.R < R} {E : H.ActualSphereRay x0 hR}
    {s : ℝ} {k : SpaceTimeModel} {f : PhaseMap M}

theorem normalLeg_compose_label {r s : ℝ} {p : M}
    (L : H.NormalLeg x0 x y) (hr : 0 < r) (j : SpaceTimeModel)
    (he : (show SpaceTimeModel from L.k1) = r • j)
    {F : SpaceModel → GeodesicState} (hF : ContDiffAt ℝ (1+1) F E.final.val)
    (hval : F E.final.val = phaseIn p (H.coverPoint x0 y,j))
    (hp : H.coverPoint x0 y ∈ (extChartAt STModel p).source)
    (hf : ∀ᶠ a in 𝓝 E.final.val, a ∈ ActualEndUnitSphere →
      phaseOut p (F a) = f a ∧ H.Flight s (f a) (H.sphereState E.time R a)) :
    ∃ G : SpaceModel → GeodesicState,
      ContDiffAt ℝ (1+1) G E.final.val ∧
      G E.final.val = phaseIn L.D.center (phaseScale r⁻¹ L.srcPhase) ∧
      ∀ᶠ a in 𝓝 E.final.val, a ∈ ActualEndUnitSphere →
        phaseOut L.D.center (G a) = prev L r f a ∧
        H.Flight (r+s) (prev L r f a) (H.sphereState E.time R a) := by
  let q := L.D.center
  let Z := stateMap (H.rechart p q) ∘ F
  let D := fun a => (r,Z a)
  have hp' : (F E.final.val).1 ∈ (extChartAt STModel p).target := by
    rw [hval]
    exact (extChartAt STModel p).map_source hp
  have hz : phaseOut p (F E.final.val) = (H.coverPoint x0 y,j) := by
    rw [hval,phaseOut_in _ hp]
  have hq' : (phaseOut p (F E.final.val)).1 ∈ (extChartAt STModel q).source := by
    rw [hz]
    exact L.D.at_source L.dst
  have hdval : phaseScale r⁻¹ L.dstPhase = (H.coverPoint x0 y,j) := by
    refine Prod.ext rfl ?_
    change r⁻¹ • (show SpaceTimeModel from L.k1) = j
    rw [he,inv_smul_smul₀ hr.ne']
  have hD : D E.final.val = (r,phaseIn q (phaseScale r⁻¹ L.dstPhase)) := by
    change (r,stateMap (H.rechart p q) (F E.final.val)) = _
    rw [H.rechart_phase_val _ _ hp' hq',hz,hdval]
  have hDcont : ContDiffAt ℝ (1+1) D E.final.val :=
    contDiffAt_const.prodMk ((H.rechart_phase_contDiffAt p q hp' hq').comp _ hF)
  have hdom : D E.final.val ∈ reverseDomain L.D.ivp := by
    rw [hD,phaseScale_read,L.dstPhase_eq]
    exact L.backGerm_domain hr
  refine ⟨L.D.ivp.reverseAt ∘ D, (L.D.ivp.reverseAt_smooth hdom.1 hdom.2).comp _ hDcont, ?_, ?_⟩
  · rw [comp_apply,hD]
    exact L.backGerm_val hr
  · have hsrc : ContinuousAt (fun a => (phaseOut p (F a)).1) E.final.val :=
      ((continuousOn_extChartAt_symm p).continuousAt ((isOpen_extChartAt_target p).mem_nhds hp')).comp
        (f:=Prod.fst ∘ F) hF.continuousAt.fst
    filter_upwards [hf,hF.continuousAt.fst.eventually ((isOpen_extChartAt_target p).eventually_mem hp'),
      hsrc.eventually ((isOpen_extChartAt_source q).eventually_mem hq'),
      hDcont.continuousAt.eventually ((reverseDomain_open L.D.ivp).eventually_mem hdom)]
      with a ha hpt hqt hat
    intro hu
    have ht := ha hu
    have hcoord : D a = (r,phaseIn q (f a)) := by
      change (r,stateMap (H.rechart p q) (F a)) = _
      rw [H.rechart_phase_val _ _ hpt hqt,ht.1]
    rw [hcoord] at hat
    have hmatch := L.backGerm_phase_retreat hat
    have hnext := reverseAt_flight L.D.ivp hat L.D.sub
    have hvsrc : (f a).1 ∈ (extChartAt STModel q).source := ht.1 ▸ hqt
    change H.Flight r _ (phaseOut q (phaseIn q (f a))) at hnext
    rw [phaseOut_in _ hvsrc] at hnext
    change phaseOut q (L.D.ivp.reverseAt (D a)) = _ ∧ _
    rw [hcoord]
    exact ⟨hmatch,(hmatch ▸ hnext).comp ht.2⟩

end ActualSphereRay
end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.ActualSphereRay.normalLeg_compose_label

