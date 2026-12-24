import RAY_ACTUAL_FLIGHT_IN
import RAY_ACTUAL_BEAM_FROM_SPHERE_R6

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput
noncomputable section
variable (H : ClassificationInput (M:=M) (S:=S))

/-- A written germ of the genuine geodesic backward map. First slot is
elapsed positive time; terminal velocity in the second slot is future-oriented.
The result also carries future-oriented velocity in the starting chart. -/
structure BackwardGermIn (p q : M) (a : BeamCoordinates)
    (f : BeamCoordinates → GeodesicState) : Prop where
  smooth : ContDiffAt ℝ (1+1) f a
  flight : ∀ᶠ b in 𝓝 a, (f b).1 ∈ (extChartAt STModel p).target ∧
    H.FlightIn H.outside b.1 (phaseOut p (f b)) (phaseOut q b.2)

variable {H} {p q z : M} {a : BeamCoordinates}
    {f g : BeamCoordinates → GeodesicState}

theorem reverseAt_germ_in {O : Set SpaceTimeModel} {x : SpaceTimeModel}
    (A : ActualChartIVP (coordTensor H.g p) O x) (ha : a ∈ reverseDomain A)
    (hO : O ⊆ (extChartAt STModel p).target)
    (hU : MapsTo (extChartAt STModel p).symm O H.outside) :
    H.BackwardGermIn p p a A.reverseAt := by
  refine ⟨A.reverseAt_smooth ha.1 ha.2,?_⟩
  filter_upwards [(reverseDomain_open A).eventually_mem ha] with b hb
  obtain ⟨c,hc,h₀,h₁⟩ := A.reverseAt_arc hb.1 hb.2
  have hstart := (hc 0 (left_mem_Icc.mpr hb.1.le)).1
  refine ⟨?_,hb.1.le,phaseOut p ∘ c,congrArg (phaseOut p) h₀,congrArg (phaseOut p) h₁,?_,?_⟩
  · rw [← h₀]
    exact hO hstart
  · intro r hr
    exact geoAt_out (hO (hc r hr).1) (hc r hr).2
  · intro r hr
    exact hU (hc r hr).1

/-- Hold the already-traversed tail duration fixed, but vary the elapsed
total. The head duration absorbs that variation. -/
theorem BackwardGermIn.comp_shift (hTail : H.BackwardGermIn q z a g)
    {r : ℝ} (hHead : H.BackwardGermIn p q (r,g a) f) :
    H.BackwardGermIn p z (r+a.1,a.2)
      (fun b => f (b.1-a.1, g (a.1,b.2))) := by
  let T := fun b : BeamCoordinates => (a.1,b.2)
  let R := fun b : BeamCoordinates => (b.1-a.1, g (T b))
  let c : BeamCoordinates := (r+a.1,a.2)
  have hTval : T c = a := by cases a; rfl
  have hT : ContDiffAt ℝ (1+1) T c :=
    contDiffAt_const.prodMk contDiffAt_snd
  have hRval : R c = (r,g a) := by
    change (r+a.1-a.1, g (T c)) = _
    rw [add_sub_cancel_right,hTval]
  have hR : ContDiffAt ℝ (1+1) R c := by
    have hg := hTail.smooth
    rw [← hTval] at hg
    exact (contDiffAt_fst.sub contDiffAt_const).prodMk (hg.comp c hT)
  refine ⟨?_,?_⟩
  · have hf := hHead.smooth
    rw [← hRval] at hf
    exact hf.comp c hR
  · have htail := hTail.flight
    have hhead := hHead.flight
    rw [← hTval] at htail
    rw [← hRval] at hhead
    filter_upwards [hT.continuousAt.tendsto.eventually htail,
        hR.continuousAt.tendsto.eventually hhead] with b ht hh
    refine ⟨hh.1,?_⟩
    have hc := hh.2.comp ht.2
    change H.FlightIn H.outside (b.1-a.1+a.1) _ (phaseOut z b.2) at hc
    rwa [sub_add_cancel] at hc

end
end ClassificationInput
end EMClassification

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
    {p p' q : M} {a : BeamCoordinates} {f : BeamCoordinates → GeodesicState}

theorem BackwardGermIn.rechartOutput (h : H.BackwardGermIn p q a f)
    (hp' : (phaseOut p (f a)).1 ∈ (extChartAt STModel p').source) :
    H.BackwardGermIn p' q a (stateMap (H.rechart p p') ∘ f) := by
  have hp := h.flight.self_of_nhds.1
  have hs : ContinuousAt (fun b => (phaseOut p (f b)).1) a :=
    ((continuousOn_extChartAt_symm p).continuousAt ((isOpen_extChartAt_target p).mem_nhds hp)).comp
      (f:=Prod.fst ∘ f) h.smooth.continuousAt.fst
  refine ⟨(H.rechart_phase_contDiffAt p p' hp hp').comp a h.smooth,?_⟩
  filter_upwards [h.flight, hs.eventually ((isOpen_extChartAt_source p').eventually_mem hp')]
      with b hb hb'
  rw [comp_apply,H.rechart_phase_val _ _ hb.1 hb']
  rw [phaseOut_in _ hb']
  exact ⟨(extChartAt STModel p').map_source hb',hb.2⟩

end
end ClassificationInput
end EMClassification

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
namespace NormalLeg

variable {H : ClassificationInput (M:=M) (S:=S)} {x0 : H.outside}
    {x y : actualPathClassCover x0} (L : H.NormalLeg x0 x y)

theorem backGermIn {r : ℝ} (hr : 0 < r) :
    H.BackwardGermIn L.D.center L.D.center
      (r,phaseIn L.D.center (phaseScale r⁻¹ L.dstPhase)) L.D.ivp.reverseAt := by
  rw [phaseScale_read,L.dstPhase_eq]
  apply reverseAt_germ_in L.D.ivp (L.backGerm_domain hr) L.D.sub
  intro z hz
  change L.D.chart.symm z ∈ H.outside
  rw [← L.D.project z hz]
  exact (actualPathClassProjection x0 (L.D.lift z)).property

end NormalLeg
end
end ClassificationInput
end EMClassification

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

theorem Shot.hasGermIn (h : E.Shot x s k f) :
    ∃ p q g, H.coverPoint x0 x ∈ (extChartAt STModel p).source ∧
      E.terminalPhase.1 ∈ (extChartAt STModel q).source ∧
      H.BackwardGermIn p q (s,phaseIn q E.terminalPhase) g ∧
      g (s,phaseIn q E.terminalPhase) = phaseIn p (H.coverPoint x0 x,k) := by
  induction h with
  | @last x L r hr he =>
    have hd : phaseScale r⁻¹ L.dstPhase = E.terminalPhase := by
      refine Prod.ext rfl ?_
      change r⁻¹ • (show SpaceTimeModel from L.k1) = E.endTangent
      rw [he,inv_smul_smul₀ hr.ne']
    refine ⟨L.D.center,L.D.center,L.D.ivp.reverseAt,L.D.at_source L.src,
      L.D.at_source L.dst,?_,?_⟩
    · rw [← hd]; exact L.backGermIn hr
    · rw [← hd]; exact L.backGerm_val hr
  | @cons x y L r s k f tail hr he ih =>
    obtain ⟨p,q,g,hp,hq,hg,hv⟩ := ih
    let z := L.D.center
    let a : BeamCoordinates := (s,phaseIn q E.terminalPhase)
    let G := stateMap (H.rechart p z) ∘ g
    have hp' : (phaseOut p (g a)).1 ∈ (extChartAt STModel z).source := by
      rw [show g a = _ from hv,phaseOut_in _ hp]
      exact L.D.at_source L.dst
    have hg' : H.BackwardGermIn z q a G := hg.rechartOutput hp'
    have hG : G a = phaseIn z (H.coverPoint x0 y,k) := by
      rw [show G a = stateMap (H.rechart p z) (g a) from rfl,show g a = _ from hv]
      exact H.rechart_state (z:=(H.coverPoint x0 y,k)) hp (L.D.at_source L.dst)
    have hd : phaseScale r⁻¹ L.dstPhase = (H.coverPoint x0 y,k) := by
      refine Prod.ext rfl ?_
      change r⁻¹ • (show SpaceTimeModel from L.k1) = k
      rw [he,inv_smul_smul₀ hr.ne']
    have he' : G a = phaseIn z (phaseScale r⁻¹ L.dstPhase) := hG.trans (congrArg (phaseIn z) hd).symm
    have hhead : H.BackwardGermIn z z (r,G a) L.D.ivp.reverseAt := by
      rw [he']; exact L.backGermIn hr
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
theorem Shot.hasBeamIn {E : H.ActualSphereRay x0 hR} (h : E.Shot x s k f)
    (hs : H.GoodSphere R) :
    ∃ p, ∃ F : ℝ × SpaceModel → GeodesicState,
      ContDiffAt ℝ (1+1) F (s,E.final.val) ∧
      F (s,E.final.val) = phaseIn p (H.coverPoint x0 x,k) ∧
      (∀ᶠ b in 𝓝 (s,E.final.val), b.2 ∈ ActualEndUnitSphere →
        (F b).1 ∈ (extChartAt STModel p).target ∧
        H.FlightIn H.outside b.1 (phaseOut p (F b)) (H.sphereState E.time R b.2)) := by
  obtain ⟨p,q,g,hp,hq,hg,hv⟩ := h.hasGermIn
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

#print axioms EMClassification.ClassificationInput.reverseAt_germ_in
#print axioms EMClassification.ClassificationInput.BackwardGermIn.comp_shift
#print axioms EMClassification.ClassificationInput.BackwardGermIn.rechartOutput
#print axioms EMClassification.ClassificationInput.NormalLeg.backGermIn
#print axioms EMClassification.ClassificationInput.ActualSphereRay.Shot.hasGermIn
#print axioms EMClassification.ClassificationInput.ActualSphereRay.Shot.hasBeamIn
