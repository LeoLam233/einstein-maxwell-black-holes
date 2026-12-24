import RAY_ACTUAL_BEAM_GRAM_POSITION
import RAY_ACTUAL_BEAM_FOCUSING_R6

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput
noncomputable section
namespace ActualSphereRay

variable (H : ClassificationInput (M:=M) (S:=S))

structure PositionBeamAt (R time s : ℝ) (a : ActualEndUnitSphere)
    (p : M) (F : ℝ × SpaceModel → GeodesicState) : Prop where
  smooth : ContDiffAt ℝ (1+1) F (s,a.val)
  flight : ∀ᶠ b in 𝓝 (s,a.val), 0 ≤ b.1 → b.2 ∈ ActualEndUnitSphere →
    (F b).1 ∈ (extChartAt STModel p).target ∧
    (∃ k, H.Flight b.1 ((phaseOut p (F b)).1,k) (H.sphereState time R b.2))

variable {H} {R time s : ℝ} {a : ActualEndUnitSphere} {p q : M}
    {F G : ℝ × SpaceModel → GeodesicState}

theorem PositionBeamAt.agree (hF : PositionBeamAt H R time s a p F)
    (hG : PositionBeamAt H R time s a q G) (hs : 0 ≤ s) :
    ∀ᶠ b in 𝓝 a.val, b ∈ ActualEndUnitSphere →
      (phaseOut p (F (s,b))).1 = (phaseOut q (G (s,b))).1 := by
  have hc : Tendsto (fun b : SpaceModel => (s,b)) (𝓝 a.val) (𝓝 (s,a.val)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [hc.eventually hF.flight,hc.eventually hG.flight] with b hb hb'
  intro hi
  obtain ⟨k,hk⟩ := (hb hs hi).2
  obtain ⟨l,hl⟩ := (hb' hs hi).2
  have hh := congrArg (Prod.fst : M × SpaceTimeModel → M) (hk.left hl)
  exact hh

theorem PositionBeamAt.local_time (hF : PositionBeamAt H R time s a p F) :
    ∀ᶠ t in 𝓝 s, PositionBeamAt H R time t a p F := by
  have hc : Tendsto (fun t : ℝ => (t,a.val)) (𝓝 s) (𝓝 (s,a.val)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hproperty : {b : ℝ × SpaceModel | 0 ≤ b.1 → b.2 ∈ ActualEndUnitSphere →
      (F b).1 ∈ (extChartAt STModel p).target ∧
      (∃ k, H.Flight b.1 ((phaseOut p (F b)).1,k) (H.sphereState time R b.2))} ∈ 𝓝 (s,a.val) := hF.flight
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp hproperty
  filter_upwards [hc.eventually (hF.smooth.eventually (by simp)),
      hc.eventually (ho.eventually_mem hx)] with t ht htU
  exact ⟨ht, (ho.eventually_mem htU).mono (fun b hb => hU hb)⟩

open Classical in
def canonicalPositionGram (H : ClassificationInput (M:=M) (S:=S))
    (R time s : ℝ) (a : ActualEndUnitSphere) (v w : SpaceModel) : ℝ :=
  if h : ∃ p F, PositionBeamAt H R time s a p F then
    beamGram H (Classical.choose h) (Classical.choose (Classical.choose_spec h)) a.val v w s
  else 0

theorem PositionBeamAt.canonicalGram_eq (hF : PositionBeamAt H R time s a p F) (hs : 0 ≤ s)
    {v w : SpaceModel} (hv : inner ℝ a.val v = 0) (hw : inner ℝ a.val w = 0) :
    canonicalPositionGram H R time s a v w = beamGram H p F a.val v w s := by
  have hex : ∃ p F, PositionBeamAt H R time s a p F := ⟨p,F,hF⟩
  let q := Classical.choose hex
  let G := Classical.choose (Classical.choose_spec hex)
  have hG : PositionBeamAt H R time s a q G := Classical.choose_spec (Classical.choose_spec hex)
  unfold canonicalPositionGram
  rw [dite_eq_left hex]
  exact beamGram_position_independent a (hG.smooth.differentiableAt (by decide))
    (hF.smooth.differentiableAt (by decide)) (hG.flight.self_of_nhds hs a.property).1
    (hF.flight.self_of_nhds hs a.property).1 (hG.agree hF hs) hv hw

theorem PositionBeamAt.canonicalGram_germ (hF : PositionBeamAt H R time s a p F) (hs : 0 < s)
    {v w : SpaceModel} (hv : inner ℝ a.val v = 0) (hw : inner ℝ a.val w = 0) :
    (fun t => canonicalPositionGram H R time t a v w) =ᶠ[𝓝 s] beamGram H p F a.val v w :=
  (hF.local_time.and (Ioi_mem_nhds hs)).mono (fun _ ⟨ht,ht'⟩ => ht.canonicalGram_eq ht'.le hv hw)


theorem PositionBeamAt.canonicalGram_germ_nonneg (hF : PositionBeamAt H R time s a p F)
    {v w : SpaceModel} (hv : inner ℝ a.val v = 0) (hw : inner ℝ a.val w = 0) :
    (fun t => canonicalPositionGram H R time t a v w) =ᶠ[𝓝[Ici 0] s]
      beamGram H p F a.val v w := by
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hF.local_time,
    self_mem_nhdsWithin] with t ht hpos
  exact ht.canonicalGram_eq hpos hv hw

end ActualSphereRay
end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.ActualSphereRay.PositionBeamAt.agree
#print axioms EMClassification.ClassificationInput.ActualSphereRay.PositionBeamAt.local_time
#print axioms EMClassification.ClassificationInput.ActualSphereRay.PositionBeamAt.canonicalGram_eq
#print axioms EMClassification.ClassificationInput.ActualSphereRay.PositionBeamAt.canonicalGram_germ

#print axioms EMClassification.ClassificationInput.ActualSphereRay.PositionBeamAt.canonicalGram_germ_nonneg
