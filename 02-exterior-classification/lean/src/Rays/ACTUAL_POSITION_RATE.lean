import RAY_ACTUAL_POSITION_CANONICAL_R2
import RAY_ACTUAL_NORMALIZED_AREA_R2
open Set Filter
open scoped Topology Manifold ContDiff
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput
noncomputable section
namespace ActualSphereRay
variable {H : ClassificationInput (M:=M) (S:=S)} {x₀ : H.outside}
  {R : ℝ} {hR : H.R < R} {E : H.ActualSphereRay x₀ hR}
  {s : ℝ} {k : SpaceTimeModel} {f : PhaseMap M}

theorem Shot.canonicalPositionGram_rate (h : E.Shot E.start s k f) (hs : H.GoodSphere R)
    {v w : SpaceModel} (hv : inner ℝ E.final.val v = 0) (hw : inner ℝ E.final.val w = 0) :
    let D := fun t => canonicalPositionGram H R E.time t E.final v w
    0 ≤ D s ∧ ∃ d, HasDerivAt D d s ∧ (0 < D s → d < 0) := by
  obtain ⟨p,F,hF,_,hnear,hD⟩ := h.actual_beam_gram_rate hs
  have hbeam : PositionBeamAt H R E.time s E.final p F := ⟨hF,hnear.mono (fun _ hb _ ha => ⟨(hb ha).1,_,(hb ha).2⟩)⟩
  have heq := hbeam.canonicalGram_eq h.pos.le hv hw
  obtain ⟨hn,d,hd,hsign⟩ := hD v w hv hw
  refine ⟨?_,d,hd.congr_of_eventuallyEq (hbeam.canonicalGram_germ h.pos hv hw),?_⟩
  · simpa only [heq] using hn
  · intro hh
    apply hsign
    simpa only [heq] using hh

theorem canonicalPositionGram_normalized_antitone {b : ℝ}
    {v w : SpaceModel} (hv : inner ℝ E.final.val v = 0) (hw : inner ℝ E.final.val w = 0)
    (hS : H.GoodSphere R)
    (hinit : ContinuousWithinAt (fun t => canonicalPositionGram H R E.time t E.final v w) (Ici 0) 0)
    (h₀ : 0 < canonicalPositionGram H R E.time 0 E.final v w)
    (hshots : ∀ t ∈ Ioc 0 b, ∃ E' : H.ActualSphereRay x₀ hR,
      E'.final = E.final ∧ E'.time = E.time ∧ ∃ k' f', E'.Shot E'.start t k' f') :
    AntitoneOn (normalizedRayArea (fun t => canonicalPositionGram H R E.time t E.final v w))
      (Icc 0 b) := by
  let D := fun t => canonicalPositionGram H R E.time t E.final v w
  have hD (t : ℝ) (ht : t ∈ Ioc 0 b) :
      0 ≤ D t ∧ ∃ d, HasDerivAt D d t ∧ (0 < D t → d < 0) := by
    obtain ⟨E',hlabel,htime,k',f',h⟩ := hshots t ht
    have hv' : inner ℝ E'.final.val v = 0 := by rwa [hlabel]
    have hw' : inner ℝ E'.final.val w = 0 := by rwa [hlabel]
    have hr := h.canonicalPositionGram_rate hS hv' hw'
    simpa only [D, hlabel, htime] using hr
  classical
  let D' := fun t : ℝ => if h : t ∈ Ioc 0 b then Classical.choose (hD t h).2 else 0
  have hj (t : ℝ) (ht : t ∈ Ioc 0 b) :
      HasDerivAt D (D' t) t ∧ (0 < D t → D' t < 0) := by
    simpa only [D',dite_eq_left ht] using Classical.choose_spec (hD t ht).2
  apply normalizedRayArea_antitone (D':=D')
  · intro t ht
    rcases ht.1.eq_or_lt with h | h
    · subst t
      exact hinit.mono (fun _ hx => hx.1)
    · exact ((hj t ⟨h,ht.2⟩).1.continuousAt).continuousWithinAt
  · intro t ht
    exact (hj t ⟨ht.1,ht.2.le⟩).1
  · intro t ht
    rcases ht.1.eq_or_lt with h | h
    · subst t
      exact h₀.le
    · exact (hD t ⟨h,ht.2⟩).1
  · intro t ht hpos
    exact ((hj t ⟨ht.1,ht.2.le⟩).2 hpos).le

end ActualSphereRay
end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.ActualSphereRay.Shot.canonicalPositionGram_rate

#print axioms EMClassification.ClassificationInput.ActualSphereRay.canonicalPositionGram_normalized_antitone
