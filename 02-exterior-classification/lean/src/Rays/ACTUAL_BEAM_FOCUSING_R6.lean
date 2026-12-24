import RAY_ACTUAL_AREA_BRIDGES_R4
import RAY_ACTUAL_BEAM_METRIC_READ
import RAY_ACTUAL_REVERSE_GRAM_JET
import RAY_ACTUAL_GRAM_NONNEG_R3
import RAY_ACTUAL_BEAM_MATCH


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
    {R : ℝ} {hR : H.R < R} {E : H.ActualSphereRay x0 hR}
    {s : ℝ} {k : SpaceTimeModel} {f : PhaseMap M}
    {p : M} {F : ℝ × SpaceModel → GeodesicState}

def beamGram (H : ClassificationInput (M:=M) (S:=S)) (p : M)
    (F : ℝ × SpaceModel → GeodesicState) (a v w : SpaceModel) : ℝ → ℝ := fun t =>
  let B := chartB (coordTensor H.g p) (F (t,a)).1
  let J := (fderiv ℝ F (t,a) (0,v)).1
  let K := (fderiv ℝ F (t,a) (0,w)).1
  rayGramDet (B J J) (B J K) (B K K)

set_option maxHeartbeats 900000 in
theorem Shot.beam_gram_point (h : E.Shot E.start s k f) (hs : H.GoodSphere R)
    (hF : DifferentiableAt ℝ F (s,E.final.val))
    (hp : H.coverPoint x0 E.start ∈ (extChartAt STModel p).source)
    (hval : F (s,E.final.val) = phaseIn p (H.coverPoint x0 E.start,k))
    (heq : ∀ᶠ a in 𝓝 E.final.val, a ∈ ActualEndUnitSphere →
      phaseOut p (F (s,a)) = f a)
    {v w : SpaceModel} (hv : inner ℝ E.final.val v = 0) (hw : inner ℝ E.final.val w = 0)
    (hx : HasDerivAt (fun t => (F (t,E.final.val)).1) (-(F (s,E.final.val)).2) s)
    (hJ : HasDerivAt (fun t => (fderiv ℝ F (t,E.final.val) (0,v)).1)
      (-(fderiv ℝ F (s,E.final.val) (0,v)).2) s)
    (hK : HasDerivAt (fun t => (fderiv ℝ F (t,E.final.val) (0,w)).1)
      (-(fderiv ℝ F (s,E.final.val) (0,w)).2) s) :
    0 ≤ beamGram H p F E.final.val v w s ∧
      ∃ d, HasDerivAt (beamGram H p F E.final.val v w) d s ∧
        (0 < beamGram H p F E.final.val v w s → d < 0) := by
  let b := (s,E.final.val)
  let z := F b
  let B : ChartBilinear := H.g (H.coverPoint x0 E.start)
  let C := chartB (coordTensor H.g p) z.1
  let L := beamPositionCLM p F b
  let P := H.beamCovCLM p F b
  let Jc := (fderiv ℝ F b (0,v)).1
  let Kc := (fderiv ℝ F b (0,w)).1
  let Pc := covVariation (coordTensor H.g p) z (fderiv ℝ F b (0,v))
  let Qc := covVariation (coordTensor H.g p) z (fderiv ℝ F b (0,w))
  have hz : (F b).1 ∈ (extChartAt STModel p).target := by
    rw [show F b = _ from hval]
    exact (extChartAt STModel p).map_source hp
  have hy : phaseOut p (F b) = (H.coverPoint x0 E.start,k) := by
    rw [show F b = _ from hval,phaseOut_in _ hp]
  have hPair (X Y : SpaceTimeModel) :
      C (chartForward p (H.coverPoint x0 E.start) X)
        (chartForward p (H.coverPoint x0 E.start) Y) = B X Y := by
    have hp' := H.beam_metric_read hz X Y
    rw [hy] at hp'
    exact hp'
  have hPos (u : SpaceModel) : chartForward p (H.coverPoint x0 E.start) (L u) =
      (fderiv ℝ F b (0,u)).1 := by
    have hi := beamPosition_written hz u
    rw [hy] at hi
    exact hi
  have hCov (u : SpaceModel) : chartForward p (H.coverPoint x0 E.start) (P u) =
      covVariation (coordTensor H.g p) z (fderiv ℝ F b (0,u)) := by
    have hi := H.beamCov_written hz u
    rw [hy] at hi
    exact hi
  have hij (u v : SpaceModel) : C (fderiv ℝ F b (0,u)).1 (fderiv ℝ F b (0,v)).1 =
      B (L u) (L v) := by
    rw [← hPos u,← hPos v]
    exact hPair _ _
  have hip (u v : SpaceModel) : C (fderiv ℝ F b (0,u)).1
      (covVariation (coordTensor H.g p) z (fderiv ℝ F b (0,v))) = B (L u) (P v) := by
    rw [← hPos u,← hCov v]
    exact hPair _ _
  have hsym : ∀ u v, B u v = B v u := actualMetric_symmetry H.g H.lorentz _
  have hTr (v w : SpaceModel) (hv : inner ℝ E.final.val v = 0)
      (hw : inner ℝ E.final.val w = 0) :=
    h.beam_trace_identified hs hF hp hval heq (LabelJet.of_tangent E v hv) (LabelJet.of_tangent E w hw)
  have hperp (u : SpaceModel) (hu : inner ℝ E.final.val u = 0) : B k (L u) = 0 :=
    (hTr u u hu hu).1
  have hk := h.null_at Relation.ReflTransGen.refl
  have hkn := h.tangent_nonzero
  have hnonneg (u : SpaceTimeModel) (hu : B k u = 0) : 0 ≤ B u u :=
    actualLorentz_nullPerp_nonnegative H.g H.lorentz _ k u hkn hk hu
  have hD : beamGram H p F E.final.val v w s = rayGramDet (B (L v) (L v)) (B (L v) (L w)) (B (L w) (L w)) := by
    unfold beamGram
    change rayGramDet (C Jc Jc) (C Jc Kc) (C Kc Kc) = _
    rw [show C Jc Jc = _ from hij v v,show C Jc Kc = _ from hij v w,show C Kc Kc = _ from hij w w]
  refine ⟨?_,?_⟩
  · rw [hD]
    exact rayGramDet_of_nullPerp_nonneg B k (L v) (L w) hnonneg (hsym _ _) (hperp v hv) (hperp w hw)
  · have hg := actualMetricConnectionAt H.g H.g_smooth H.lorentz p z.1 hz
    have hder := reverse_screen_gram_jet hg hx hJ hK (chartB_symm H.g H.lorentz p z.1)
    let d := -(2 * (C Kc Kc * C Jc Pc - C Jc Kc * (C Kc Pc + C Jc Qc) + C Jc Jc * C Kc Qc))
    refine ⟨d,?_,?_⟩
    · unfold beamGram
      simpa only [d, C, Jc, Kc, Pc, Qc, z, b, covVariation, SpaceModel] using hder
    intro hDpos
    rw [hD] at hDpos
    have ha := hnonneg _ (hperp v hv)
    have hapos := rayGramDet_pos_first ha hDpos
    have hspos := rayGramDet_pos_schur hapos hDpos
    have htr := beam_orthonormal_trace_pos L P
      (fun a b ha hb => (hTr a b ha hb).2.2) hperp hv hw hapos hspos
    dsimp only [d]
    rw [show C Kc Kc = _ from hij w w,show C Jc Pc = _ from hip v v,
      show C Jc Kc = _ from hij v w,show C Kc Pc = _ from hip w v,
      show C Jc Qc = _ from hip v w,show C Jc Jc = _ from hij v v,
      show C Kc Qc = _ from hip w w]
    exact rayGramDet_reverse_rate_neg ha hDpos htr

end ActualSphereRay
end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.ActualSphereRay.Shot.beam_gram_point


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
    {R : ℝ} {hR : H.R < R} {E : H.ActualSphereRay x0 hR}
    {s : ℝ} {k : SpaceTimeModel} {f : PhaseMap M}

/-- Pointwise C30R §3.2 focusing for the actual smooth beam from the
original large translated sphere. Positive Gram area has strictly
negative derivative in past affine time; the determinant is
nonnegative even when its rank drops. -/
theorem Shot.actual_beam_gram_rate (h : E.Shot E.start s k f) (hs : H.GoodSphere R) :
    ∃ p, ∃ F : ℝ × SpaceModel → GeodesicState,
      ContDiffAt ℝ (1+1) F (s,E.final.val) ∧
      F (s,E.final.val) = phaseIn p (H.coverPoint x0 E.start,k) ∧
      (∀ᶠ b in 𝓝 (s,E.final.val), b.2 ∈ ActualEndUnitSphere →
        (F b).1 ∈ (extChartAt STModel p).target ∧
        H.Flight b.1 (phaseOut p (F b)) (H.sphereState E.time R b.2)) ∧
      ∀ v w, inner ℝ E.final.val v = 0 → inner ℝ E.final.val w = 0 →
        let D := beamGram H p F E.final.val v w
        0 ≤ D s ∧ ∃ d, HasDerivAt D d s ∧ (0 < D s → d < 0) := by
  obtain ⟨p,F,hp,hF,hv,hnear,hmatch⟩ := h.beam_match hs
  refine ⟨p,F,hF,hv,hnear,?_⟩
  intro v w hv' hw'
  obtain ⟨hx,hJ⟩ := beam_sphere_label_time_jet E.final v hv' h.pos hF hnear
  obtain ⟨_,hK⟩ := beam_sphere_label_time_jet E.final w hw' h.pos hF hnear
  exact h.beam_gram_point hs (hF.differentiableAt (by decide)) hp hv hmatch hv' hw' hx hJ hK

end ActualSphereRay
end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.ActualSphereRay.Shot.actual_beam_gram_rate
