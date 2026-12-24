import NULL_AREA_ACTUAL_AFFINE_GRAM_SLOTS_R2
import TOD6_OTHER_END_ACTUAL_BEAMS_TRUE_CHART_CHANGE
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) :=
  ⟨finrank_euclideanSpace_fin⟩
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput.ActualSphereRay
variable {H : ClassificationInput (M:=M) (S:=S)} {x₀ : H.outside}
  {R : ℝ} {hR : H.R < R} {E : H.ActualSphereRay x₀ hR}
  {s : ℝ} {k : SpaceTimeModel} {f : PhaseMap M}
attribute [local instance] actualPathCoverTopology

/-- The columns of ANY local writing of the actual beam have the same
two-slot Gram as the canonical ray. This lets the area formula work
in a fixed original chart over an entire measured source piece. -/
theorem Shot.other_end_any_original_beam_chart_reads_canonical_label_gram
    (h : E.Shot E.start s k f) (hs : H.GoodSphere R)
    (a : ActualEndUnitSphere) (z : LabelPlane)
    (hz : z ∈ (extChartAt LabelPlaneModel a).target)
    (ha : (extChartAt LabelPlaneModel a).symm z = E.final)
    (q : M) (P : ℝ × LabelPlane → SpaceTimeModel)
    (hP : ∀ᶠ y in 𝓝 (s,z), P y ∈ (extChartAt STModel q).target ∧
      H.sphereRayEndpoint R E.time (y.1,(extChartAt LabelPlaneModel a).symm y.2) =
        (extChartAt STModel q).symm (P y)) :
    let V := fun i => fderiv ℝ P (s,z)
      (rayParameterFrame.symm ((EuclideanSpace.basisFun (Fin 3) ℝ) i))
    let B := chartB (coordTensor H.g q) (P (s,z))
    B (V 0) (V 0) = 0 ∧ (∀ i : Fin 2, B (V 0) (V i.succ) = 0) ∧
      canonicalPositionGram H R E.time s E.final
        (fderiv ℝ (writtenSphereLabel a) z (labelAxis 0))
        (fderiv ℝ (writtenSphereLabel a) z (labelAxis 1)) =
      rayGramDet (B (V 1) (V 1)) (B (V 1) (V 2)) (B (V 2) (V 2)) := by
  let y := H.coverPoint x₀ E.start
  let b : ℝ × LabelPlane := (s,z)
  obtain ⟨p,F,hF,hFg,hF0,hNull,hOrth,hGram⟩ := h.actualLabelBeam_columns hs a z hz ha
  have hf := h.flight
  rw [←E.end_state] at hf
  have he : H.sphereRayEndpoint R E.time (s,(extChartAt LabelPlaneModel a).symm z) = y := by
    rw [ha]
    exact congrArg Prod.fst (pastPhase_eq (a:=(s,H.sphereState E.time R E.final)) hf)
  have hpEq := he.symm.trans hFg.self_of_nhds.2
  have hqEq := he.symm.trans hP.self_of_nhds.2
  have hp : y ∈ (extChartAt STModel p).source := hpEq.symm ▸
    (extChartAt STModel p).map_target hFg.self_of_nhds.1
  have hq : y ∈ (extChartAt STModel q).source := hqEq.symm ▸
    (extChartAt STModel q).map_target hP.self_of_nhds.1
  have hFc : F b = extChartAt STModel p y := by rw [hpEq,(extChartAt STModel p).right_inv hFg.self_of_nhds.1]
  have hPc : P b = extChartAt STModel q y := by rw [hqEq,(extChartAt STModel q).right_inv hP.self_of_nhds.1]
  have hG := H.other_end_two_written_beams_are_related_by_the_original_chart_change R E.time a q p b P F hP hFg
  have hG' : P =ᶠ[𝓝 b] H.rechart p q ∘ F := by
    filter_upwards [hG,hFg] with c hc hFc'
    let y' := (extChartAt STModel p).symm (F c)
    have hp' : y' ∈ (extChartAt STModel p).source := (extChartAt STModel p).map_target hFc'.1
    have hF' : F c = extChartAt STModel p y' := ((extChartAt STModel p).right_inv hFc'.1).symm
    change P c = H.rechart p q (F c)
    change P c = extChartAt STModel q y' at hc
    rw [hF',H.rechart_val hp' q]
    exact hc
  have hr := (H.rechart_iso hp hq).smooth.differentiableAt (by decide)
  have hr' : DifferentiableAt ℝ (H.rechart p q) (F b) := by
    rw [hFc]
    exact hr
  have hd := hr'.hasFDerivAt.comp b ((hF.differentiableAt (by simp)).hasFDerivAt)
  have hDer (u : ℝ × LabelPlane) :
      fderiv ℝ P b u = fderiv ℝ (H.rechart p q) (F b) (fderiv ℝ F b u) := by
    rw [hG'.fderiv_eq,hd.fderiv]
    rfl
  let W := fun i => fderiv ℝ F b (rayParameterFrame.symm ((EuclideanSpace.basisFun (Fin 3) ℝ) i))
  let V := fun i => fderiv ℝ P b (rayParameterFrame.symm ((EuclideanSpace.basisFun (Fin 3) ℝ) i))
  let Bp := chartB (coordTensor H.g p) (F b)
  let Bq := chartB (coordTensor H.g q) (P b)
  have hPair (i j : Fin 3) : Bq (V i) (V j) = Bp (W i) (W j) := by
    change Bq (fderiv ℝ P b _) (fderiv ℝ P b _) = _
    rw [hDer,hDer]
    have hh := (H.rechart_iso hp hq).pair (W i) (W j)
    simpa only [Bq,Bp,hFc,hPc,H.rechart_val hp q] using hh
  change Bq (V 0) (V 0) = 0 ∧ (∀ i : Fin 2, Bq (V 0) (V i.succ) = 0) ∧ _
  refine ⟨(hPair 0 0).trans hNull,fun i => (hPair _ _).trans (hOrth i),?_⟩
  change _ = rayGramDet (Bq (V 1) (V 1)) (Bq (V 1) (V 2)) (Bq (V 2) (V 2))
  rw [hPair,hPair,hPair]
  exact hGram

end ClassificationInput.ActualSphereRay
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualSphereRay.Shot.other_end_any_original_beam_chart_reads_canonical_label_gram

