import NULL_AREA_ACTUAL_LABEL_BEAM_COLUMNS_R5
import NULL_AREA_ACTUAL_BEAM_BOX_FDERIV_R2
import NULL_AREA_ACTUAL_BOX_PAIR_R2
import NULL_AREA_ACTUAL_PHYSICAL_SCREEN_WEIGHT_R2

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

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput.ActualSphereRay
variable {H : ClassificationInput (M:=M) (S:=S)} {x₀ : H.outside}
  {R : ℝ} {hR : H.R < R} {E : H.ActualSphereRay x₀ hR}
  {s : ℝ} {k : SpaceTimeModel} {f : PhaseMap M}

/-- The physical derivative hypotheses in the Gram flux law for the
single original beam written in a genuine affine graph box. The
transverse Gram area is the exact canonical ray area already used
in the monotonicity proof. -/
theorem Shot.actualAffineBeam_gram_slots (h : E.Shot E.start s k f) (hs : H.GoodSphere R)
    (a : ActualEndUnitSphere) (z : LabelPlane)
    (hz : z ∈ (extChartAt LabelPlaneModel a).target)
    (ha : (extChartAt LabelPlaneModel a).symm z = E.final)
    (q : M) (z₀ : SpaceTimeModel) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    (hq : H.coverPoint x₀ E.start ∈ (extChartAt STModel q).source)
    (hvert : FutureTimelike H.g H.timeDirection (H.coverPoint x₀ E.start)
      (chartBackward q (H.coverPoint x₀ E.start) (L (eAxis 0)))) :
    let c := rayParameterFrame (s,z)
    let P := H.actualBeamBoxWrite R E.time a q z₀ L
    let G := nullFluxBoxMetric (coordTensor H.g q) z₀ L
    let U := fun i => fderiv ℝ P c ((EuclideanSpace.basisFun (Fin 3) ℝ) i)
    let B := chartB G (P c)
    let Δ := rayGramDet (B (U 1) (U 1)) (B (U 1) (U 2)) (B (U 2) (U 2))
    (∀ u v, B u v = B v u) ∧ B (U 0) (U 0) = 0 ∧
      (∀ i : Fin 2, B (U 0) (U i.succ) = 0) ∧
      0 < B (eAxis 0) (U 0) ∧ 0 ≤ Δ ∧
      canonicalPositionGram H R E.time s E.final
        (fderiv ℝ (writtenSphereLabel a) z (labelAxis 0))
        (fderiv ℝ (writtenSphereLabel a) z (labelAxis 1)) = Δ := by
  let b : ℝ × LabelPlane := (s,z)
  let c := rayParameterFrame b
  let y := H.coverPoint x₀ E.start
  let Ept := H.sphereRayEndpoint R E.time (s,(extChartAt LabelPlaneModel a).symm z)
  have hFl := h.flight
  rw [← E.end_state] at hFl
  have hEnd : Ept = y := by
    change H.sphereRayEndpoint R E.time (s,(extChartAt LabelPlaneModel a).symm z) = y
    rw [ha]
    exact congrArg Prod.fst (pastPhase_eq (a:=(s,H.sphereState E.time R E.final)) hFl)
  obtain ⟨p,A,hA,hg,hV0,hNull,hOrth,hGram⟩ := h.actualLabelBeam_columns hs a z hz ha
  let P := H.actualBeamBoxWrite R E.time a q z₀ L
  let G := nullFluxBoxMetric (coordTensor H.g q) z₀ L
  let Q := EuclideanSpace.basisFun (Fin 3) ℝ
  let V := fun i => fderiv ℝ A b (rayParameterFrame.symm (Q i))
  let U := fun i => fderiv ℝ P c (Q i)
  let B := chartB G (P c)
  let Bp := chartB (coordTensor H.g p) (A b)
  let Bq := chartB (coordTensor H.g q) (extChartAt STModel q y)
  have hAt : A b ∈ (extChartAt STModel p).target := hg.self_of_nhds.1
  have hE : y = (extChartAt STModel p).symm (A b) := hEnd.symm.trans hg.self_of_nhds.2
  have hp : y ∈ (extChartAt STModel p).source := hE.symm ▸ (extChartAt STModel p).map_target hAt
  have hAp : A b = extChartAt STModel p y := by rw [hE,(extChartAt STModel p).right_inv hAt]
  have hEqQ : z₀ + L (P c) = extChartAt STModel q y := by
    unfold P actualBeamBoxWrite
    change z₀ + L (L.symm (extChartAt STModel q
      (H.sphereRayEndpoint R E.time ((rayParameterFrame.symm c).1,
        (extChartAt LabelPlaneModel a).symm (rayParameterFrame.symm c).2)) - z₀)) = _
    rw [L.apply_symm_apply,show rayParameterFrame.symm c = b from rayParameterFrame.symm_apply_apply b]
    change z₀ + ((extChartAt STModel q) Ept - z₀) = _
    rw [hEnd]
    abel
  let J := fderiv ℝ (H.rechart p q) (A b)
  have hqE : Ept ∈ (extChartAt STModel q).source := by rw [hEnd]; exact hq
  have hU (i : Fin 3) : L (U i) = J (V i) := by
    have hd := H.actualBeamBoxWrite_fderiv_of_chart a p q z₀ L
      (hA.differentiableAt (by decide)) hg hqE (Q i)
    change U i = L.symm (J (V i)) at hd
    rw [hd,L.apply_symm_apply]
  have hPair (u v : SpaceTimeModel) : B u v = Bq (L u) (L v) := by
    change chartB (nullFluxBoxMetric (coordTensor H.g q) z₀ L) (P c) u v = _
    rw [nullFluxBoxMetric_bilinear,hEqQ]
  have hEqChart : H.rechart p q (A b) = extChartAt STModel q y := by rw [hAp,H.rechart_val hp q]
  have hPair' (u v : SpaceTimeModel) : Bq (J u) (J v) = Bp u v := by
    have hh := (H.rechart_iso hp hq).pair u v
    simpa only [Bq,Bp,J,hAp,H.rechart_val hp q] using hh
  have hUV (i j : Fin 3) : B (U i) (U j) = Bp (V i) (V j) := by
    rw [hPair,hU,hU,hPair']
  have hK : L (U 0) = -chartForward q y k := by
    rw [hU,show V 0 = -chartForward p y k from hV0]
    change fderiv ℝ (H.rechart p q) (A b) (-chartForward p y k) = _
    rw [map_neg,hAp,H.rechart_deriv hp hq k]
  have hO₁ : Bq (-chartForward q y k) (L (U 1)) = 0 := by
    rw [← hK,← hPair,hUV]
    exact hOrth 0
  have hO₂ : Bq (-chartForward q y k) (L (U 2)) = 0 := by
    rw [← hK,← hPair,hUV]
    exact hOrth 1
  have hkFuture : FutureCausal H.g H.timeDirection y k := by
    obtain ⟨_,Lg,_,r,hr,hk⟩ := h.front
    rw [hk]
    change H.g y (r • Lg.k0) (r • Lg.k0) ≤ 0 ∧ H.g y (r • Lg.k0) (H.timeDirection y) < 0
    simp only [map_smul,smul_apply,smul_eq_mul]
    exact ⟨mul_nonpos_of_nonneg_of_nonpos hr.le (mul_nonpos_of_nonneg_of_nonpos hr.le Lg.k0_causal.1),
      mul_neg_of_pos_of_neg hr Lg.k0_causal.2⟩
  have hScreen := nullArea_chart_physical_screen_weight H.g H.lorentz H.timeDirection q y hq
    (H.timelike_direction y) hkFuture (L (eAxis 0)) (L (U 1)) (L (U 2)) hvert hO₁ hO₂
  refine ⟨?_,hUV 0 0 |>.trans hNull,fun i => (hUV 0 i.succ).trans (hOrth i),?_,?_,?_⟩
  · intro u v
    rw [hPair,hPair]
    exact chartB_symm H.g H.lorentz q (extChartAt STModel q y) _ _
  · rw [hPair,hK]
    exact hScreen.1
  · change 0 ≤ rayGramDet (B (U 1) (U 1)) (B (U 1) (U 2)) (B (U 2) (U 2))
    rw [hPair,hPair,hPair]
    exact hScreen.2
  · change _ = rayGramDet (B (U 1) (U 1)) (B (U 1) (U 2)) (B (U 2) (U 2))
    rw [hUV,hUV,hUV]
    exact hGram

end ClassificationInput.ActualSphereRay
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualSphereRay.Shot.actualAffineBeam_gram_slots
