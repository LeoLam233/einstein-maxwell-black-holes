import TOD6_HORIZON_ACTUAL_GRAPH_DEFINING_TEST_FLUX_R2
import TOD6_ACTUAL_HORIZON_ORIENTED_GRAPH_BOX
import NULL_AREA_PAST_RAY_VERTICAL_SIGN_R5

open Set
open scoped Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput.ActualHorizonGraphBox
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M} {V : Set M}

theorem actual_physical_negative_graph_conormal_future
    (D : H.ActualHorizonGraphBox p V)
    (hVert : FutureTimelike H.g H.timeDirection p (chartBackward p p (D.L (eAxis 0)))) :
    let G := nullFluxBoxMetric (coordTensor H.g p) (extChartAt STModel p p) D.L
    let r := horizonActualGraphDefining D.b
    let k := chartGradient G r 0
    MetricConnectionAt G 0 → IsUnit (G 0).det →
    fderiv ℝ r 0 (eAxis 0) = 1 → chartB G 0 k k = 0 →
    FutureCausal H.g H.timeDirection p (-(chartBackward p p (D.L k))) := by
  dsimp only
  intro hM hDet hOne hNull
  let z := extChartAt STModel p p
  let G := nullFluxBoxMetric (coordTensor H.g p) z D.L
  let r := horizonActualGraphDefining D.b
  let k := chartGradient G r 0
  let F := fun u => chartBackward p p (D.L u)
  let w := F k
  let V₀ := H.timeDirection p
  have hPhys (u v : SpaceTimeModel) : chartB G 0 u v = H.g p (F u) (F v) := by
    unfold G
    rw [nullFluxBoxMetric_bilinear,map_zero,add_zero]
    exact chartB_read_at_source H.g p p (mem_extChartAt_source p) (D.L u) (D.L v)
  have hwv : H.g p w (F (eAxis 0)) = 1 :=
    (hPhys k (eAxis 0)).symm.trans ((hM.symm _ _).trans
      ((chartGradient_pair G r 0 (eAxis 0) hDet).trans hOne))
  have hww : H.g p w w = 0 := (hPhys k k).symm.trans hNull
  have hNe : w ≠ 0 := by
    intro h0
    rw [h0,map_zero] at hwv
    exact zero_ne_one (show (0:ℝ) = 1 from hwv)
  have hNonzero : H.g p w V₀ ≠ 0 := fun h =>
    (not_le_of_gt (H.timelike_direction p))
      (actualLorentz_nullPerp_nonnegative H.g H.lorentz p w V₀ hNe hww h)
  have hPast : 0 < H.g p w V₀ := by
    by_contra! hh
    have hf : FutureCausal H.g H.timeDirection p w := ⟨hww.le,lt_of_le_of_ne hh hNonzero⟩
    have h := actualFutureCausal_pair_timelike_negative H.g H.lorentz H.timeDirection p
      (H.timelike_direction p) hf hVert
    change H.g p w (F (eAxis 0)) < 0 at h
    rw [hwv] at h
    norm_num at h
  change H.g p (-w) (-w) ≤ 0 ∧ H.g p (-w) V₀ < 0
  constructor
  · simp only [map_neg,neg_apply,neg_neg,hww,le_refl]
  · rw [map_neg,neg_apply]
    exact neg_lt_zero.mpr hPast

end ClassificationInput.ActualHorizonGraphBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualHorizonGraphBox.actual_physical_negative_graph_conormal_future