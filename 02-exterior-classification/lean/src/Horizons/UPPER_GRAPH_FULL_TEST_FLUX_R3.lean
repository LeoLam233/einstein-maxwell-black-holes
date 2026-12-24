import TOD6_HORIZON_SUPPORT_RECTANGULAR_JET_R2
import TOD6_HORIZON_SUPPORT_GRAPH_IMAGE_MEASURE_R3
import TOD6_HORIZON_SUPPORT_SYMMETRIC_ENDPOINTS
import TOD6_HORIZON_ACTUAL_PARAMETER_TEST_JET_R4

open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- The conormal flux of the same upper-support graph vanishes on the
whole spatial model for tests supported in its smaller physical
parameter image. No separate boundary or integrability premise on
the generator integrals is needed. -/
theorem horizon_upper_graph_full_test_flux_zero
    (G : Cov2) (P : SpaceModel → SpaceTimeModel)
    (e : OpenPartialHomeomorph SpaceModel SpaceModel)
    (he : (e : SpaceModel → SpaceModel) = nullAreaGraphProjection ∘ P)
    (φ : SpaceTimeModel → ℝ) (hφ : ContDiff ℝ (1+1) φ)
    {s r : ℝ} (hs : 0 < s) (hsr : s < r)
    (w : LabelPlane → ℝ) (hw : ContinuousOn w (closedBall 0 r)) :
    let F := nullAreaGraphProjection ∘ P
    let B := closedBall (0 : LabelPlane) r
    let R := rayParameterFrame.symm ⁻¹' (Icc (-r) r ×ˢ B)
    let I := rayParameterFrame.symm ⁻¹' (Icc (-s) s ×ˢ closedBall (0 : LabelPlane) s)
    let J := fluxBoxFrame 1 (by norm_num)
    let height := (fun c => P c 0) ∘ e.symm
    let X := fun y : SpaceModel => J (height y,y)
    let Q := EuclideanSpace.basisFun (Fin 3) ℝ
    let U := fun c i => fderiv ℝ P c (Q i)
    (∀ x ∈ R, x ∈ e.source ∧ ContDiffAt ℝ (1+1) P x ∧ (fderiv ℝ F x).det ≠ 0) →
    (∀ x ∈ R, (G (P x)).det < 0 ∧
      (∀ i j, ContDiffAt ℝ 1 (fun y => G y i j) (P x)) ∧
      ∀ u v, chartB G (P x) u v = chartB G (P x) v u) →
    (∀ x ∈ R,
      let A := chartB G (P x)
      let Δ := rayGramDet (A (U x 1) (U x 1)) (A (U x 1) (U x 2)) (A (U x 2) (U x 2))
      let κ := A (eAxis 0) (U x 0)
      (∀ i, A (U x 0) (U x i) = 0) ∧ κ ≠ 0 ∧ 0 ≤ Δ ∧
        (|κ| / κ) * Real.sqrt Δ = w (rayParameterFrame.symm x).2) →
    nullAreaGraphProjection '' tsupport φ ⊆ F '' I →
    (∫ x, nullAreaGraphFluxDensity height (chartVolumeDensity G ∘ X)
      (fun y => J.symm (chartGradient G φ (X y))) x) = 0 := by
  dsimp only
  intro hP hG hW hSupport
  let F := nullAreaGraphProjection ∘ P
  let B := closedBall (0 : LabelPlane) r
  let R := rayParameterFrame.symm ⁻¹' (Icc (-r) r ×ˢ B)
  let D := rayParameterFrame.symm ⁻¹' (Ioc (-r) r ×ˢ B)
  let I := rayParameterFrame.symm ⁻¹' (Icc (-s) s ×ˢ closedBall (0 : LabelPlane) s)
  let Q := EuclideanSpace.basisFun (Fin 3) ℝ
  let U := fun c i => fderiv ℝ P c (Q i)
  let J := fluxBoxFrame 1 (by norm_num)
  let height := (fun c => P c 0) ∘ e.symm
  let X := fun y : SpaceModel => J (height y,y)
  let V := fun y => J.symm (chartGradient G φ (X y))
  let H := fun p : ℝ × LabelPlane =>
    chartB G (P (rayParameterFrame p)) (U (rayParameterFrame p) 0)
      (chartGradient G φ (P (rayParameterFrame p)))
  have hr := hs.trans hsr
  have hab : -r ≤ r := by linarith
  have hDR : D ⊆ R := fun _ h => ⟨⟨h.1.1.le,h.1.2⟩,h.2⟩
  have hID : I ⊆ D := by
    intro x hx
    exact ⟨⟨(neg_lt_neg hsr).trans_le hx.1.1,hx.1.2.trans hsr.le⟩,
      closedBall_subset_closedBall hsr.le hx.2⟩
  have hSrc : D ⊆ e.source := fun x hx => (hP x (hDR hx)).1
  have hD : MeasurableSet D := (measurableSet_Ioc.prod isClosed_closedBall.measurableSet).preimage
    rayParameterFrame.symm.continuous.measurable
  have hFD : MeasurableSet (F '' D) := horizon_support_graph_image_measurable e P he hD hSrc
  have hInj : InjOn F R := by
    rw [show F = (e : SpaceModel → SpaceModel) from he.symm]
    exact e.injOn.mono (fun x hx => (hP x hx).1)
  have hEd := horizon_support_test_symmetric_endpoints P φ hsr hs hInj hSupport
  have hC : ContinuousOn H (Icc (-r) r ×ˢ B) := by
    intro p hp
    have hx : rayParameterFrame p ∈ R := by
      simpa only [R,mem_preimage,ContinuousLinearEquiv.symm_apply_apply] using hp
    exact ((horizon_actual_parameter_test_jet_continuousAt G P φ (Q 0) (hP _ hx).2.1
      (hG _ hx).2.1 (ne_of_lt (hG _ hx).1) hφ.contDiffAt).comp
        rayParameterFrame.continuous.continuousAt).continuousWithinAt
  obtain ⟨hInt,hProd⟩ := horizon_support_rectangular_jet_integrability hab H w hC hw
  have hZero := horizon_null_upper_graph_test_flux_zero G P e he φ (hφ.differentiable (by decide))
    hab B isClosed_closedBall.measurableSet w hSrc
    (fun x hx => (hP x (hDR hx)).2.1) (fun x hx => (hP x (hDR hx)).2.2)
    (fun x hx => (hG x (hDR hx)).2.2)
    (fun y hy t ht => by
      rw [uIcc_of_le hab] at ht
      have hx : rayParameterFrame (t,y) ∈ R := by
        simpa only [R,mem_preimage,ContinuousLinearEquiv.symm_apply_apply,mem_prod] using And.intro ht hy
      exact ⟨((hP _ hx).2.1).differentiableAt (by decide),isUnit_iff_ne_zero.mpr (ne_of_lt (hG _ hx).1)⟩)
    (fun x hx => (hG x (hDR hx)).1)
    (fun x hx => (hW x (hDR hx)).1)
    (fun x hx => (hW x (hDR hx)).2.1)
    (fun x hx => (hW x (hDR hx)).2.2) hInt hEd hProd
  change (∫ x, nullAreaGraphFluxDensity height (chartVolumeDensity G ∘ X) V x) = 0
  rw [horizon_full_graph_flux_eq_restrict G height φ hFD (hSupport.trans (image_mono hID))]
  exact hZero

end
end EMClassification
#print axioms EMClassification.horizon_upper_graph_full_test_flux_zero