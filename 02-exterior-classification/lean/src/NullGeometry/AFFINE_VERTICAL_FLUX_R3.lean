import NULL_AREA_VERTICAL_GLOBAL_R2
import NULL_AREA_VERTICAL_TRIM_R3
import NULL_AREA_COMPACT_FACES
import NULL_AREA_HORIZONTAL_BOX_FRAME_R2
import NULL_AREA_ACTUAL_BEAM_BOX_HIT_COORDS

open Set Filter Function MeasureTheory
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- The vertical part of the genuine affine-box divergence integral
equals the same weighted field evaluated on the actual graph.
The artificial lower face is paid by compact support. -/
theorem nullArea_affine_vertical_flux (b : SpaceModel → ℝ) (hb : Continuous b)
    (b₀ : ℝ) (hb₀ : ∀ x, b₀ ≤ b x) {W : SpaceTimeModel → ℝ}
    (hW : ContDiff ℝ 1 W) (hK : HasCompactSupport W) :
    let J := fluxBoxFrame 1 (by norm_num)
    let A : Set SpaceTimeModel := {z | z 0 < b (nullAreaGraphProjection z)}
    (∫ z in A, fderiv ℝ W z (eAxis 0)) =
      ∫ x : SpaceModel, W (J (b x,x)) := by
  let J := fluxBoxFrame 1 (by norm_num)
  let E : (SpaceModel × ℝ) ≃ᵐ SpaceTimeModel :=
    (MeasurableEquiv.prodComm : (SpaceModel × ℝ) ≃ᵐ (ℝ × SpaceModel)).trans
      J.toHomeomorph.toMeasurableEquiv
  let L : SpaceModel × ℝ →L[ℝ] SpaceTimeModel :=
    J.toContinuousLinearMap.comp ((ContinuousLinearMap.snd ℝ SpaceModel ℝ).prod
      (ContinuousLinearMap.fst ℝ SpaceModel ℝ))
  have hLE (p : SpaceModel × ℝ) : L p = E p := rfl
  have hE : MeasurePreserving E := by
    have hswap : MeasurePreserving (MeasurableEquiv.prodComm : (SpaceModel × ℝ) ≃ᵐ
      (ℝ × SpaceModel)) := Measure.measurePreserving_swap
    have hJ : MeasurePreserving J.toHomeomorph.toMeasurableEquiv.symm :=
      nullArea_fluxBoxFrame_symm_measurePreserving
    exact hswap.trans hJ.symm
  let Q := W ∘ L
  have hQ : ContDiff ℝ 1 Q := hW.comp L.contDiff
  have hAxis : L (0,1) = eAxis 0 := by
    change J (1,0) = _
    rw [fluxBoxFrame_vertical]
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [chronologyFixedTimeVector,eAxis]
    · simp [chronologyFixedTimeVector,eAxis,Fin.succ_ne_zero]
  have hD (p : SpaceModel × ℝ) :
      fderiv ℝ Q p (0,1) = fderiv ℝ W (E p) (eAxis 0) := by
    have hw : DifferentiableAt ℝ W (L p) := hW.differentiable (by decide) _
    change fderiv ℝ (W ∘ L) p (0,1) = _
    rw [(hw.hasFDerivAt.comp p L.hasFDerivAt).fderiv]
    change fderiv ℝ W (L p) (L (0,1)) = _
    rw [hLE,hAxis]
  have hI : Integrable (fun p => fderiv ℝ Q p (0,1)) (volume.prod volume) := by
    have h := hE.integrable_comp_of_integrable (nullArea_partial_integrable volume hW hK (eAxis 0))
    exact h.congr (Filter.Eventually.of_forall fun p => (hD p).symm)
  have hEread (p : SpaceModel × ℝ) : (E p) 0 = p.2 ∧ nullAreaGraphProjection (E p) = p.1 :=
    nullArea_fluxBoxFrame_one_coords p.2 p.1
  obtain ⟨a,c,_,hFaces⟩ := nullArea_compact_faces (axisRead 0) (axisRead 0).continuous hK
  let l := min b₀ a
  have hzero (p : SpaceModel × ℝ) (hp : p.2 ≤ l) :
      W (E p) = 0 ∧ fderiv ℝ W (E p) (eAxis 0) = 0 := by
    have hn : axisRead 0 (E p) ∉ Ioo a c := by
      change (E p) 0 ∉ Ioo a c
      rw [(hEread p).1]
      exact fun hh => (not_lt_of_ge (hp.trans (min_le_right _ _))) hh.1
    exact ⟨(hFaces _ hn).1,(hFaces _ hn).2 _⟩
  have hv := nullArea_vertical_global (volume : Measure SpaceModel) hb
    (fun x => (min_le_left b₀ a).trans (hb₀ x)) hQ
    (fun x => (hzero (x,l) le_rfl).1) hI
  let A : Set SpaceTimeModel := {z | z 0 < b (nullAreaGraphProjection z)}
  have hA : MeasurableSet A := measurableSet_lt (axisRead 0).continuous.measurable
    ((hb.comp nullAreaGraphProjection.continuous).measurable)
  change (∫ z in A, fderiv ℝ W z (eAxis 0)) = _
  rw [← integral_indicator hA,← hE.integral_comp']
  have he : A.indicator (fun z => fderiv ℝ W z (eAxis 0)) ∘ E =
      (fun p : SpaceModel × ℝ => (Iio (b p.1)).indicator (fun t => fderiv ℝ Q (p.1,t) (0,1)) p.2) := by
    classical
    funext p
    change A.indicator (fun z => fderiv ℝ W z (eAxis 0)) (E p) = _
    rw [Set.indicator_apply,Set.indicator_apply]
    have he' : E p ∈ A ↔ p.2 ∈ Iio (b p.1) := by
      change (E p) 0 < b (nullAreaGraphProjection (E p)) ↔ _
      rw [(hEread p).1,(hEread p).2]
      rfl
    simp only [he',hD,Prod.mk.eta]
  change (∫ p : SpaceModel × ℝ,
    (A.indicator (fun z => fderiv ℝ W z (eAxis 0)) ∘ E) p) = _
  rw [he]
  exact (nullArea_vertical_trim (volume : Measure SpaceModel) b
    (fun p => fderiv ℝ Q p (0,1)) (fun p hp => (hD p).trans (hzero p hp).2)).trans hv

end
end EMClassification
#print axioms EMClassification.nullArea_affine_vertical_flux
