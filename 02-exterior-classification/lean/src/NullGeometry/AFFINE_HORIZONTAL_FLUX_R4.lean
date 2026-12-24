import NULL_AREA_VERTICAL_TRIM_R3
import TOD6_HORIZONTAL_PLANE_R3
import TOD6_HORIZONTAL_TRACE_TRANSPORT_R2
import TOD6_HORIZONTAL_FULL
import NULL_AREA_COMPACT_FACES

open Set Filter Function MeasureTheory
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- One of the three original affine horizontal coordinates,
including the complete measure-preserving Fubini readback. -/
theorem nullArea_affine_horizontal_flux {b : SpaceModel → ℝ} {K : NNReal}
    (hb : LipschitzWith K b) {b₀ b₁ : ℝ} (hRange : ∀ x, b x ∈ Icc b₀ b₁)
    (i : Fin 3) {W : SpaceTimeModel → ℝ} (hW : ContDiff ℝ 1 W) (hK : HasCompactSupport W) :
    let J := fluxBoxFrame 1 (by norm_num)
    let A : Set SpaceTimeModel := {z | z 0 < b (nullAreaGraphProjection z)}
    (∫ z in A, fderiv ℝ W z (eAxis i.succ)) =
      -(∫ x : SpaceModel, fderiv ℝ b x (nullAreaWrittenAxis i) * W (J (b x,x))) := by
  let J := fluxBoxFrame 1 (by norm_num)
  let E := (nullAreaHorizontalBoxFrame i).symm
  let A : Set SpaceTimeModel := {z | z 0 < b (nullAreaGraphProjection z)}
  let W' := fun y : LabelPlane => W ∘ nullArea_horizontalPlane i y
  let B := fun (y : LabelPlane) (x : ℝ) => b ((nullAreaBaseSplit i).symm (y,x))
  have hE := (nullAreaHorizontalBoxFrame_preserving i).symm
  have hW' (y : LabelPlane) : ContDiff ℝ 1 (W' y) := hW.comp (nullArea_horizontalPlane_smooth i y)
  have hBs : Continuous (fun p : LabelPlane × ℝ => B p.1 p.2) :=
    hb.continuous.comp ((nullAreaBaseSplit_symm_contDiff i (n:=1)).continuous)
  have hBL (y : LabelPlane) : LipschitzWith (K*‖nullAreaWrittenAxis i‖₊) (B y) := by
    have hh : (B y) = b ∘ nullAreaHorizontalLine ((nullAreaBaseSplit i).symm (y,0)) i :=
      funext fun x => congrArg b (nullAreaBaseSplit_symm_horizontal i _ _)
    rw [hh]
    exact hb.comp (nullAreaHorizontalLine_lipschitz _ _)
  have hD (p : (LabelPlane × ℝ) × ℝ) :
      fderiv ℝ (W' p.1.1) (p.1.2,p.2) (1,0) = fderiv ℝ W (E p) (eAxis i.succ) := by
    let F := nullArea_horizontalPlane i p.1.1
    let z := (p.1.2,p.2)
    have hF := nullArea_horizontalPlane_derivative i p.1.1 z
    have hComp := (hW.differentiable (by decide) (F z)).hasFDerivAt.comp z hF
    change fderiv ℝ (W ∘ F) z (1,0) = _
    rw [hComp.fderiv]
    change fderiv ℝ W (F z) (nullArea_horizontalPlaneLinear i (1,0)) = _
    rw [nullArea_horizontalPlaneLinear_axis]
    congr 1
  have hI : Integrable (fun p : (LabelPlane × ℝ) × ℝ =>
      fderiv ℝ (W' p.1.1) (p.1.2,p.2) (1,0)) ((volume.prod volume).prod volume) :=
    (hE.integrable_comp_of_integrable (nullArea_partial_integrable volume hW hK (eAxis i.succ))).congr
      (Filter.Eventually.of_forall (fun p => (hD p).symm))
  have hTrace := nullArea_horizontalSplit_trace_read i hb hW.continuous hK
  have hCoord (p : (LabelPlane × ℝ) × ℝ) :
      (E p) 0 = p.2 ∧ nullAreaGraphProjection (E p) = (nullAreaBaseSplit i).symm p.1 := by
    rw [show E p = _ from nullArea_horizontalBoxFrame_symm_read i p]
    exact nullArea_fluxBoxFrame_one_coords _ _
  have hi (p : (LabelPlane × ℝ) × ℝ) : (E p) i.succ = p.1.2 := by
    have h := congrArg (fun q : SpaceModel => q i) (hCoord p).2
    change (E p) i.succ = _ at h
    rw [h]
    change Fin.insertNth (α := fun _ : Fin 3 => ℝ) i p.1.2 (fun l => p.1.1 l) i = p.1.2
    exact Fin.insertNth_apply_same i _ _
  obtain ⟨a,c,hac,hF⟩ := nullArea_compact_faces (axisRead i.succ)
    (axisRead i.succ).continuous hK
  have hFaces (y x t) (hx : x ∉ Ioo a c) :
      W' y (x,t) = 0 ∧ fderiv ℝ (W' y) (x,t) (1,0) = 0 := by
    let p : (LabelPlane × ℝ) × ℝ := ((y,x),t)
    have hout : axisRead i.succ (E p) ∉ Ioo a c := by
      change (E p) i.succ ∉ _
      rwa [hi p]
    have h := hF (E p) hout
    exact ⟨h.1,(hD p).trans (h.2 _)⟩
  obtain ⟨u,v,_,hU⟩ := nullArea_compact_faces (axisRead 0) (axisRead 0).continuous hK
  let l := min b₀ u
  have hLower (p : (LabelPlane × ℝ) × ℝ) (hp : p.2 ≤ l) :
      fderiv ℝ (W' p.1.1) (p.1.2,p.2) (1,0) = 0 := by
    rw [hD]
    have hn : axisRead 0 (E p) ∉ Ioo u v := by
      change (E p) 0 ∉ _
      rw [(hCoord p).1]
      exact fun h => not_lt_of_ge (hp.trans (min_le_right _ _)) h.1
    exact (hU _ hn).2 _
  have hFull := nullArea_horizontal_full (volume : Measure LabelPlane) hac hBs hBL
    (l:=l) (h:=b₁) (fun y x => ⟨(min_le_left _ _).trans (hRange _).1,(hRange _).2⟩)
    hW' hFaces hI hTrace.1
  have hA : MeasurableSet A := measurableSet_lt (axisRead 0).continuous.measurable
    (hb.continuous.comp nullAreaGraphProjection.continuous).measurable
  change (∫ z in A, fderiv ℝ W z (eAxis i.succ)) = _
  rw [← integral_indicator hA,← hE.integral_comp']
  have hEq : A.indicator (fun z => fderiv ℝ W z (eAxis i.succ)) ∘ E =
      (fun p : (LabelPlane × ℝ) × ℝ => (Iio (B p.1.1 p.1.2)).indicator
        (fun t => fderiv ℝ (W' p.1.1) (p.1.2,t) (1,0)) p.2) := by
    classical
    funext p
    change A.indicator (fun z => fderiv ℝ W z (eAxis i.succ)) (E p) = _
    rw [Set.indicator_apply,Set.indicator_apply]
    have he' : E p ∈ A ↔ p.2 ∈ Iio (B p.1.1 p.1.2) := by
      change (E p) 0 < b (nullAreaGraphProjection (E p)) ↔ _
      rw [(hCoord p).1,(hCoord p).2]
      rfl
    simp only [he',hD]
  change (∫ p : (LabelPlane × ℝ) × ℝ, (A.indicator
    (fun z => fderiv ℝ W z (eAxis i.succ)) ∘ E) p) = _
  rw [hEq]
  exact (nullArea_vertical_trim (volume.prod volume) (fun p => B p.1 p.2)
    (fun p => fderiv ℝ (W' p.1.1) (p.1.2,p.2) (1,0)) hLower).trans
      (hFull.trans (congrArg Neg.neg hTrace.2))

end
end EMClassification
#print axioms EMClassification.nullArea_affine_horizontal_flux
