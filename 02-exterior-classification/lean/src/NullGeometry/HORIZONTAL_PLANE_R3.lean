import NULL_AREA_BASE_SPLIT_LINEAR
import NULL_AREA_ACTUAL_BEAM_BOX_HIT_COORDS
import NULL_AREA_HORIZONTAL_BOX_FRAME_R2

open Set Filter Function MeasureTheory
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- Fixing the other two coordinates gives the actual horizontal
two-plane through the graph box, keeping the true vertical time. -/
def nullArea_horizontalPlane (i : Fin 3) (y : LabelPlane) (p : ℝ × ℝ) : SpaceTimeModel :=
  fluxBoxFrame 1 (by norm_num) (p.2,(nullAreaBaseSplit i).symm (y,p.1))

def nullArea_horizontalPlaneLinear (i : Fin 3) : (ℝ × ℝ) →L[ℝ] SpaceTimeModel :=
  (fluxBoxFrame 1 (by norm_num)).toContinuousLinearMap.comp
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (nullAreaWrittenAxis i)))

theorem nullArea_horizontalPlane_affine (i : Fin 3) (y : LabelPlane) (p : ℝ × ℝ) :
    nullArea_horizontalPlane i y p =
      fluxBoxFrame 1 (by norm_num) (0,nullAreaBaseOtherLinear i y) +
        nullArea_horizontalPlaneLinear i p := by
  let J := fluxBoxFrame 1 (by norm_num)
  change J (p.2,(nullAreaBaseSplit i).symm (y,p.1)) =
    J (0,nullAreaBaseOtherLinear i y) + J (p.2,p.1 • nullAreaWrittenAxis i)
  rw [← map_add,nullAreaBaseSplit_symm_horizontal]
  change J (p.2,nullAreaBaseOtherLinear i y + p.1 • nullAreaWrittenAxis i) =
    J (0 + p.2,nullAreaBaseOtherLinear i y + p.1 • nullAreaWrittenAxis i)
  rw [zero_add]

theorem nullArea_horizontalPlane_smooth (i : Fin 3) (y : LabelPlane) {n : WithTop ℕ∞} :
    ContDiff ℝ n (nullArea_horizontalPlane i y) := by
  have he : nullArea_horizontalPlane i y = fun p =>
      fluxBoxFrame 1 (by norm_num) (0,nullAreaBaseOtherLinear i y) +
        nullArea_horizontalPlaneLinear i p := funext (nullArea_horizontalPlane_affine i y)
  rw [he]
  exact contDiff_const.add (nullArea_horizontalPlaneLinear i).contDiff

theorem nullArea_horizontalPlane_derivative (i : Fin 3) (y : LabelPlane) (p : ℝ × ℝ) :
    HasFDerivAt (nullArea_horizontalPlane i y) (nullArea_horizontalPlaneLinear i) p := by
  have he : nullArea_horizontalPlane i y = fun p =>
      fluxBoxFrame 1 (by norm_num) (0,nullAreaBaseOtherLinear i y) +
        nullArea_horizontalPlaneLinear i p := funext (nullArea_horizontalPlane_affine i y)
  rw [he]
  exact (nullArea_horizontalPlaneLinear i).hasFDerivAt.const_add _

theorem nullArea_horizontalPlaneLinear_axis (i : Fin 3) :
    nullArea_horizontalPlaneLinear i (1,0) = eAxis i.succ := by
  change fluxBoxFrame 1 (by norm_num) (0,(1:ℝ) • nullAreaWrittenAxis i) = eAxis i.succ
  rw [one_smul]
  let v := fluxBoxFrame 1 (by norm_num) (0,nullAreaWrittenAxis i)
  have h := nullArea_fluxBoxFrame_one_coords 0 (nullAreaWrittenAxis i)
  change v 0 = 0 ∧ nullAreaGraphProjection v = nullAreaWrittenAxis i at h
  ext j
  refine Fin.cases ?_ (fun k => ?_) j
  · rw [h.1]
    have hn : (0 : Fin 4) ≠ i.succ := Ne.symm (Fin.succ_ne_zero i)
    simp [eAxis,hn]
  · have he := congrArg (fun z : SpaceModel => z k) h.2
    change v k.succ = (Pi.single i (1:ℝ) : Fin 3 → ℝ) k at he
    change v k.succ = eAxis i.succ k.succ
    rw [he]
    simp [eAxis,Pi.single_apply,Fin.succ_inj]

theorem nullArea_horizontalBoxFrame_symm_read (i : Fin 3) (p : (LabelPlane × ℝ) × ℝ) :
    (nullAreaHorizontalBoxFrame i).symm p = nullArea_horizontalPlane i p.1.1 (p.1.2,p.2) := rfl

end
end EMClassification
#print axioms EMClassification.nullArea_horizontalPlane_affine
#print axioms EMClassification.nullArea_horizontalPlane_smooth
#print axioms EMClassification.nullArea_horizontalPlane_derivative
#print axioms EMClassification.nullArea_horizontalPlaneLinear_axis
#print axioms EMClassification.nullArea_horizontalBoxFrame_symm_read
