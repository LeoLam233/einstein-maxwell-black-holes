import GEODESIC_ACTUAL_PARALLEL_TRANSPORT_R4
import TOD6_HORIZON_GENERATOR_PULLED_CHARTR_DETA
import DOC_ACTUAL_CHART_CENTER_TENSOR_R3

open Set Function
open scoped BigOperators Topology
namespace EMClassification
noncomputable section

def horizonActualRadialCurvatureOperator (G : Cov2) (z v : SpaceTimeModel) :
    SpaceTimeModel →L[ℝ] SpaceTimeModel := -(chartR_first G z v v).toContinuousLinearMap

theorem horizonActualRadialCurvatureOperator_apply (G : Cov2) (z v w : SpaceTimeModel) :
    horizonActualRadialCurvatureOperator G z v w = -chartR G z w v v := rfl

theorem horizon_actual_radial_curvature_operator_continuous
    (G : Cov2) {O : Set SpaceTimeModel} (hΓ : ContinuousOn (chartGamma G) O)
    (hD : ∀ i : Ix4, ContinuousOn (fun z => fderiv ℝ (chartGamma G) z (eAxis i)) O)
    {z v : ℝ → SpaceTimeModel} {I : Set ℝ}
    (hz : ContinuousOn z I) (hv : ContinuousOn v I) (hzO : MapsTo z I O) :
    ContinuousOn (fun t => horizonActualRadialCurvatureOperator G (z t) (v t)) I := by
  let R := fun t => horizonActualRadialCurvatureOperator G (z t) (v t)
  let P := ContinuousLinearMap.smulRightL ℝ SpaceTimeModel SpaceTimeModel
  have hΓ' := hΓ.comp hz hzO
  have hD' (i : Ix4) := (hD i).comp hz hzO
  have hcol (i : Ix4) : ContinuousOn (fun t => R t (eAxis i)) I := by
    have h₁ := ((hD' i).clm_apply hv).clm_apply hv
    have h₂ : ContinuousOn (fun t => fderiv ℝ (chartGamma G) (z t) (v t) (v t) (eAxis i)) I := by
      have he : (fun t => fderiv ℝ (chartGamma G) (z t) (v t) (v t) (eAxis i)) =
          fun t => ∑ j : Ix4, (v t) j • fderiv ℝ (chartGamma G) (z t) (eAxis j) (v t) (eAxis i) := by
        funext t
        have e := congrArg
          (fun w : SpaceTimeModel => fderiv ℝ (chartGamma G) (z t) w (v t) (eAxis i))
          (sum_smul_eAxis (v t)).symm
        calc
          _ = fderiv ℝ (chartGamma G) (z t) (∑ j : Ix4, (v t) j • eAxis j) (v t) (eAxis i) := e
          _ = _ := by simp only [map_sum,map_smul,sum_apply,smul_apply]
      rw [he]
      exact continuousOn_finsetSum _ fun j _ =>
        ((axisRead j).continuous.comp_continuousOn hv).smul
          (((hD' j).clm_apply hv).clm_apply (continuousOn_const (c := eAxis i)))
    have h₃ := (hΓ'.clm_apply (continuousOn_const (c := eAxis i))).clm_apply
      ((hΓ'.clm_apply hv).clm_apply hv)
    have h₄ := (hΓ'.clm_apply hv).clm_apply ((hΓ'.clm_apply hv).clm_apply
      (continuousOn_const (c := eAxis i)))
    exact (((h₁.sub h₂).add h₃).sub h₄).neg
  have heq : R = fun t => ∑ i : Ix4, (axisRead i).smulRight (R t (eAxis i)) := by
    funext t
    ext y : 1
    conv_lhs => rw [← sum_smul_eAxis y,map_sum]
    simp only [sum_apply,map_smul,ContinuousLinearMap.smulRight_apply]
    rfl
  change ContinuousOn R I
  rw [heq]
  exact continuousOn_finsetSum _ fun i _ => (P (axisRead i)).continuous.comp_continuousOn (hcol i)

end
end EMClassification
#print axioms EMClassification.horizonActualRadialCurvatureOperator_apply
#print axioms EMClassification.horizon_actual_radial_curvature_operator_continuous