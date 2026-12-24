import TOD6_HORIZON_GENERATOR_RADICAL_CONNECTION_FORM_R2
import TOD6_HORIZON_GENERATOR_PULLED_CURVATURE_DETA_R3

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

theorem horizon_generator_pullNabla_composed
    (G : Cov2) (j : SpaceModel → SpaceTimeModel) (k : SpaceTimeModel → SpaceTimeModel)
    (x a : SpaceModel) (hj : DifferentiableAt ℝ j x) (hk : DifferentiableAt ℝ k (j x)) :
    normCutPullNabla G j (k ∘ j) x a =
      chartCovariantVectorSlot G k (j x) (fderiv ℝ j x a) := by
  rw [normCutPullNabla,fderiv_comp x hk hj,ContinuousLinearMap.comp_apply]
  rfl

def horizonGeneratorPulledEta
    (G : Cov2) (j : SpaceModel → SpaceTimeModel) (k : SpaceTimeModel → SpaceTimeModel)
    (t : SpaceTimeModel) (x : SpaceModel) : SpaceModel →L[ℝ] ℝ :=
  (chartB G (j x) (k (j x)) t)⁻¹ •
    ((((chartB G (j x)).flip t).comp (chartCovariantVectorSlot G k (j x))).comp (fderiv ℝ j x))

theorem horizon_generator_pulledEta_reads
    (G : Cov2) (j : SpaceModel → SpaceTimeModel) (k : SpaceTimeModel → SpaceTimeModel)
    (t : SpaceTimeModel) (x a : SpaceModel) :
    horizonGeneratorPulledEta G j k t x a =
      horizonGeneratorConnectionForm G k (j x) t (fderiv ℝ j x a) := by
  unfold horizonGeneratorPulledEta horizonGeneratorConnectionForm
  simp only [smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,smul_eq_mul,div_eq_mul_inv]
  exact mul_comm _ _

theorem horizon_generator_pullNabla_is_pulledEta
    (G : Cov2) (j : SpaceModel → SpaceTimeModel) (k : SpaceTimeModel → SpaceTimeModel)
    (x : SpaceModel) (t : SpaceTimeModel) (hj : DifferentiableAt ℝ j x)
    (hk : DifferentiableAt ℝ k (j x))
    (hD : IsUnit (G (j x)).det) (hT : chartB G (j x) (k (j x)) t ≠ 0)
    (hTan : ∀ a, chartB G (j x) (k (j x)) (fderiv ℝ j x a) = 0)
    (hShape : ∀ u v, chartB G (j x) (k (j x)) u = 0 → chartB G (j x) (k (j x)) v = 0 →
      chartB G (j x) (chartCovariantVectorSlot G k (j x) u) v = 0) :
    ∀ a, normCutPullNabla G j (k ∘ j) x a = horizonGeneratorPulledEta G j k t x a • k (j x) := by
  intro a
  rw [horizon_generator_pullNabla_composed G j k x a hj hk,horizon_generator_pulledEta_reads]
  exact horizon_generator_radical_connection_form G k (j x) t _ hD hT
    (fun w hw => hShape _ w (hTan a) hw)

end
end EMClassification
#print axioms EMClassification.horizon_generator_pullNabla_is_pulledEta
