import TOD2_NORM_GAUSS_PULL_R5
import GEODESIC_ACTUAL_RICCI_SCREEN_R2

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

theorem horizon_generator_pullNabla_smul
    (G : Cov2) (j V : SpaceModel → SpaceTimeModel) (f : SpaceModel → ℝ)
    (x a : SpaceModel) (hf : DifferentiableAt ℝ f x) (hV : DifferentiableAt ℝ V x) :
    normCutPullNabla G j (fun y => f y • V y) x a =
      fderiv ℝ f x a • V x + f x • normCutPullNabla G j V x a := by
  have hd := (hf.hasFDerivAt.smul hV.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => f y • V y) x = _ at hd
  unfold normCutPullNabla
  rw [hd]
  change _ + chartGamma G (j x) (fderiv ℝ j x a) (f x • V x) = _
  rw [map_smul]
  simp only [add_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,smul_add]
  abel

theorem horizon_generator_pulled_curvature_is_deta
    (G : Cov2) (j V : SpaceModel → SpaceTimeModel)
    (η : SpaceModel → SpaceModel →L[ℝ] ℝ) (x a b : SpaceModel)
    (hM : MetricConnectionAt G (j x))
    (hj : ContDiffAt ℝ (1+1) j x) (hV : ContDiffAt ℝ (1+1) V x)
    (hη : DifferentiableAt ℝ η x)
    (hRadical : ∀ᶠ y in 𝓝 x, ∀ c, normCutPullNabla G j V y c = η y c • V y) :
    normChartCurvature G (j x) (fderiv ℝ j x a) (fderiv ℝ j x b) (V x) =
      (fderiv ℝ (fun y => η y b) x a - fderiv ℝ (fun y => η y a) x b) • V x := by
  rw [← norm_cut_actual_ambient_curvature_pullback G j V x a b hM hj hV]
  have hSlot (a b : SpaceModel) :
      normCutPullNabla G j (fun y => normCutPullNabla G j V y b) x a =
        fderiv ℝ (fun y => η y b) x a • V x + (η x b*η x a) • V x := by
    have hE : (fun y => normCutPullNabla G j V y b) =ᶠ[𝓝 x]
        (fun y => η y b • V y) := hRadical.mono (fun _ hy => hy b)
    have hC : normCutPullNabla G j (fun y => normCutPullNabla G j V y b) x a =
        normCutPullNabla G j (fun y => η y b • V y) x a := by
      simp only [normCutPullNabla] at hE ⊢
      have h₀ := hE.self_of_nhds
      dsimp only at h₀
      rw [hE.fderiv_eq,h₀]
    rw [hC,horizon_generator_pullNabla_smul G j V _ x a
      (hη.clm_apply (differentiableAt_const b)) (hV.differentiableAt (by norm_num)),
      hRadical.self_of_nhds a,smul_smul]
  rw [hSlot a b,hSlot b a,mul_comm (η x b) (η x a),sub_smul]
  abel

end
end EMClassification
#print axioms EMClassification.horizon_generator_pulled_curvature_is_deta
