import TOD6_HORIZON_GENERATOR_PULLED_CHARTR_DETA
import TOD2_NORM_GAUSS_PULL_R5

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem horizon_generator_radial_parallel_cross_second_zero
    (G : Cov2) (j K : E → SpaceTimeModel) (x A B : E)
    (hN : ∀ᶠ y in 𝓝 (j x), MetricConnectionAt G y)
    (hj : ContDiffAt ℝ (1+1) j x) (hK : ContDiffAt ℝ (1+1) K x)
    (hParallel : (fun y => normCutPullNabla G j K y A) =ᶠ[𝓝 x] 0)
    (hCurv : chartR G (j x) (fderiv ℝ j x A) (fderiv ℝ j x B) (K x) = 0) :
    normCutPullNabla G j (fun y => normCutPullNabla G j K y B) x A = 0 := by
  have hComm := norm_cut_actual_ambient_curvature_pullback G j K x A B hN.self_of_nhds hj hK
  rw [← horizon_generator_chartR_eq_normCurvature hN.self_of_nhds hN,hCurv] at hComm
  have hd : fderiv ℝ (fun y => normCutPullNabla G j K y A) x = fderiv ℝ (0 : E → SpaceTimeModel) x :=
    hParallel.fderiv_eq
  have h0 : normCutPullNabla G j K x A = 0 := hParallel.self_of_nhds
  have hZ : normCutPullNabla G j (fun y => normCutPullNabla G j K y A) x B = 0 := by
    rw [normCutPullNabla,hd]
    rw [h0,map_zero]
    simp
  rwa [hZ,sub_zero] at hComm

end
end EMClassification
#print axioms EMClassification.horizon_generator_radial_parallel_cross_second_zero
