import TOD6_HORIZON_SMOOTH_TEST_DETECTS_CONTINUOUS_DENSITY_R3
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff BigOperators
namespace EMClassification
noncomputable section

theorem horizon_integrable_of_compact_supported_continuousOn
    (f : SpaceModel → ℝ) {K : Set SpaceModel} (hK : IsCompact K)
    (hf : ContinuousOn f K) (hZ : ∀ x ∉ K, f x = 0) : Integrable f volume := by
  have hI := (integrable_indicator_iff hK.measurableSet).mpr (hf.integrableOn_compact (μ:=(volume : Measure SpaceModel)) hK)
  have hE : K.indicator f = f := by
    funext x
    by_cases hx : x ∈ K
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx,hZ x hx]
  rwa [hE] at hI

theorem horizon_true_spatial_divergence_zero_of_weak
    (F : Fin 3 → SpaceModel → ℝ) (e : Fin 3 → SpaceModel)
    {O : Set SpaceModel} (hO : IsOpen O)
    (hF : ∀ i, ContDiffOn ℝ 1 (F i) O)
    (hWeak : ∀ ψ : SpaceModel → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ O →
      (∫ x, ∑ i : Fin 3, F i x*fderiv ℝ ψ x (e i)) = 0) :
    EqOn (fun x => ∑ i : Fin 3, fderiv ℝ (F i) x (e i)) 0 O := by
  let D := fun x => ∑ i : Fin 3, fderiv ℝ (F i) x (e i)
  have hFD (i : Fin 3) : ContinuousOn (fun x => fderiv ℝ (F i) x (e i)) O :=
    ((hF i).continuousOn_fderiv_of_isOpen hO (by norm_num)).clm_apply continuousOn_const
  have hD : ContinuousOn D O := by
    have h := ((hFD 0).add (hFD 1)).add (hFD 2)
    apply h.congr
    intro x _
    simp only [D,Fin.sum_univ_three,Pi.add_apply]
  apply horizon_written_smooth_tests_detect_continuous_density D hO hD (hD.locallyIntegrableOn hO.measurableSet)
  intro ψ hψ hK hS
  let K := tsupport ψ
  have hψ₀ (x : SpaceModel) (hx : x ∉ K) : ψ x = 0 := image_eq_zero_of_notMem_tsupport hx
  have hDψ₀ (x : SpaceModel) (hx : x ∉ K) : fderiv ℝ ψ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (tsupport_fderiv_subset ℝ h))
  have hDψ (i : Fin 3) : Continuous (fun x => fderiv ℝ ψ x (e i)) :=
    (hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hL (i : Fin 3) : Integrable (fun x => F i x * fderiv ℝ ψ x (e i)) volume :=
    horizon_integrable_of_compact_supported_continuousOn _ hK
      (((hF i).continuousOn.mono hS).mul (hDψ i).continuousOn)
      (fun x hx => by rw [hDψ₀ x hx,zero_apply,mul_zero])
  have hR (i : Fin 3) : Integrable (fun x => fderiv ℝ (F i) x (e i)*ψ x) volume :=
    horizon_integrable_of_compact_supported_continuousOn _ hK
      (((hFD i).mono hS).mul hψ.continuous.continuousOn)
      (fun x hx => by rw [hψ₀ x hx,mul_zero])
  have hP (i : Fin 3) : Integrable (fun x => F i x*ψ x) volume :=
    horizon_integrable_of_compact_supported_continuousOn _ hK
      (((hF i).continuousOn.mono hS).mul hψ.continuous.continuousOn)
      (fun x hx => by rw [hψ₀ x hx,mul_zero])
  have hBP (i : Fin 3) := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hR i)
    (hL i) (hP i) (fun x hx => (((hF i) x (hS hx)).contDiffAt
      (hO.mem_nhds (hS hx))).differentiableAt (by norm_num))
      (fun x _ => hψ.differentiable (by norm_num) x)
  have hIntL := integral_add ((hL 0).add (hL 1)) (hL 2)
  have hIntL₂ := integral_add (hL 0) (hL 1)
  have hIntR := integral_add ((hR 0).add (hR 1)) (hR 2)
  have hIntR₂ := integral_add (hR 0) (hR 1)
  simp only [Pi.add_apply] at hIntL hIntL₂ hIntR hIntR₂
  have hW := hWeak ψ hψ hK hS
  simp only [Fin.sum_univ_three] at hW
  rw [hIntL,hIntL₂,hBP 0,hBP 1,hBP 2] at hW
  change (∫ x, D x*ψ x) = 0
  simp only [D,Fin.sum_univ_three,add_mul]
  rw [hIntR,hIntR₂]
  linarith only [hW]

end
end EMClassification
#print axioms EMClassification.horizon_true_spatial_divergence_zero_of_weak
