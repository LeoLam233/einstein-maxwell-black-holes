import MODEL_FOUNDATION_R3
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.OpenPos

open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

theorem horizon_written_smooth_tests_detect_continuous_density
    (f : SpaceModel → ℝ) {O : Set SpaceModel} (hO : IsOpen O)
    (hf : ContinuousOn f O) (hI : LocallyIntegrableOn f O volume)
    (hTest : ∀ ψ : SpaceModel → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ O → (∫ x, f x*ψ x) = 0) : EqOn f 0 O := by
  have hAe : ∀ᵐ x ∂(volume : Measure SpaceModel), x ∈ O → f x = 0 :=
    hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero hI (fun ψ hψ hK hS => by
      simpa only [smul_eq_mul,mul_comm] using hTest ψ hψ hK hS)
  intro x hx
  by_contra hn
  have hNZ : {y | f y ≠ 0} ∈ 𝓝 x :=
    hf.continuousAt (hO.mem_nhds hx) |>.eventually (isOpen_compl_singleton.mem_nhds hn)
  obtain ⟨U,hU,hUo,hxU⟩ := _root_.mem_nhds_iff.mp (inter_mem (hO.mem_nhds hx) hNZ)
  have hP : 0 < (volume : Measure SpaceModel) U := hUo.measure_pos volume ⟨x,hxU⟩
  have hE : ∀ᵐ y ∂(volume : Measure SpaceModel), y ∉ U := by
    filter_upwards [hAe] with y hy hyU
    exact (hU hyU).2 (hy (hU hyU).1)
  have hNull : (volume : Measure SpaceModel) U = 0 := by
    have he : {y : SpaceModel | ¬ y ∉ U} = U := by ext y; simp
    rw [← he]
    exact ae_iff.mp hE
  exact hP.ne' hNull

end
end EMClassification
#print axioms EMClassification.horizon_written_smooth_tests_detect_continuous_density
