import TOD6_HORIZON_RESTRICT_SAME_BASE_FLUX
import Mathlib.MeasureTheory.Integral.IntegrableOn

open Set Filter Function MeasureTheory
open scoped Topology BigOperators
namespace EMClassification
noncomputable section

theorem horizon_actual_compact_continuous_times_bounded_integrable
    (μ : Measure SpaceModel) [IsFiniteMeasureOnCompacts μ]
    {K : Set SpaceModel} (hK : IsCompact K)
    (f g : SpaceModel → ℝ) (hf : ContinuousOn f K)
    (hg : AEStronglyMeasurable g (μ.restrict K))
    {B : ℝ} (_hB : 0 ≤ B) (hgB : ∀ᵐ x ∂(μ.restrict K), |g x| ≤ B) :
    Integrable (fun x => f x*g x) (μ.restrict K) := by
  obtain ⟨A,hA⟩ := (hK.image_of_continuousOn hf.abs).bddAbove
  let : IsFiniteMeasure (μ.restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have hMe := (hf.aestronglyMeasurable hK.measurableSet).mul hg
  apply memLp_one_iff_integrable.mp
  refine MemLp.of_bound hMe ((max 0 A)*B) ?_
  filter_upwards [hgB,ae_restrict_mem hK.measurableSet] with x hx hxK
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul ((hA (mem_image_of_mem _ hxK)).trans (le_max_right _ _)) hx
    (abs_nonneg _) (le_max_left _ _)

theorem horizon_physical_graph_flux_restrict_integrable
    (G : Cov2) {K : Set SpaceModel} (hK : IsCompact K)
    (b ψ : SpaceModel → ℝ) (hψ : ContDiff ℝ 1 ψ)
    (hA : ∀ i j, ContinuousOn (fun x => horizonPhysicalGraphA G x i (b x) j) K)
    (hC : ∀ i, ContinuousOn (fun x => horizonPhysicalGraphC G x i (b x)) K)
    {B : ℝ} (hB : 0 ≤ B)
    (hDb : ∀ j, ∀ᵐ x ∂((volume : Measure SpaceModel).restrict K),
      |fderiv ℝ b x (nullAreaWrittenAxis j)| ≤ B) :
    let F := fun x => ∑ i : Fin 3, ((∑ j : Fin 3, horizonPhysicalGraphA G x i (b x) j*
         fderiv ℝ b x (nullAreaWrittenAxis j))+horizonPhysicalGraphC G x i (b x))*
        fderiv ℝ ψ x (nullAreaWrittenAxis i)
    Integrable F ((volume : Measure SpaceModel).restrict K) := by
  dsimp only
  let μ := (volume : Measure SpaceModel).restrict K
  let D := fun (f : SpaceModel → ℝ) (x : SpaceModel) (i : Fin 3) =>
    fderiv ℝ f x (nullAreaWrittenAxis i)
  have hDψ (i : Fin 3) : Continuous (fun x => D ψ x i) :=
    (hψ.continuous_fderiv (by decide)).clm_apply continuous_const
  have hA' (i j : Fin 3) : Integrable (fun x =>
      (horizonPhysicalGraphA G x i (b x) j*D ψ x i)*D b x j) μ :=
    horizon_actual_compact_continuous_times_bounded_integrable volume hK _ _
      ((hA i j).mul (hDψ i).continuousOn)
      (measurable_fderiv_apply_const ℝ b _).aestronglyMeasurable hB (hDb j)
  have hC' (i : Fin 3) : Integrable (fun x => horizonPhysicalGraphC G x i (b x)*D ψ x i) μ :=
    ((hC i).mul (hDψ i).continuousOn).integrableOn_compact hK
  have hI (i : Fin 3) : Integrable (fun x =>
      (∑ j : Fin 3, (horizonPhysicalGraphA G x i (b x) j*D ψ x i)*D b x j)+
        horizonPhysicalGraphC G x i (b x)*D ψ x i) μ := by
    simp only [Fin.sum_univ_three]
    exact (((hA' i 0).add (hA' i 1)).add (hA' i 2)).add (hC' i)
  have hF := ((hI 0).add (hI 1)).add (hI 2)
  convert hF using 1
  funext x
  simp only [Fin.sum_univ_three,D,Pi.add_apply]
  ring

end
end EMClassification
#print axioms EMClassification.horizon_actual_compact_continuous_times_bounded_integrable
#print axioms EMClassification.horizon_physical_graph_flux_restrict_integrable