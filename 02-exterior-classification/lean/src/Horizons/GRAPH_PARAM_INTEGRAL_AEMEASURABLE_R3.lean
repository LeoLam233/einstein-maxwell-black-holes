import TOD6_HORIZON_PHYSICAL_GRAPH_GAP_WEAK_ON_COMPACT
import Mathlib.MeasureTheory.Integral.Prod

open Set Filter Function MeasureTheory
open scoped Topology
namespace EMClassification
noncomputable section

theorem horizon_graph_parametric_integral_aemeasurable_on_compact
    {K : Set SpaceModel} (hK : MeasurableSet K)
    (F : SpaceModel × ℝ → ℝ)
    (hF : ContinuousOn F (K ×ˢ Icc (0:ℝ) 1)) :
    AEStronglyMeasurable (fun x => ∫ θ in (0:ℝ)..1, F (x,θ))
      ((volume : Measure SpaceModel).restrict K) := by
  classical
  let B := K ×ˢ Icc (0:ℝ) 1
  let G : SpaceModel × ℝ → ℝ := B.indicator F
  have hB : MeasurableSet B := hK.prod measurableSet_Icc
  have hG : Measurable G := by
    have hP : G = B.piecewise F (fun _ => (0:ℝ)) := by
      ext y
      by_cases hy : y ∈ B <;> simp [G,hy]
    rw [hP]
    exact hF.measurable_piecewise continuous_const.continuousOn hB
  let ν := (volume : Measure ℝ).restrict (Ioc (0:ℝ) 1)
  have hInt : StronglyMeasurable (fun x : SpaceModel => ∫ t, G (x,t) ∂ν) :=
    hG.stronglyMeasurable.integral_prod_right'
  apply hInt.aestronglyMeasurable.congr
  filter_upwards [ae_restrict_mem (μ:=(volume : Measure SpaceModel)) hK] with x hx
  rw [intervalIntegral.integral_of_le zero_le_one]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=(volume : Measure ℝ)) measurableSet_Ioc] with t ht
  exact indicator_of_mem (show (x,t) ∈ B from ⟨hx,⟨ht.1.le,ht.2⟩⟩) _

end
end EMClassification
#print axioms EMClassification.horizon_graph_parametric_integral_aemeasurable_on_compact