import TOD6_HORIZON_GENERATOR_ACTUAL_FRAME_PHYSICAL_PAIRING_JET_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_FRAME_PRESERVATION

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.original_horizon_chartfree_frame_perp_scalar
    (H : ClassificationInput (M:=M) (S:=S)) (β : ℝ → M) (hβ : Continuous β)
    (L E : ℝ → SpaceTimeModel) (p : M) (t κ ρ : ℝ)
    (hp : β t ∈ (extChartAt STModel p).source)
    (hX : HasDerivAt ((extChartAt STModel p) ∘ β) (chartForward p (β t) (L t)) t)
    (hNull : H.g (β t) (L t) (L t) = 0)
    (dL dE : SpaceTimeModel)
    (hL : HasDerivAt (fun s => chartForward p (β s) (L s)) dL t)
    (hE : HasDerivAt (fun s => chartForward p (β s) (E s)) dE t)
    (hRad : dL + chartGamma (coordTensor H.g p) (extChartAt STModel p (β t))
        (chartForward p (β t) (L t)) (chartForward p (β t) (L t)) =
      κ • chartForward p (β t) (L t))
    (hFrame : dE + chartGamma (coordTensor H.g p) (extChartAt STModel p (β t))
        (chartForward p (β t) (L t)) (chartForward p (β t) (E t)) =
      ρ • chartForward p (β t) (L t)) :
    HasDerivAt (fun s => H.g (β s) (L s) (E s)) (κ * H.g (β t) (L t) (E t)) t := by
  have hb := (actualMetricConnectionAt H.g H.g_smooth H.lorentz p _
    ((extChartAt STModel p).map_source hp)).pair_deriv hX rfl hL hE
  have hG := H.original_horizon_frame_metric_pairing_written_germ β hβ L E p t hp
  have hN := (H.original_horizon_frame_metric_pairing_written_germ β hβ L L p t hp).self_of_nhds
  have hLE := hG.self_of_nhds
  have hN' : chartB (coordTensor H.g p) (extChartAt STModel p (β t))
        (chartForward p (β t) (L t)) (chartForward p (β t) (L t)) = 0 := hN.symm.trans hNull
  have hLE' : chartB (coordTensor H.g p) (extChartAt STModel p (β t))
        (chartForward p (β t) (L t)) (chartForward p (β t) (E t)) = H.g (β t) (L t) (E t) :=
    hLE.symm
  rw [hRad,hFrame,map_smul,smul_apply,map_smul,smul_eq_mul,smul_eq_mul,
    hN',hLE',mul_zero,add_zero] at hb
  exact hb.congr_of_eventuallyEq hG

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_horizon_chartfree_frame_perp_scalar