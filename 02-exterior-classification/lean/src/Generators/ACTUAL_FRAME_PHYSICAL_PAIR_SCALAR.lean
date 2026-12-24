import TOD6_HORIZON_GENERATOR_ACTUAL_FRAME_PHYSICAL_PERP_SCALAR

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.original_horizon_chartfree_frame_pair_scalar
    (H : ClassificationInput (M:=M) (S:=S)) (β : ℝ → M) (hβ : Continuous β)
    (L E F : ℝ → SpaceTimeModel) (p : M) (t ρ σ : ℝ)
    (hp : β t ∈ (extChartAt STModel p).source)
    (hX : HasDerivAt ((extChartAt STModel p) ∘ β) (chartForward p (β t) (L t)) t)
    (hLE : H.g (β t) (L t) (E t) = 0) (hLF : H.g (β t) (L t) (F t) = 0)
    (dE dF : SpaceTimeModel)
    (hE : HasDerivAt (fun s => chartForward p (β s) (E s)) dE t)
    (hF : HasDerivAt (fun s => chartForward p (β s) (F s)) dF t)
    (hFrameE : dE + chartGamma (coordTensor H.g p) (extChartAt STModel p (β t))
        (chartForward p (β t) (L t)) (chartForward p (β t) (E t)) =
      ρ • chartForward p (β t) (L t))
    (hFrameF : dF + chartGamma (coordTensor H.g p) (extChartAt STModel p (β t))
        (chartForward p (β t) (L t)) (chartForward p (β t) (F t)) =
      σ • chartForward p (β t) (L t)) :
    HasDerivAt (fun s => H.g (β s) (E s) (F s)) 0 t := by
  have hm := actualMetricConnectionAt H.g H.g_smooth H.lorentz p _
    ((extChartAt STModel p).map_source hp)
  have h := hm.pair_deriv hX rfl hE hF
  have hPair := H.original_horizon_frame_metric_pairing_written_germ β hβ E F p t hp
  have hLE' : chartB (coordTensor H.g p) (extChartAt STModel p (β t))
      (chartForward p (β t) (L t)) (chartForward p (β t) (E t)) = 0 :=
    (H.original_horizon_frame_metric_pairing_written_germ β hβ L E p t hp).self_of_nhds.symm.trans hLE
  have hLF' : chartB (coordTensor H.g p) (extChartAt STModel p (β t))
      (chartForward p (β t) (L t)) (chartForward p (β t) (F t)) = 0 :=
    (H.original_horizon_frame_metric_pairing_written_germ β hβ L F p t hp).self_of_nhds.symm.trans hLF
  rw [hFrameE,hFrameF,map_smul,smul_apply,map_smul,smul_eq_mul,smul_eq_mul,
    hLF',hm.symm (chartForward p (β t) (E t)) (chartForward p (β t) (L t)),hLE',
    mul_zero,mul_zero,add_zero] at h
  exact h.congr_of_eventuallyEq hPair

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_horizon_chartfree_frame_pair_scalar