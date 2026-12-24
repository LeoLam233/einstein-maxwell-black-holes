import TOD6_HORIZON_GENERATOR_ACTUAL_FRAME_LINEAR_ALL_PHYSICAL_CHARTS_R3
import TOD6_HORIZON_GENERATOR_ACTUAL_FRAME_PRESERVATION

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.original_horizon_frame_constraint_scalar_jet
    (H : ClassificationInput (M:=M) (S:=S)) (β : ℝ → M) (hβ : Continuous β)
    (L : (x : M) → TVec x) (lam : (x : M) → TVec x →L[ℝ] ℝ)
    (E : ℝ → SpaceTimeModel) (t : ℝ) (p : M)
    (hp : β t ∈ (extChartAt STModel p).source)
    (hlam : DifferentiableAt ℝ (horizonFrameWrittenCovector lam p)
      (extChartAt STModel p (β t)))
    (h1 : lam (β t) (L (β t)) = 1)
    (hX : HasDerivAt ((extChartAt STModel p) ∘ β)
      (chartForward p (β t) (L (β t))) t)
    (hE : HasDerivAt (fun s => chartForward p (β s) (E s))
      (H.originalHorizonFrameOperator β L lam p t (chartForward p (β t) (E t))) t) :
    HasDerivAt (fun s => lam (β s) (E s)) 0 t := by
  let x := (extChartAt STModel p) ∘ β
  let e := fun s => chartForward p (β s) (E s)
  let v := fun s => chartForward p (β s) (L (β s))
  let P := horizonFrameWrittenCovector lam p
  let G := coordTensor H.g p
  have hOne : P (x t) (v t) = 1 :=
    (horizon_frame_written_covector_physical_read lam p (β t) hp _).trans h1
  have hEq : deriv e t + chartGamma G (x t) (v t) (e t) =
      -(horizonGeneratorCovectorDerivative G P (x t) (v t) (e t)) • v t := by
    rw [show deriv e t = H.originalHorizonFrameOperator β L lam p t (e t) from hE.deriv]
    change horizonGeneratorFrameLinear G (horizonFrameWrittenGenerator L p) P (x t) (e t) +
      chartGamma G (x t) (v t) (e t) = _
    rw [horizon_generator_frame_linear_reads]
    unfold horizonGeneratorFrameVelocity
    rw [show horizonFrameWrittenGenerator L p (x t) = v t from
      horizon_frame_written_generator_physical_read L p (β t) hp,sub_add_cancel]
  have h := horizon_generator_frame_covector_constraint_derivative G x v e P t hX
    hE.differentiableAt hlam hOne hEq
  apply h.congr_of_eventuallyEq
  filter_upwards [hβ.continuousAt.eventually ((isOpen_extChartAt_source p).eventually_mem hp)] with s hs
  exact (horizon_frame_written_covector_physical_read lam p (β s) hs (E s)).symm

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_horizon_frame_constraint_scalar_jet