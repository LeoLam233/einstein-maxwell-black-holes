import TOD6_HORIZON_ACTUAL_CORNER_GAMMA_LOCAL_SMOOTH_EXTENSION_R2
import TOD6_HORIZON_ACTUAL_CORNER_GAMMA_FULL_JET_HESSIAN_R3
import TOD6_HORIZON_ACTUAL_CORNER_TRANSLATED_WHOLE_PHYSICAL_GAMMA

open Set Filter Function Metric
open scoped Topology ContDiff Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The globally smooth first-jet right hand side needed by the
one-sided transport uses the literal original connection on a
genuine physical neighborhood. Its values outside that buffer
are auxiliary and never substituted for the original metric. -/
theorem ClassificationInput.actual_corner_physical_Hessian_has_smooth_jet_rhs
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (z : SpaceTimeModel)
    (hz : z ∈ (extChartAt STModel p).target)
    (L : (ℝ × SpaceModel) ≃L[ℝ] SpaceTimeModel) :
    ∃ r > (0:ℝ), ∃ F : OriginalCornerFirstJet → OriginalCornerHessSlot, ContDiff ℝ ∞ F ∧
      ∀ (b : SpaceModel → ℝ) (x : SpaceModel), z+normWedgeGraph L b x ∈ closedBall z r →
        ContDiffAt ℝ (1+1) b x →
        (∀ u v, normWedgeConormal L b x
          (immersionSecond (nullFluxBoxMetric (coordTensor H.g p) z (ContinuousLinearEquiv.refl ℝ SpaceTimeModel))
            (normWedgeGraph L b) x u v) = 0) →
        fderiv ℝ (fderiv ℝ b) x = F (x,b x,fderiv ℝ b x) := by
  obtain ⟨r,hr,Γ,hΓ,hChart,hR⟩ := horizon_original_chart_gamma_local_smooth_extension H p z hz
  let Γ' := fun y => Γ (z+y)
  have hΓ' : ContDiff ℝ ∞ Γ' := hΓ.comp (contDiff_const.add contDiff_id)
  refine ⟨r,hr,originalCornerGammaJetHessian Γ' L,original_corner_gamma_full_first_jet_hessian_is_smooth Γ' hΓ' L,?_⟩
  intro b x hX hb hTang
  have hG : Γ' (normWedgeGraph L b x) = chartGamma
      (nullFluxBoxMetric (coordTensor H.g p) z (ContinuousLinearEquiv.refl ℝ SpaceTimeModel))
      (normWedgeGraph L b x) :=
    (hR hX).trans (H.actual_corner_translation_reads_whole_physical_gamma p z _ (hChart hX)).symm
  exact original_corner_gamma_first_jet_reads_true_full_Hessian _ Γ' L b x hb hG hTang

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_corner_physical_Hessian_has_smooth_jet_rhs
