import TOD6_HORIZON_ACTUAL_TOTAL_GEODESIC_TRUE_REPARAM_R2
import TOD6_HORIZON_ACTUAL_HESSIAN_CHAIN_LOCAL_REPORT
import TOD6_ACTUAL_HORIZON_AFFINE_RICCI_MAXWELL
import TOD2_WEDGE_PHYSICAL_HESSIAN

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Recenter the same physical Levi-Civita connection by translation
only. This makes the exact actual tangent graph fit the original
corner Hessian formula without changing g or dropping a Γ term. -/
theorem ClassificationInput.actual_corner_hessian_of_true_translated_totally_geodesic_graph
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (z : SpaceTimeModel)
    (L : (ℝ × SpaceModel) ≃L[ℝ] SpaceTimeModel) (b : SpaceModel → ℝ)
    (U : Set SpaceModel) (hU : IsOpen U) {x : SpaceModel} (hx : x ∈ U)
    (hb : ContDiffOn ℝ (1+1) b U)
    (hBox : z+normWedgeGraph L b x ∈ (extChartAt STModel p).target)
    (hT : ∀ u v : SpaceModel, ∃ w : SpaceModel,
      fderiv ℝ (fun s => z+normWedgeGraph L b s) x w =
        immersionSecond (coordTensor H.g p) (fun s => z+normWedgeGraph L b s) x u v) :
    let G := nullFluxBoxMetric (coordTensor H.g p) z (ContinuousLinearEquiv.refl ℝ SpaceTimeModel)
    ∀ u v : SpaceModel, normWedgeConormal L b x (immersionSecond G (normWedgeGraph L b) x u v) = 0 := by
  dsimp only
  let I := ContinuousLinearEquiv.refl ℝ SpaceTimeModel
  let F := coordTensor H.g p
  let G := nullFluxBoxMetric F z I
  let Y := normWedgeGraph L b
  let R : SpaceTimeModel → SpaceTimeModel := fun y => z+y
  let X := R ∘ Y
  have hR : ContDiff ℝ (1+1) R := contDiff_const.add contDiff_id
  have hRD (y : SpaceTimeModel) :
      fderiv ℝ R y = ContinuousLinearMap.id ℝ SpaceTimeModel :=
    ((hasFDerivAt_id y).const_add z).fderiv
  have hR₂ : fderiv ℝ (fderiv ℝ R) (Y x) = 0 := by
    rw [show fderiv ℝ R = fun _ => ContinuousLinearMap.id ℝ SpaceTimeModel from funext hRD]
    exact congrFun (fderiv_const (𝕜:=ℝ) (E:=SpaceTimeModel) (ContinuousLinearMap.id ℝ SpaceTimeModel)) (Y x)
  have hConn : ConnectionMap G F R (Y x) := by
    intro u v
    simp only [hRD,hR₂,zero_apply,zero_add,ContinuousLinearMap.id_apply]
    have hz : z+I (Y x) ∈ (extChartAt STModel p).target := hBox
    exact (horizon_affine_metric_connection_slots F z (Y x) I
      (coordTensor_symm H.g H.lorentz p) (chartB_symm H.g H.lorentz p _)
      (actualMetricJetAt H.g H.g_smooth p _ hz)
      (actualWritten_lorentz_det_negative H.g H.lorentz p hz)
      (H.actual_horizon_affine_connection_and_jet p z I hz).2 u v).symm
  have hY (y : SpaceModel) (hy : y ∈ U) : ContDiffAt ℝ (1+1) Y y :=
    L.contDiff.contDiffAt.comp y (((hb y hy).contDiffAt (hU.mem_nhds hy)).prodMk contDiffAt_id)
  have hYX : ContDiffAt ℝ (1+1) Y x := hY x hx
  have hbX : DifferentiableAt ℝ b x := (((hb x hx).contDiffAt (show ∀ᶠ y in 𝓝 x, y ∈ U from hU.mem_nhds hx)).differentiableAt (by decide))
  have hXI : Injective (fderiv ℝ Y x) := by
    intro u v he
    rw [norm_wedge_real_graph_tangent L b x u hbX,
      norm_wedge_real_graph_tangent L b x v hbX] at he
    exact congrArg Prod.snd (L.injective he)
  have hFirst := horizon_actual_hessian_chain_receipt_from_local_differentiability R Y x
    ((show ∀ᶠ y in 𝓝 x, y ∈ U from hU.mem_nhds hx).mono (fun y hy => (hY y hy).differentiableAt (by decide)))
    (Eventually.of_forall (fun y => hR.differentiable (by decide) (Y y)))
  have hSecond := horizon_actual_hessian_chain_receipt_from_local_differentiability X id x
    (Eventually.of_forall (fun y => differentiableAt_id))
    ((show ∀ᶠ y in 𝓝 x, y ∈ U from hU.mem_nhds hx).mono
      (fun y hy => (hR.contDiffAt.comp y (hY y hy)).differentiableAt (by decide)))
  have hMain := horizon_actual_total_geodesic_new_chart_and_parameter G F Y X R id x
    U hU hx (fun _ _ => rfl) hYX (hR.contDiffAt.comp x hYX) hR.contDiffAt contDiffAt_id
    (by rw [hRD]; exact fun a b h => h) hXI hConn hFirst hSecond hT
  intro u v
  obtain ⟨w,hw⟩ := hMain u v
  rw [← hw,norm_wedge_real_graph_tangent L b x w (((hb x hx).contDiffAt
    (show ∀ᶠ y in 𝓝 x, y ∈ U from hU.mem_nhds hx)).differentiableAt (by decide))]
  unfold normWedgeConormal normWedgeGraphTangent
  rw [L.symm_apply_apply]
  exact sub_self _

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_corner_hessian_of_true_translated_totally_geodesic_graph
