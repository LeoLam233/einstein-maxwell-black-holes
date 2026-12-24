import TOD6_HORIZON_ACTUAL_SMOOTH_GRAPH_GERM_EXTENSION_R2
import GEODESIC_ACTUAL_PARALLEL_TRANSPORT_R4

open Set Filter Function Metric
open scoped Topology ContDiff Manifold
namespace EMClassification
noncomputable section

/-- Fixed local smooth extension of the same Banach-valued written
field. Specialize to the true physical Christoffel operator. -/
theorem horizon_original_chart_smooth_operator_extension
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Γ₀ : SpaceTimeModel → F) (O : Set SpaceTimeModel) (hO : IsOpen O)
    (z : SpaceTimeModel) (hz : z ∈ O) (hReg : ContDiffOn ℝ ∞ Γ₀ O) :
    ∃ r > (0:ℝ), ∃ Γ : SpaceTimeModel → F, ContDiff ℝ ∞ Γ ∧
      closedBall z r ⊆ O ∧ EqOn Γ Γ₀ (closedBall z r) := by
  obtain ⟨R,hR,hSub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hO.mem_nhds hz)
  let χ : ContDiffBump z := ⟨R/2,R,by positivity,by linarith⟩
  let Γ := fun q => χ q • Γ₀ q
  have hχ : tsupport (χ : SpaceTimeModel → ℝ) = closedBall z R := χ.tsupport_eq
  have hS : support Γ ⊆ closedBall z R := by
    intro q hq
    rw [←hχ]
    exact subset_tsupport χ (fun h => hq (by change χ q • Γ₀ q = 0; rw [h,zero_smul]))
  have hDiff : ContDiff ℝ ∞ Γ := nullArea_contDiff_of_support_inside isClosed_closedBall hSub hS
    (fun q hq => χ.contDiff.contDiffAt.smul ((hReg q hq).contDiffAt (hO.mem_nhds hq)))
  refine ⟨R/2,half_pos hR,Γ,hDiff,(closedBall_subset_closedBall (half_le_self hR.le)).trans hSub,?_⟩
  intro q hq
  change χ q • Γ₀ q = Γ₀ q
  rw [χ.one_of_mem_closedBall hq,one_smul]

/-- A true local physical Christoffel field has a global smooth
extension by a single cutoff; it equals the genuine tensor on a
positive smaller full chart ball. -/
theorem horizon_original_chart_gamma_local_smooth_extension
    {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
    [TopologicalSpace S] [ChartedSpace SpaceModel S]
    [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
    [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
    (H : ClassificationInput (M:=M) (S:=S)) (p : M)
    (z : SpaceTimeModel) (hz : z ∈ (extChartAt STModel p).target) :
    ∃ r > (0:ℝ), ∃ Γ : SpaceTimeModel → ConnectionSlot, ContDiff ℝ ∞ Γ ∧
      closedBall z r ⊆ (extChartAt STModel p).target ∧
      EqOn Γ (chartGamma (coordTensor H.g p)) (closedBall z r) := by
  exact horizon_original_chart_smooth_operator_extension (chartGamma (coordTensor H.g p))
    (extChartAt STModel p).target (isOpen_extChartAt_target p) z hz
    (actualChartGamma_smooth H.g H.g_smooth H.lorentz p)

end
end EMClassification
#print axioms EMClassification.horizon_original_chart_smooth_operator_extension
#print axioms EMClassification.horizon_original_chart_gamma_local_smooth_extension
