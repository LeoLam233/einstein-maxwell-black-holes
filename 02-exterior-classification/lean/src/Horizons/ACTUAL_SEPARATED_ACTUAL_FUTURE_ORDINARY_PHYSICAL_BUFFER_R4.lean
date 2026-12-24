import TOD6_HORIZON_ACTUAL_SEPARATED_AMBIENT_AFFINE_CHART_R3
import TOD6_HORIZON_ACTUAL_SEPARATED_ORDINARY_SIGNED_HEIGHT_PHYSICAL_BUFFER_R4
open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.original_visible_future_horizon_has_actual_exterior_physical_buffer
    (H : ClassificationInput (M:=M) (S:=S)) {p : M}
    (hp : p ∈ H.HplusClosed) (hVis : p ∈ chronoFuture H.g H.timeDirection H.saturatedEnd) :
    ∃ W : Set M, IsOpen W ∧ p ∈ W ∧
      ∃ K : Set (OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)), IsCompact K ∧
        OriginalExteriorSideGerm.point ⁻¹' W ⊆ K := by
  obtain ⟨L,b,K,hLip,_hb0,_hbnd,_hTime,hRead⟩ :=
    H.actual_visible_future_horizon_DOC_bounded_graph hp hVis
  let J := fluxBoxFrame 1 (by norm_num)
  let R := ContinuousLinearEquiv.prodComm ℝ SpaceModel ℝ
  let P := originalActualAffineChartToAmbient p (R.trans (J.trans L))
  have hRead' : ∀ᶠ w : SpaceModel × ℝ in 𝓝 0, P w ∈ H.outside ↔ w.2 < b w.1 := by
    have hR : Tendsto R (𝓝 0) (𝓝 (0,0)) := by
      have h := R.continuous.continuousAt (x:=0)
      change Tendsto R (𝓝 0) (𝓝 (0:ℝ × SpaceModel))
      simpa only [ContinuousAt,map_zero] using h
    filter_upwards [hR.eventually hRead] with w hw
    rw [original_actual_affine_chart_to_ambient_exact]
    exact hw
  rcases _root_.mem_nhds_iff.mp hRead' with ⟨W,hW,hWo,hW0⟩
  let A := (P.restrOpen W hWo).symm
  have hP0 := original_actual_affine_chart_to_ambient_zero p (R.trans (J.trans L))
  have hAW : (0:SpaceModel × ℝ) ∈ (P.restrOpen W hWo).source := ⟨hP0.1,hW0⟩
  have hAP : (P.restrOpen W hWo) (0:SpaceModel × ℝ) = p := by
    rw [OpenPartialHomeomorph.coe_restrOpen]
    exact hP0.2
  have hpA : p ∈ A.source := Eq.mp (congrArg (fun q : M => q ∈ A.source) hAP) ((P.restrOpen W hWo).map_source hAW)
  apply original_ordinary_actual_signed_height_has_physical_buffer H.outside p A hpA b hLip.continuous (-1)
  intro q hq
  have hC : A q ∈ (P.restrOpen W hWo).source := A.map_source hq
  have hQ := hW hC.2
  have heq : P (A q) = q := by
    have h := A.left_inv hq
    change (P.restrOpen W hWo) (A q) = q at h
    rwa [OpenPartialHomeomorph.coe_restrOpen] at h
  change P (A q) ∈ H.outside ↔ (A q).2 < b (A q).1 at hQ
  rw [heq] at hQ
  exact hQ.trans (by constructor <;> intro h <;> linarith)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_visible_future_horizon_has_actual_exterior_physical_buffer