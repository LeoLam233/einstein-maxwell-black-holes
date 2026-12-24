import TOD6_HORIZON_ACTUAL_CUT_CLOSURE_CAUSAL_TRACE_NULL_TIP
import TOD6_HORIZON_ACTUAL_CUT_INTERIOR_NO_NULL_ARRIVAL_R3

open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M]  [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- A nonconstant short actual causal trace in the cut closure
cannot end on an actual immersed spacelike cut chart. This
includes the truncating sphere, since the f-variations stay in the
full original cut rather than its truncated part. -/
theorem ClassificationInput.original_cut_closure_no_causal_trace_into_actual_interior
    (H : ClassificationInput (M:=M) (S:=S)) (p : M)
    {O : Set SpaceTimeModel} (ho : O ⊆ (extChartAt STModel p).target)
    {z : SpaceTimeModel} {A : ActualChartIVP (coordTensor H.g p) O z}
    (B : ActualNormalBox A) (C : ChartCone (coordTensor H.g p) O (writtenTime H.timeDirection p))
    (c : ℝ → SpaceTimeModel) {a b : ℝ} (hab : a ≤ b)
    (hc : ChartCausalTrace (coordTensor H.g p) (writtenTime H.timeDirection p)
      (ball z B.r) c a b)
    (hNe : c a ≠ c b)
    (hA : (extChartAt STModel p).symm (c a) ∈ closure (range H.cut.inclusion))
    (hB : (extChartAt STModel p).symm (c b) ∈ closure (range H.cut.inclusion))
    (f : SpaceModel → SpaceTimeModel) (J : SpaceModel →L[ℝ] SpaceTimeModel)
    (hf : HasFDerivAt f J 0) (hy : f 0 = c b)
    (hfCut : ∀ᶠ q in 𝓝 (0:SpaceModel), (extChartAt STModel p).symm (f q) ∈ range H.cut.inclusion)
    (hPos : ∀ v : SpaceModel, v ≠ 0 →
      0 < chartB (coordTensor H.g p) (f 0) (J v) (J v)) : False := by
  have ha := hc.maps (show a ∈ Icc a b from ⟨le_rfl,hab⟩)
  have hb := hc.maps (show b ∈ Icc a b from ⟨hab,le_rfl⟩)
  have hTarget : IsOpen (extChartAt STModel p).target := isOpen_extChartAt_target p
  have hfa : f 0 ∈ (extChartAt STModel p).target := hy.symm ▸ ho (B.point_mem hb)
  have hFroom := hf.continuousAt.eventually (hTarget.mem_nhds hfa)
  have hCont := (H.direction_continuous p).continuousAt (hTarget.mem_nhds hfa)
  obtain ⟨hW,hN,hT⟩ := H.original_cut_closure_causal_trace_has_future_null_normal_tip p ho B C c hab
    hc hNe hA hB
  exact H.original_cut_closure_no_null_into_actual_interior p ho B C ha hA f J hf
    (hy.symm ▸ hb) (hy.symm ▸ hNe.symm) hfCut hFroom (ho (B.point_mem ha))
    (hy.symm ▸ hW) (hy.symm ▸ hN) (hy.symm ▸ hT) hCont hPos

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_cut_closure_no_causal_trace_into_actual_interior
