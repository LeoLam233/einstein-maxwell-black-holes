import TOD6_HORIZON_ACTUAL_ORIGINAL_UNIT_NULL_MINIMAL_CAUSAL_FLOW_R2
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.one_true_compact_ordinary_orbit_gives_a_nonempty_invariant_unit_phase_whose_every_point_lies_in_the_same_original_base_support
    [T2Space M] (H:ClassificationInput (M:=M) (S:=S)) (O:(p:M)→TVec p) (K W:Set M) (hK:IsCompact K) (hW:IsCompact W)
    (hV:∀ j:M,∀ v∈(extChartAt STModel j).target,ContDiffAt ℝ ∞ (writtenTime O j) v) (hT:∀ q∈K,H.g q (O q) (O q)<0)
    (c:ℝ→M×SpaceTimeModel) (hBase:∀ t:ℝ,(c t).1∈W)
    (hUnit:∀ t:ℝ,(⟨c t⟩:OriginalHorizonPhase M)∈H.originalAuxUnitNullPhysicalPhase O K)
    (hN:∀ t:ℝ,H.OriginalNormalizedNullAt O c t):
    ∃ T:Set (OriginalHorizonPhase M),T⊆H.originalAuxUnitNullPhysicalPhase O K ∧ (∀ v:T,v.val.raw.1∈W) ∧
      ∃ φ:StationaryFlow T,(∀ v:T,∀ t:ℝ,H.OriginalNormalizedNullAt O (fun s:ℝ=>(φ.eval s v).val.raw) t) ∧
        ∃ L:Set T,IsCompact L ∧ L.Nonempty ∧ ∀ s:ℝ,MapsTo (φ.eval s) L L:=by
  let D:=K∩W
  let z:=fun s:ℝ=>(⟨c s⟩:OriginalHorizonPhase M)
  let T:=horizonActualOneSidedPhaseTail z
  have hd:IsCompact D:=hK.inter_right hW.isClosed
  have htt:∀ q∈D,H.g q (O q) (O q)<0:=fun q hq=>hT q hq.1
  have hOrbit:∀ t≥(0:ℝ),z t∈H.originalAuxUnitNullPhysicalPhase O D:=fun t _=>⟨⟨(hUnit t).1,hBase t⟩,(hUnit t).2⟩
  obtain ⟨hSub,φ,_,hShift,L,hCL,hNL,hInv,_⟩:=H.original_unit_null_actual_compact_minimal_flow O D hd hV htt c (fun t _=>hN t) hOrbit
  have hFlow:=H.original_physical_tail_flow_normalized_all_times O D hV htt c (fun t _=>hN t) hSub φ hShift
  refine ⟨T,fun v hv=>⟨(hSub v hv).1.1,(hSub v hv).2⟩,fun v=>(hSub v.val v.property).1.2,φ,hFlow,L,hCL,hNL,hInv⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.one_true_compact_ordinary_orbit_gives_a_nonempty_invariant_unit_phase_whose_every_point_lies_in_the_same_original_base_support
