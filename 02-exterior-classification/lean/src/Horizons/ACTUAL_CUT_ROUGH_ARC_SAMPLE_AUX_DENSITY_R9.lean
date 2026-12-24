import TOD6_HORIZON_ACTUAL_DOUBLED_LOG_ARC_SAME_SAMPLE_NONZERO_R6
import TOD6_HORIZON_ACTUAL_CUT_ROUGH_TRACE_LOCAL_TRUE_ARC_R2
import TOD6_HORIZON_ACTUAL_RECOVERED_TIP_SAME_UNIT_PHASE
import TOD6_HORIZON_ACTUAL_ORIGINAL_UNIT_NULL_BUFFER_COMPACT

open Set Filter Function Metric
open scoped Topology Manifold RealInnerProductSpace
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

set_option maxHeartbeats 900000 in
/-- At the actual positive-time sample, the true affine state has
strictly positive original auxiliary norm. This follows from the
true future-null tip, not from a choice of ray or of its scale. -/
theorem ClassificationInput.actual_cut_rough_arc_sample_has_positive_aux_density
    (H : ClassificationInput (M:=M) (S:=S)) (V : (p : M) → TVec p) (p : M)
    {O : Set SpaceTimeModel} (ho : O ⊆ (extChartAt STModel p).target)
    {z : SpaceTimeModel} {A : ActualChartIVP (coordTensor H.g p) O z}
    (B : ActualNormalBox A) (C : ChartCone (coordTensor H.g p) O (writtenTime H.timeDirection p))
    (hG : RegularSpray (coordTensor H.g p) O) (c : ℝ → SpaceTimeModel)
    {a b t : ℝ} (ht : t ∈ Ioo a b)
    (hC : ChartLipschitzCausalTrace (coordTensor H.g p) (writtenTime H.timeDirection p) z B.r c a b)
    (hCut : ∀ s ∈ Icc a b, (extChartAt STModel p).symm (c s) ∈ closure (range H.cut.inclusion))
    (hDist : ∀ s ∈ Ioo a b, c a ≠ c s)
    (hObs : ChartCone (coordTensor H.g p) O (writtenTime V p)) :
    let v := B.log (c a) (c t)
    let I := A.unitArc (c a,(2:ℝ) • v)
    let z := I ((1:ℝ)/2)
    0 < H.originalAuxiliaryNullMetric V p z.1 z.2 z.2 := by
  dsimp only
  let v := B.log (c a) (c t)
  let I := A.unitArc (c a,(2:ℝ) • v)
  have hx := hC.maps (left_mem_Icc.mpr (ht.1.le.trans ht.2.le))
  have hy := hC.maps (Ioo_subset_Icc_self ht)
  obtain ⟨_,_,hF⟩ := H.original_cut_closure_lipschitz_trace_has_future_null_normal_tip p ho B C c ht.1.le
    (hC.prefix ht.2.le) (hDist t ht)
    (hCut a (left_mem_Icc.mpr (ht.1.le.trans ht.2.le))) (hCut t (Ioo_subset_Icc_self ht))
  have hNon : B.tip (c a) (c t) ≠ 0 := by
    intro hn
    rw [hn,map_zero,zero_apply] at hF
    exact (lt_irrefl _ hF)
  obtain ⟨hc,hVelNon⟩ := B.actual_doubled_log_arc_same_sample_nonzero hG hx hy hNon
  change 0 < H.originalAuxiliaryNullMetric V p (I ((1:ℝ)/2)).1 (I ((1:ℝ)/2)).2 (I ((1:ℝ)/2)).2
  rw [show (I ((1:ℝ)/2)).1 = c t from hc]
  exact horizon_auxiliary_observer_form_pos hObs (B.point_mem hy) _ hVelNon

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_cut_rough_arc_sample_has_positive_aux_density

