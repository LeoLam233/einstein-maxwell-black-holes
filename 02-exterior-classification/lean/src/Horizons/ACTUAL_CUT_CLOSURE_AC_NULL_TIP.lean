import TOD6_HORIZON_GENERATOR_ACTUAL_CUT_CLOSURE_ACHRONAL_R2
import GEODESIC_ACTUAL_NORMAL_PHYSICAL_R2
import TOD6_HORIZON_ACTUAL_NORMAL_AC_TRACE

open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The true incoming normal logarithm of a local causal trace
of the original cut closure is null and future, by achronality.
No smoothness of that cut closure has yet been used. -/
theorem ClassificationInput.original_cut_closure_lipschitz_trace_has_future_null_normal_tip
    (H : ClassificationInput (M:=M) (S:=S)) (p : M)
    {O : Set SpaceTimeModel} (ho : O ⊆ (extChartAt STModel p).target)
    {z : SpaceTimeModel} {A : ActualChartIVP (coordTensor H.g p) O z}
    (B : ActualNormalBox A) (C : ChartCone (coordTensor H.g p) O (writtenTime H.timeDirection p))
    (c : ℝ → SpaceTimeModel) {a b : ℝ} (hab : a ≤ b)
    (hc : ChartLipschitzCausalTrace (coordTensor H.g p) (writtenTime H.timeDirection p)
      z B.r c a b)
    (hNe : c a ≠ c b)
    (hA : (extChartAt STModel p).symm (c a) ∈ closure (range H.cut.inclusion))
    (hB : (extChartAt STModel p).symm (c b) ∈ closure (range H.cut.inclusion)) :
    B.world (c a) (c b) = 0 ∧
      chartB (coordTensor H.g p) (c b) (B.tip (c a) (c b)) (B.tip (c a) (c b)) = 0 ∧
      chartB (coordTensor H.g p) (c b) (B.tip (c a) (c b)) (writtenTime H.timeDirection p (c b)) < 0 := by
  let e := extChartAt STModel p
  have ha := hc.maps (show a ∈ Icc a b from ⟨le_rfl,hab⟩)
  have hb := hc.maps (show b ∈ Icc a b from ⟨hab,le_rfl⟩)
  have hn : e.symm (c a) ≠ e.symm (c b) := by
    intro he
    apply hNe
    exact (e.right_inv (ho (B.point_mem ha))).symm.trans
      ((congrArg e he).trans (e.right_inv (ho (B.point_mem hb))))
  have hLog := B.ac_trace_log_causal C hc (show b ∈ Icc a b from ⟨hab,le_rfl⟩) hNe
  have hW : B.world (c a) (c b) = 0 := by
    apply le_antisymm hLog.1
    by_contra! h
    have hTim := actualNormal_timelike H.g H.timeDirection p ho B C ha hb ⟨h,hLog.2⟩
    exact H.actual_original_cut_closure_achronal hA hB hn (Relation.TransGen.single hTim)
  have hEnd := B.causal_along C ha
    ((B.velocity_small ha hb).trans (half_lt_self B.δ_pos)) hLog 1 (by norm_num)
  have hPos := (B.geodesic_to ha hb).2.1
  change ChartCausal (coordTensor H.g p) (writtenTime H.timeDirection p)
    ((A.unitArc (c a,B.log (c a) (c b)) 1).1) (B.tip (c a) (c b)) at hEnd
  rw [hPos] at hEnd
  exact ⟨hW,(B.tip_square C.metric ha hb).trans hW,hEnd.2⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_cut_closure_lipschitz_trace_has_future_null_normal_tip
