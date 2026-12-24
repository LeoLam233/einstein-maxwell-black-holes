import TOD6_HORIZON_ACTUAL_AC_LOG_SAME_AFFINE_RAY
import TOD6_HORIZON_ACTUAL_DOUBLED_LOG_ARC_SAME_SAMPLE_NONZERO_R6
import TOD6_HORIZON_ACTUAL_CUT_CLOSURE_AC_NULL_TIP

open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The actual recovered doubled affine velocity at the same original
cut sample is future-null, not merely a solution of the normalized
second-order differential equation. -/
theorem ClassificationInput.actual_cut_doubled_sample_is_true_future_null
    (H : ClassificationInput (M:=M) (S:=S)) (p : M)
    {O : Set SpaceTimeModel} (ho : O ⊆ (extChartAt STModel p).target)
    {z : SpaceTimeModel} {A : ActualChartIVP (coordTensor H.g p) O z}
    (B : ActualNormalBox A) (C : ChartCone (coordTensor H.g p) O (writtenTime H.timeDirection p))
    (c : ℝ → SpaceTimeModel) {a b t : ℝ} (ht : t ∈ Ioo a b)
    (hc : ChartLipschitzCausalTrace (coordTensor H.g p) (writtenTime H.timeDirection p) z B.r c a b)
    (hNe : c a ≠ c t)
    (hCut : ∀ s ∈ Icc a b, (extChartAt STModel p).symm (c s) ∈ closure (range H.cut.inclusion)) :
    let G := coordTensor H.g p
    let v := B.log (c a) (c t)
    let q := A.unitArc (c a,(2:ℝ) • v) ((1:ℝ)/2)
    q.1 = c t ∧ chartB G q.1 q.2 q.2 = 0 ∧
      chartB G q.1 q.2 (writtenTime H.timeDirection p q.1) < 0 := by
  dsimp only
  let G := coordTensor H.g p
  let v := B.log (c a) (c t)
  let q := A.unitArc (c a,(2:ℝ) • v) ((1:ℝ)/2)
  have ha : a ∈ Icc a b := ⟨le_rfl,ht.1.le.trans ht.2.le⟩
  have hT := Ioo_subset_Icc_self ht
  obtain ⟨_,hN,hF⟩ := H.original_cut_closure_lipschitz_trace_has_future_null_normal_tip p ho B C c
    ht.1.le (hc.prefix ht.2.le) hNe (hCut a ha) (hCut t hT)
  have hvn : B.tip (c a) (c t) ≠ 0 := by
    intro h
    rw [h,map_zero,zero_apply] at hF
    exact (lt_irrefl 0 hF)
  have hq : q.1 = c t :=
    (B.actual_doubled_log_arc_same_sample_nonzero C.spray (hc.maps ha) (hc.maps hT) hvn).1
  have hSmall : ‖(2:ℝ) • v‖ < B.δ := by
    have h := B.velocity_small (hc.maps ha) (hc.maps hT)
    change ‖v‖ < B.δ/2 at h
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith only [h]
  have hTip : B.tip (c a) (c t) = ((1:ℝ)/2) • q.2 :=
    B.actual_recovered_interior_arc_velocity_reads_same_log_tip C.spray (hc.maps ha) (hc.maps hT)
      v 1 (by norm_num) hSmall (by simp only [one_smul,v])
  simp only [hTip,map_smul,smul_apply,smul_eq_mul] at hN
  simp only [hTip,map_smul,smul_apply,smul_eq_mul] at hF
  refine ⟨hq,?_,?_⟩
  · rw [hq]; linarith only [hN]
  · rw [hq]; linarith only [hF]

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_cut_doubled_sample_is_true_future_null
