import DOC_ACTUAL_FLOWBOX_PHYSICAL_BOX

open Set
open scoped Manifold Topology
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.actualFlowboxPhysicalBox_within
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.outside) (i : Fin 4)
    (hi : actualFlowboxCoordinate i (H.actualFlowboxChartVelocity x) ≠ 0)
    (W₀ : Set (ℝ × (actualFlowboxCoordinate i).ker))
    (hW₀ : IsOpen W₀) (h00 : 0 ∈ W₀) :
    let e := extChartAt STModel x.val
    let L := (actualFlowboxCoordinate i).ker
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ioo (-δ) δ, ∀ v : L, v ∈ Metric.ball 0 δ →
      (t,v) ∈ (H.actualFlowboxLocal x i hi).source ∧
      e x.val + (v : SpaceTimeModel) ∈ e.target ∧
      e.symm (e x.val + (v : SpaceTimeModel)) ∈ e.source ∧
      e.symm (e x.val + (v : SpaceTimeModel)) ∈ H.outside ∧
      H.flow.eval t (e.symm (e x.val + (v : SpaceTimeModel))) ∈ e.source ∧
      (t,v) ∈ W₀ := by
  obtain ⟨d,hd,hbox⟩ := H.actualFlowboxPhysicalBox x i hi
  obtain ⟨r,hr,hW⟩ := Metric.isOpen_iff.mp hW₀ 0 h00
  let δ := min d r
  refine ⟨δ,lt_min hd hr,?_⟩
  intro t ht v hv
  have htd : t ∈ Ioo (-d) d :=
    ⟨lt_of_le_of_lt (neg_le_neg (min_le_left d r)) ht.1,
     ht.2.trans_le (min_le_left d r)⟩
  have hvd : v ∈ Metric.ball 0 d :=
    Metric.mem_ball.mpr ((Metric.mem_ball.mp hv).trans_le (min_le_left d r))
  obtain ⟨hs,htarg,hsrc,hout,hflow⟩ := hbox t htd v hvd
  refine ⟨hs,htarg,hsrc,hout,hflow,hW ?_⟩
  rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff,Real.norm_eq_abs]
  exact ⟨(abs_lt.mpr ht).trans_le (min_le_right d r),
    (by simpa only [Metric.mem_ball,dist_zero_right] using
      (show v ∈ Metric.ball 0 r from
        Metric.mem_ball.mpr ((Metric.mem_ball.mp hv).trans_le (min_le_right d r))))⟩
end EMClassification

#print axioms EMClassification.ClassificationInput.actualFlowboxPhysicalBox_within
