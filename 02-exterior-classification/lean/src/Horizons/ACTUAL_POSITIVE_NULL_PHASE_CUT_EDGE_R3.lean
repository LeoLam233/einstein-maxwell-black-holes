import TOD6_HORIZON_ACTUAL_CUT_INTERIOR_NO_CAUSAL_ROOM_R2
import TOD6_HORIZON_ACTUAL_NONZERO_DERIVATIVE_DISTINCT_PAST_R2

open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M]  [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Every positive point of the original normalized confined null
trajectory lies on the full original cut edge. -/
theorem ClassificationInput.original_positive_null_phase_in_cut_closure_lies_in_edge
    (H : ClassificationInput (M:=M) (S:=S)) (O : (x : M) → TVec x)
    (c : ℝ → M × SpaceTimeModel)
    (h : ∀ t > 0, H.OriginalNormalizedNullAt O c t)
    (hFuture : ∀ t > 0, FutureCausal H.g H.timeDirection (c t).1 (c t).2)
    (hCl : ∀ t > 0, (c t).1 ∈ closure (range H.cut.inclusion)) :
    ∀ t > 0, (c t).1 ∈ sliceEdge (range H.cut.inclusion) := by
  intro t ht
  refine ⟨hCl t ht,?_⟩
  rintro ⟨y,hy⟩
  let x := Prod.fst ∘ c
  obtain ⟨N,hN,hp,hRoom⟩ := H.original_cut_actual_interior_no_causal_arrival_room y
  have hxN : x t ∈ N := by change (c t).1 ∈ N; rw [← hy]; exact hp
  obtain ⟨δ,hδ,hB⟩ := Metric.mem_nhds_iff.mp ((h t ht).1.preimage_mem_nhds (hN.mem_nhds hxN))
  let ε := min δ (t/2)
  have hε : 0 < ε := lt_min hδ (half_pos ht)
  let p := x t
  let e := extChartAt STModel p
  have hp' : x t ∈ e.source := mem_extChartAt_source p
  have hD := (h t ht).2 p hp'
  have hF : HasDerivAt (e ∘ x) (chartForward p (x t) (c t).2) t :=
    (ContinuousLinearMap.fst ℝ SpaceTimeModel SpaceTimeModel).hasFDerivAt.comp_hasDerivAt t hD
  have hNe : chartForward p (x t) (c t).2 ≠ 0 := by
    intro hzero
    have hz := (chartBackward_forward p (x t) hp' (c t).2).symm.trans
      ((congrArg (chartBackward p (x t)) hzero).trans ((chartBackward p (x t)).map_zero))
    have hFut := (hFuture t ht).2
    have hZ : H.g (c t).1 (c t).2 (H.timeDirection (c t).1) = 0 :=
      (congrArg (fun u : TVec (c t).1 => H.g (c t).1 u (H.timeDirection (c t).1)) hz).trans
        (congrArg (fun B : TVec (c t).1 →L[ℝ] ℝ => B (H.timeDirection (c t).1)) ((H.g (c t).1).map_zero))
    exact hFut.ne hZ
  obtain ⟨a,ha,haNe⟩ := horizon_actual_nonzero_derivative_distinct_past (e ∘ x) t _ hF hNe ε hε
  have hapos : 0 < a := by
    have hh : ε ≤ t/2 := min_le_right _ _
    linarith only [ht,ha.1,hh]
  have hMap : MapsTo x (Icc a t) N := by
    intro s hs
    apply hB
    rw [mem_ball,Real.dist_eq,abs_lt]
    have he : ε ≤ δ := min_le_left _ _
    exact ⟨by linarith only [ha.1,hs.1,he],by linarith only [hs.2,hδ]⟩
  have hc : ContinuousOn x (Icc a t) := fun r hr =>
    ((h r (hapos.trans_le hr.1)).1).continuousWithinAt
  have hC (r : ℝ) (hr : r ∈ Ioo a t) :
      MDifferentiableAt RModel STModel x r ∧ FutureCausal H.g H.timeDirection (x r) (velocity x r) := by
    have hpR := hapos.trans hr.1
    obtain ⟨hd,hV⟩ := H.original_normalized_null_actual_velocity O c r (h r hpR)
    exact ⟨hd,hV.symm ▸ hFuture r hpR⟩
  have hE := hRoom x a t ha.2.le hMap hc hC (hCl a hapos) hy.symm
  exact haNe (congrArg e (hE.trans hy))

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_positive_null_phase_in_cut_closure_lies_in_edge
