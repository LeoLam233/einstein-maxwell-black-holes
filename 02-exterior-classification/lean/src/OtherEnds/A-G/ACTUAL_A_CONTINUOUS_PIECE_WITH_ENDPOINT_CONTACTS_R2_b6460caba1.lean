import TOD6_HORIZON_GENERATOR_ORTHOGONALITY_ODE_R3
import TOD6_HORIZON_GENERATOR_ACTUAL_INFINITE_BRANCH_CONTACT_R2
open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
theorem an_actual_continuous_piece_with_nonnegative_velocity_on_one_open_value_band_preserves_its_middle_closed_superlevel
    (f:ℝ→ℝ) {l c r:ℝ} (hl:l<c) (hr:c<r)
    (hc:ContinuousOn f (Icc (0:ℝ) 1))
    (hd:∀ t∈Ioo (0:ℝ) 1,f t∈Ioo l r→DifferentiableAt ℝ f t ∧ 0≤deriv f t)
    (start:c≤f 0) : c≤f 1:=by
  by_contra! below
  let I:Set ℝ:=Icc 0 1
  let F:I→ℝ:=fun x=>f x
  let C:Set I:={x|F x=c}
  have cont:Continuous F:=continuousOn_iff_continuous_domRestrict.mp hc
  have compact:IsCompact C:=(isClosed_eq cont continuous_const).isCompact
  obtain ⟨a,ain,fa⟩:=intermediate_value_Icc' (show (0:ℝ)≤1 by norm_num) hc
    (show c∈Icc (f 1) (f 0) from ⟨below.le,start⟩)
  have cn:C.Nonempty:=⟨⟨a,ain⟩,fa⟩
  obtain ⟨t,tc,last⟩:=compact.exists_isMaxOn cn (continuous_subtype_val.continuousOn : ContinuousOn ((↑):I→ℝ) C)
  have ht:(t:ℝ)∈Icc 0 1:=t.2
  have ft:f (t:ℝ)=c:=tc
  have lt1:(t:ℝ)<1:=lt_of_le_of_ne ht.2 (fun e=>by rw [e] at ft;exact below.ne ft)
  have fb:f (t:ℝ)∈Ioo l r:=ft.symm ▸ ⟨hl,hr⟩
  have hn:f ⁻¹' Ioo l r∈𝓝[Icc (0:ℝ) 1] (t:ℝ):=(hc t ht) (isOpen_Ioo.mem_nhds fb)
  obtain ⟨δ,hδ,hN⟩:=Metric.mem_nhdsWithin_iff.mp hn
  let b:=min ((t:ℝ)+δ/2) 1
  have tb:(t:ℝ)<b:=lt_min (by linarith) lt1
  have b1:b≤1:=min_le_right _ _
  have band:MapsTo f (Icc (t:ℝ) b) (Ioo l r):=by
    intro w hw
    apply hN
    refine ⟨?_,ht.1.trans hw.1,hw.2.trans b1⟩
    rw [mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hw.1)]
    have bound:=hw.2.trans (min_le_left ((t:ℝ)+δ/2) 1)
    linarith
  have J(w:ℝ)(hw:w∈Ioo (t:ℝ) b):w∈Ioo (0:ℝ) 1:=⟨ht.1.trans_lt hw.1,hw.2.trans_le b1⟩
  have mono:MonotoneOn f (Icc (t:ℝ) b):=by
    apply monotoneOn_of_deriv_nonneg (convex_Icc (t:ℝ) b) (hc.mono (Icc_subset_Icc ht.1 b1))
    · intro w hw
      rw [interior_Icc] at hw
      exact (hd w (J w hw) (band (Ioo_subset_Icc_self hw))).1.differentiableWithinAt
    · intro w hw
      rw [interior_Icc] at hw
      exact (hd w (J w hw) (band (Ioo_subset_Icc_self hw))).2
  have fbl:c≤f b:=ft ▸ mono (left_mem_Icc.mpr tb.le) (right_mem_Icc.mpr tb.le) tb.le
  have b0:(0:ℝ)≤b:=ht.1.trans tb.le
  obtain ⟨v,vI,fv⟩:=intermediate_value_Icc' b1 (hc.mono (Icc_subset_Icc b0 le_rfl))
    (show c∈Icc (f 1) (f b) from ⟨below.le,fbl⟩)
  let w:I:=⟨v,b0.trans vI.1,vI.2⟩
  have wC:w∈C:=fv
  have e:v≤(t:ℝ):=last wC
  exact (not_le_of_gt tb) (vI.1.trans e)
end
end EMClassification
#print axioms EMClassification.an_actual_continuous_piece_with_nonnegative_velocity_on_one_open_value_band_preserves_its_middle_closed_superlevel
