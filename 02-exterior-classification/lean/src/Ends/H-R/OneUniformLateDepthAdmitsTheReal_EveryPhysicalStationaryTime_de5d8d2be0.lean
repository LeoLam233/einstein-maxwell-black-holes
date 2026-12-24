import C30RSeatEndsEveryActualClosedInnerSwitchPointHasItsGenuineSignedPageRatioInOneFixedCompactTimeZeroWindowAndShrinksIntoTheOriginalPhysicalNormalRoomR2

namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology
noncomputable section
set_option autoImplicit false

theorem a_single_late_hit_of_the_original_compact_extreme_horizon_controls_the_physical_Gaussian_radius_and_the_true_log_cut_on_both_closed_edges_without_bounding_the_time
 {C:Type*}[TopologicalSpace C][CompactSpace C](Γ:C→ℝ)(sc:Continuous Γ)(sp:∀x,0<Γ x)
 (η l:ℝ)(ep:0<η):∃d>0,∀ε∈Ioo (0:ℝ) d,∀r∈Icc (ε/2) ε,∀y:C,
  l < -Real.log r ∧ Γ y*r∈Ioo (0:ℝ) η:=by
 obtain ⟨M,ub⟩:=(isCompact_range sc).bddAbove
 let B:=max 1 M
 have bp:0<B:=zero_lt_one.trans_le (le_max_left _ _)
 refine ⟨min (η/B) (Real.exp (-l)),lt_min (div_pos ep bp) (Real.exp_pos _),?_⟩
 intro ε he r hr y
 have rp:0<r:=(half_pos he.1).trans_le hr.1
 have le:Γ y≤B:=(ub (mem_range_self y)).trans (le_max_right _ _)
 have lraw:r<Real.exp (-l):=hr.2.trans_lt (he.2.trans_le (min_le_right _ _))
 have val:r<η/B:=hr.2.trans_lt (he.2.trans_le (min_le_left _ _))
 have hyp:r*B<η:=(lt_div_iff₀ bp).mp val
 have logEq:=Real.log_lt_log rp lraw
 rw [Real.log_exp] at logEq
 exact ⟨by linarith only [logEq],mul_pos (sp y) rp,(mul_le_mul_of_nonneg_right le rp.le).trans_lt (by simpa only [mul_comm] using hyp)⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_single_late_hit_of_the_original_compact_extreme_horizon_controls_the_physical_Gaussian_radius_and_the_true_log_cut_on_both_closed_edges_without_bounding_the_time
