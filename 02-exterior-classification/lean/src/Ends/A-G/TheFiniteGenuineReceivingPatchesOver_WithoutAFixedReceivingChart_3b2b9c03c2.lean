import C30RSeatEndsTheActualMetricAndFaradayPullbacksOnOneGenuineFixedAnnulusKeepTheirFullLinearJetErrorThroughAnArbitrarilyChangingBoundedRepresentativeOfTheTrueMaterialPhaseR2

namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Matrix WedgeEdge Tod4 Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators
noncomputable section
local notation "X₄" => SpaceTimeModel

/-- Compactness is in (representative, source point), not in a single
receiver's angular coordinates. Bounds and physical thresholds may differ
between the actual launch/receiving patch pairs. -/
theorem genuinely_local_uniform_prices_over_every_compact_representative_and_launch_point_give_one_linear_bound_for_every_fixed_angular_and_radial_word_of_the_actual_annular_error
 (J:Set ℝ)(K:Set X₄)(jc:IsCompact J)(kc:IsCompact K)(f:ℝ→ℝ)(phase:∀ε>0,f ε∈J)
 (g:ℝ→Cov2)(h:Cov2)
 (localPrice:∀p∈J×ˢK,∃O:Set (ℝ×X₄),IsOpen O ∧ p∈O ∧ ∃η>0,
  ∀i j:Ix4,∀I:List Ix4,∃B≥0,∀ε∈Ioo (0:ℝ) η,∀z∈K,(f ε,z)∈O→
  |gncActualOrdinaryWord I (fun w=>g ε w i j-h w i j) z|≤B*ε):
 ∃η>0,∀i j:Ix4,∀I:List Ix4,∃B≥0,∀ε∈Ioo (0:ℝ) η,∀z∈K,
  |gncActualOrdinaryWord I (fun w=>g ε w i j-h w i j) z|≤B*ε:=by
 classical
 let X:=↥(J×ˢK)
 choose O oo center η pos price using fun p:X=>localPrice p.val p.property
 obtain ⟨N,cover⟩:=(jc.prod kc).elim_finite_subcover O oo (fun p hp=>mem_iUnion.mpr ⟨⟨p,hp⟩,center ⟨p,hp⟩⟩)
 have small(Q:Finset X):∃b>0,∀p∈Q,b≤η p:=by
   induction Q using Finset.induction_on with
   | empty =>exact ⟨1,zero_lt_one,by simp⟩
   | @insert a A hx ih =>
     obtain ⟨b,bp,bd⟩:=ih
     refine ⟨min b (η a),lt_min bp (pos a),?_⟩
     intro p hp;rcases Finset.mem_insert.mp hp with rfl|h
     · exact min_le_right _ _
     · exact (min_le_left _ _).trans (bd p h)
 obtain ⟨b,bp,bd⟩:=small N
 refine ⟨b,bp,?_⟩
 intro i j I
 choose B hn rate using fun p:X=>price p i j I
 refine ⟨∑p∈N,B p,Finset.sum_nonneg (fun p _=>hn p),?_⟩
 intro ε ep z hz
 have own:(f ε,z)∈J×ˢK:=⟨phase ε ep.1,hz⟩
 obtain ⟨p,pn,pr⟩:=mem_iUnion₂.mp (cover own)
 exact (rate p ε ⟨ep.1,ep.2.trans_le (bd p pn)⟩ z hz pr).trans
   (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f:=B) (fun p _=>hn p) pn) ep.1.le)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.genuinely_local_uniform_prices_over_every_compact_representative_and_launch_point_give_one_linear_bound_for_every_fixed_angular_and_radial_word_of_the_actual_annular_error
