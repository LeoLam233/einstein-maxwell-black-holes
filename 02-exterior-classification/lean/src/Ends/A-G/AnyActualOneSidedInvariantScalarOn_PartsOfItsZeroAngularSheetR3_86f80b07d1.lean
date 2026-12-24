import C30RSeatEndsTheGenuineOpenWedgeReturnOnAMissingArmGivesTheSharpEvenQuadraticAndOddLinearRemaindersOfEveryActualCoframeWordOnCompactAngularPiecesR3
open Set Filter Function Metric TopologicalSpace
open scoped ContDiff Topology BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification Tod4 WedgeEdge Tod3.ChartCovariance
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
/-- The estimate is insensitive to whether the material corner really is a
spacetime event. The boost identity need only hold on its true positive
quadrant, even for a scalar whose off-side continuation is not invariant.
-/
theorem the_original_positive_quadrant_period_action_on_a_true_scalar_gives_the_sharp_quadratic_diagonal_error_after_every_physical_coframe_word
 (κ a:ℝ)(gt:1<a)(O:Opens E)(K:Set E)(kc:IsCompact K)(inside:K⊆O)
 (zero:∀y∈K,y 0=0∧y 1=0)(f:E→ℝ)(sm:ContDiffOn ℝ ∞ f O)
 (inv:∀y∈K,∀ᶠ z in 𝓝 y,0<z 0→0<z 1→f z=f (gncActualFourQuadrantBoostCL a z)):
 ∃δ>0,(∀y∈K,∀r∈Icc (0:ℝ) δ,y+r • (eAxis 0+eAxis 1)∈O) ∧
  ∀I:List Ix4,∃B≥0,∀y∈K,∀r∈Icc (0:ℝ) δ,let u:=originalMixedPhysicalCoframeWord κ 0 I f
    |u (y+r • (eAxis 0+eAxis 1))-u y|≤B*r^2:=by
 classical
 let g:Cov2:=fun z i j=>if i=2 ∧ j=2 then f z else 0
 have reg(i j:Ix4):ContDiffOn ℝ ∞ (fun z=>g z i j) O:=by
   by_cases c:i=2 ∧ j=2
   · simpa only [g,if_pos c] using sm
   · simp only [g,if_neg c];exact contDiffOn_const
 have law(y:E)(hv:y∈K)(i j:Ix4):∀ᶠ z in 𝓝 y,0<z 0→0<z 1→g z i j=actualFaceBoostScalar a i*actualFaceBoostScalar a j*g (gncActualFourQuadrantBoostCL a z) i j:=by
   filter_upwards [inv y hv] with z hz
   intro p q
   by_cases c:i=2 ∧ j=2
   · obtain ⟨rfl,rfl⟩:=c
     simpa [g,actualFaceBoostScalar,actualFaceBoostExponent] using hz p q
   · simp [g,c]
 have ax(y:E)(hy:y∈K):0≤y 0 ∧ 0≤y 1 ∧ gncActualFourQuadrantBoostCL a y=y:=by
   obtain ⟨p,q⟩:=zero y hy
   exact ⟨p.ge,q.ge,(gnc_actual_four_quadrant_boost_is_same_linear_map a y).trans (gnc_actual_four_quadrant_boost_fixes_whole_label_axis a y p q)⟩
 obtain ⟨d,dp,dsub⟩:=kc.exists_cthickening_subset_open O.isOpen inside
 let h:=eAxis 0+eAxis 1
 let δ:=d/(‖h‖+1)
 have den:0<‖h‖+1:=by positivity
 have pos:0<δ:=div_pos dp den
 have stay(y:E)(hy:y∈K)(r:ℝ)(hr:r∈Icc 0 δ):y+r • h∈O:=by
   apply dsub
   apply Metric.mem_cthickening_of_dist_le (y+r • h) y d K hy
   rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr.1]
   calc r*‖h‖≤r*(‖h‖+1):=mul_le_mul_of_nonneg_left (by linarith) hr.1
        _≤d:=(le_div_iff₀ den).mp hr.2
 refine ⟨δ,pos,stay,?_⟩
 intro I
 obtain ⟨M,mp,bound⟩:=the_material_one_sided_stationary_law_itself_pays_the_sharp_quadratic_and_linear_estimates_after_every_native_coframe_word_up_to_a_missing_original_origin κ a gt O K kc δ pos g reg ax stay law I 2 2
 refine ⟨M,mp,?_⟩
 intro y hy r hr v
 have eq:actualGraphFaceMetricSign 2*actualGraphFaceMetricSign 2=1:=by change (1:ℝ)*1=1; exact one_mul 1
 have hb:=(bound y hy r hr).1 eq
 simpa [g,actualFaceBoostExponent,v] using hb
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_positive_quadrant_period_action_on_a_true_scalar_gives_the_sharp_quadratic_diagonal_error_after_every_physical_coframe_word
