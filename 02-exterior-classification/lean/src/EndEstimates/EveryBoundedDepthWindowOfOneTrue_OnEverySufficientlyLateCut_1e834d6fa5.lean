import C30RTod6TheSameRealUncutPositiveFillingPageReadsItsOwnChosenNativeAtlasAndPhysicalTensorSimultaneouslyOnTheWholeParameterBand
namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric ContinuousLinearMap TopologicalSpace Tod4 Tod3.RestHarmonic
open scoped Topology BigOperators ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "Ω" => (ℝ×ℝ)

/-- Cut membership and avoidance of all artificial closed switch bands are
consequences of the same disjoint true logarithmic end and clipped cap radius.
The retained page contains the entire angular carrier, not just a compact
subcollection of one receiving chart. The normal threshold works along the
whole old core of this end, independently of time, parameter and height. -/
theorem c30rTod6_the_entire_original_angular_window_below_the_true_active_log_cut_is_one_open_unchanged_positive_page_of_this_actual_cofinal_double
 {Q I J:Type*}[TopologicalSpace Q][Fintype I]{Y:I→Type*}[∀i,TopologicalSpace (Y i)]
 (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(a b c:I→ℝ)(outer:I→Bool)(φ:I→ℝ→ℝ)
 (targets:∀i,(e i).target=Ioi (a i)×ˢ(univ:Set (Y i)))
 (disj:Pairwise (fun i j=>Disjoint (e i).source (e j).source))
 (late:∀i,b i+1+Real.log 8<c i)
 (anti:∀i,StrictAnti (φ i))(one:∀i,φ i (b i)=1)
 (X:C30RTod5SamePhysicalCutRadius e c φ)(L:(ℝ×Ω)≃L[ℝ]V)
 (A:ActualFillingOriginalInteriorAndTerminalCharts (X.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)) Q J Ω)
 (R:C30RTod5ActualSameTruncationShellRoster A L I)
 (side:∀i,R.side i=Subtype.val ⁻¹' (e i).source)
 (scale:∀i,let g:=(c30rTod5PhysicalDepthGap (outer i) (c i) (b i))⁻¹
    let eps:=c30rTod5OriginalRatioScale (outer i) (c i)
    R.hi i=g*(if outer i then 2*eps else 3*eps/4))
 (i:I):
 ∃O:Opens Q,(∀q,q∈O ↔ q∈(e i).source ∧ (e i q).1<b i) ∧
   ∃keep:(O:Set Q)⊆c30rTod5SameOriginalCut e c,
    (∀q (h:q∈O),(⟨q,keep h⟩:c30rTod5SameOriginalCut e c)∉R.baseClosed ∧ X.radius q=1) ∧
    (∀d∈Ioo (a i) (b i),∀y:Y i,(d,y)∈(e i).target ∧ (e i).symm (d,y)∈O):=by
 classical
 let O:Set Q:=(e i).source∩(e i)⁻¹'((Iio (b i))×ˢ(univ:Set (Y i)))
 have Oo:IsOpen O:=(e i).continuousOn.isOpen_inter_preimage (e i).open_source (isOpen_Iio.prod isOpen_univ)
 have oo(q:Q):q∈O ↔ q∈(e i).source ∧ (e i q).1<b i:=by
   change (_ ∧ _ ∧ _∈(univ:Set (Y i))) ↔ _
   exact ⟨fun h=>⟨h.1,h.2.1⟩,fun h=>⟨h.1,h.2,mem_univ _⟩⟩
 have cut:b i<c i:=by have z:=late i;have lg:0<Real.log (8:ℝ):=Real.log_pos (by norm_num);linarith
 have small:R.hi i<1:=by
   have paid:=c30rTod5_the_true_log_depths_force_the_actual_fixed_ratio_model_band_scales_and_the_same_old_reference_rim (outer i) (b i) (b i+1) (c i) (lt_add_one _) (late i)
   rw [scale i]
   exact (paid.2.2.2.2.2.2.2.1).trans (paid.2.2.2.2.2.2.2.2.1.trans paid.2.2.2.2.2.2.2.2.2.1)
 have index(q:Q)(hi:q∈(e i).source)(j:I)(hj:q∈(e j).source):j=i:=by
   by_contra ne
   exact Set.disjoint_left.mp (disj ne) hj hi
 have keep:O⊆c30rTod5SameOriginalCut e c:=by
   intro q qO inCut
   obtain ⟨j,hj,past⟩:=mem_iUnion.mp inCut
   have h:=(oo q).1 qO
   have eq:=index q h.1 j hj
   subst j
   exact (not_lt_of_ge (h.2.trans cut).le) past
 refine ⟨⟨O,Oo⟩,oo,keep,?_,?_⟩
 · intro q qO
   have h:=(oo q).1 qO
   have top:1≤φ i ((e i q).1):=(one i) ▸ (anti i).antitone h.2.le
   have r₁:X.radius q=1:=by
     rw [X.exactClippedRadius i q h.1,min_eq_left (top.trans (le_max_right _ _))]
   refine ⟨?_,r₁⟩
   intro bad
   obtain ⟨j,hj,bound⟩:=mem_iUnion.mp bad
   rw [side j] at hj
   have same:=index q h.1 j hj
   subst j
   change X.radius q≤R.hi i at bound
   linarith only [r₁,small,bound]
 · intro d h y
   have dt:(d,y)∈(e i).target:=by rw [targets];exact ⟨h.1,mem_univ _⟩
   refine ⟨dt,(oo _).2 ⟨(e i).map_target dt,?_⟩⟩
   rw [(e i).right_inv dt]
   exact h.2

/-- The same original logarithmic labels used in the actual cofinal double
eventually keep a whole prescribed bounded depth band at once in all later
cuts. The bound is independent of the size of its angular carrier. -/
theorem c30rTod6_any_fixed_real_log_depth_band_is_below_every_later_native_cut_with_one_common_index_for_all_of_its_original_angles
 (start base reference upper:ℝ):
 ∃N:ℕ,∀n≥N,∀h≤upper,h<max start (max base reference)+(n:ℝ)+1:=by
 obtain ⟨N,hN⟩:=exists_nat_gt (upper-max start (max base reference))
 refine ⟨N,?_⟩;intro n hn h hb
 have hNn:(N:ℝ)≤n:=by exact_mod_cast hn
 linarith

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_entire_original_angular_window_below_the_true_active_log_cut_is_one_open_unchanged_positive_page_of_this_actual_cofinal_double
#print axioms EMClassification.C30RSeatEnds.c30rTod6_any_fixed_real_log_depth_band_is_below_every_later_native_cut_with_one_common_index_for_all_of_its_original_angles
