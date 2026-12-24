import C30RSeatEndsTheActualCompactMaterialLogarithmicCylinderStaysStrictlyChronologicallyOrderedForEveryRealHeightAndMeetsEvenTheClosureOfTheOriginalSectionAtMostOnce
import TOD6_OTHER_END_ACTUAL_THE_WRITTEN_PAIRING_OF_ANY_GENUINE_TUBE_COLUMN_WITH_THE_TRUE_PHYSICAL_TIME_DIRECTION_IS_ITS_INTRINSIC_MANIFOLD_COLUMN_PAIRING_IN_EVERY_ORIGINAL_CHART
import GEODESIC_ACTUAL_NORMAL_ORIENTATION_R2
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

/-- The old physical time direction, not the Killing vector, chooses a
consistent orientation on any one regular timelike material fibre. In
particular neither a globally signed collection of arms nor a bound on a
section's clock is required to exclude a second crossing of that fibre. -/
theorem an_actual_smooth_timelike_material_logarithmic_arc_is_chronological_in_one_direction_without_an_assumed_orientation_of_its_writer
 (H:ClassificationInput (M:=M) (S:=S))(c:ℝ→M)(a b:ℝ)(lt:a<b)
 (reg:∀t∈Icc a b,ContMDiffAt RModel STModel ∞ c t)
 (price:∀t∈Icc a b,H.g (c t) (velocity c t) (velocity c t)<0):
 Chronological H.g H.timeDirection (c a) (c b) ∨ Chronological H.g H.timeDirection (c b) (c a):=by
 let I:=Icc a b
 let β:=fun t:ℝ=>H.g (c t) (velocity c t) (H.timeDirection (c t))
 have nz(t:ℝ)(ht:t∈I):β t≠0:=by
   have q:=price t ht
   have nv:velocity c t≠0:=by intro z;rw [z,map_zero] at q;exact (lt_irrefl _ q)
   intro pair
   exact (not_le_of_gt (H.timelike_direction (c t))) (actualLorentz_causalPerp_nonnegative H.g H.lorentz (c t) (velocity c t) _ nv q.le pair)
 have co:ContinuousOn β I:=by
   intro x hx
   let p:=c x;let e:=extChartAt STModel p
   let G:=coordTensor H.g p;let V:=writtenTime H.timeDirection p
   let data:=actualChartCone H.g H.g_smooth H.lorentz H.timeDirection H.direction_continuous H.timelike_direction p (Subset.refl e.target)
   let Z:=e ∘ c
   let W:=fun t:ℝ=>fderiv ℝ Z t (1:ℝ)
   have src(t:ℝ)(ht:t∈I)(hs:c t∈e.source):∀ᶠ u in 𝓝 t,c u∈e.source:=
     (reg t ht).continuousAt.eventually ((isOpen_extChartAt_source p).mem_nhds hs)
   have smooth(t:ℝ)(ht:t∈I)(hs:c t∈e.source):ContDiffAt ℝ ∞ Z t:=by
     have es:ContMDiffAt STModel STModel ∞ e (c t):=contMDiffAt_extChartAt' (by simpa only [e,extChartAt_source] using hs)
     exact contMDiffAt_iff_contDiffAt.mp (es.comp t (reg t ht))
   have x0:c x∈e.source:=mem_extChartAt_source p
   have z0:Z x∈e.target:=e.map_source x0
   have zp:ContinuousAt Z x:=(smooth x hx x0).continuousAt
   have wp:ContinuousAt W x:=((smooth x hx x0).continuousAt_fderiv (by simp)).clm_apply continuousAt_const
   have ne:∀ᶠ t in 𝓝 x,c t∈e.source:=src x hx x0
   have tz:∀ᶠ t in 𝓝 x,Z t∈e.target:=ne.mono (fun _ hs=>e.map_source hs)
   have read(t:ℝ)(ht:t∈I)(hs:c t∈e.source):chartB G (Z t) (W t) (V (Z t))=β t:=
     H.other_end_actual_any_native_C2_tube_reads_the_same_written_pairing_of_a_true_column_with_the_physical_time_direction c p t 1 (src t ht hs) ((smooth t ht hs).differentiableAt (by simp))
   have tc:=data.pair_tendsto z0 zp.tendsto tz wp.tendsto
   change Tendsto β (𝓝[I] x) (𝓝 (β x))
   rw [←read x hx x0]
   apply (tc.mono_left nhdsWithin_le_nhds).congr'
   filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds ne] with t ht hs using read t ht hs
 have ha:a∈I:=left_mem_Icc.mpr lt.le
 rcases (nz a ha).lt_or_gt with neg|pos
 · left
   have sign:=actual_interval_sign co nz ha neg
   exact a_genuine_future_timelike_real_logarithmic_subarc_strictly_orders_its_physical_endpoints H c a b lt
    (fun t ht=>⟨(reg t ht).mdifferentiableAt (by simp),price t ht,sign t ht⟩)
 · right
   have minus:∀t∈I,-β t≠0:=fun t ht=>neg_ne_zero.mpr (nz t ht)
   have sign:=actual_interval_sign (h:=fun t=>-β t) co.neg minus ha (neg_lt_zero.mpr pos)
   let k:=positiveAffineCut b a
   have ct:Continuous k:=by change Continuous (fun t:ℝ=>b+(a-b)*t);fun_prop
   have into:MapsTo k (Icc (0:ℝ) 1) I:=by
     intro s hs;change b+(a-b)*s∈Icc a b
     have nn:=mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr lt.le) hs.1
     have lo:=mul_le_mul_of_nonpos_left hs.2 (sub_nonpos.mpr lt.le)
     exact ⟨by linarith,by linarith⟩
   apply Relation.TransGen.single
   refine ⟨c∘k,?_,?_,(show ContinuousOn c I from fun t ht=>(reg t ht).continuousAt.continuousWithinAt).comp ct.continuousOn into,?_⟩
   · simp only [Function.comp_apply,k,positiveAffineCut,mul_zero,add_zero]
   · change c (b+(a-b)*1)=c a;congr 1;ring
   · intro s hs
     have h:=into (Ioo_subset_Icc_self hs)
     have dc:MDifferentiableAt RModel STModel c (k s):=(reg _ h).mdifferentiableAt (by simp)
     have dk:MDifferentiableAt RModel RModel k s:=mdifferentiableAt_iff_differentiableAt.mpr (positiveAffineCut_hasDerivAt b a s).differentiableAt
     refine ⟨dc.comp s dk,?_⟩
     change FutureTimelike H.g H.timeDirection (c (k s)) (velocity (c∘positiveAffineCut b a) s)
     rw [velocity_positiveAffineCut c b a s dc]
     have κ:a-b<0:=sub_neg.mpr lt
     have v:=price _ h
     have θ:0<β (k s):=neg_lt_zero.mp (sign _ h)
     exact ⟨by simpa only [map_smul,smul_apply,smul_eq_mul,mul_assoc] using mul_neg_of_neg_of_pos κ (mul_pos_of_neg_of_neg κ v),
       by simpa only [map_smul,smul_apply,smul_eq_mul,β] using mul_neg_of_neg_of_pos κ θ⟩

theorem an_original_acausal_sections_closed_physical_image_has_at_most_one_height_on_an_actual_unoriented_smooth_timelike_fibre
 (H:ClassificationInput (M:=M) (S:=S))(c:ℝ→M)(S₁:Set H.outside)
 (ac:∀x y:H.outside,x∈S₁→y∈S₁→CausalIn H.g H.timeDirection H.outside x y→x=y)
 (reg:∀t:ℝ,ContMDiffAt RModel STModel ∞ c t)(price:∀t:ℝ,H.g (c t) (velocity c t) (velocity c t)<0):
 ∀s t:ℝ,c s∈closure ((Subtype.val:H.outside→M) '' S₁)→c t∈closure ((Subtype.val:H.outside→M) '' S₁)→s=t:=by
 have no:=(H.the_ambient_closure_and_every_separated_closure_of_the_same_original_DOC_acausal_cut_have_no_chronologically_related_endpoints_in_either_direction_including_coincident_events S₁ ac).1
 have sep (s t:ℝ)(st:s<t)(ps:c s∈closure ((Subtype.val:H.outside→M) '' S₁))(pt:c t∈closure ((Subtype.val:H.outside→M) '' S₁)):False:=by
   rcases an_actual_smooth_timelike_material_logarithmic_arc_is_chronological_in_one_direction_without_an_assumed_orientation_of_its_writer H c s t st (fun u _=>reg u) (fun u _=>price u) with h|h
   · exact no _ ps _ pt h
   · exact no _ pt _ ps h
 intro s t ps pt
 rcases lt_trichotomy s t with h|h|h
 · exact False.elim (sep _ _ h ps pt)
 · exact h
 · exact False.elim (sep _ _ h pt ps)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.an_actual_smooth_timelike_material_logarithmic_arc_is_chronological_in_one_direction_without_an_assumed_orientation_of_its_writer
#print axioms EMClassification.C30RSeatEnds.an_original_acausal_sections_closed_physical_image_has_at_most_one_height_on_an_actual_unoriented_smooth_timelike_fibre
