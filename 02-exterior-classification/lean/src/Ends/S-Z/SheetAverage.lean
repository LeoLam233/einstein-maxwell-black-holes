import TOD2_WEDGE_ACTUAL_ONE_SHEET_NORMALIZED_TIME_SHIFT_R2
open Set Filter Function Topology MeasureTheory
namespace EMClassification.C30RSeatEnds
noncomputable section
def clipAtPhysicalRadius (δ x:ℝ):ℝ:=max 0 (min 1 ((x+δ)/(2*δ)))
theorem physical_radius_clip_continuous (δ:ℝ):Continuous (clipAtPhysicalRadius δ):=
  continuous_const.max (continuous_const.min ((continuous_id.add continuous_const).div_const _))
theorem clip_zero_below (δ:ℝ)(positive:0<δ){t:ℝ}(ht:t≤ -δ):clipAtPhysicalRadius δ t=0:=by
  apply max_eq_left
  exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
theorem clip_one_above (δ:ℝ)(positive:0<δ){t:ℝ}(ht:δ≤t):clipAtPhysicalRadius δ t=1:=by
  change max 0 (min 1 ((t+δ)/(2*δ)))=1
  rw [min_eq_left ((le_div_iff₀ (by linarith:0<2*δ)).mpr (by linarith))];norm_num
theorem clip_mono (δ:ℝ)(positive:0<δ):Monotone (clipAtPhysicalRadius δ):=
  fun _ _ h=>max_le_max le_rfl (min_le_min le_rfl (div_le_div_of_nonneg_right (by linarith) (by linarith)))
theorem clip_above_zero_is_strict (δ:ℝ)(dp:0<δ){r:ℝ}(rp:0<r):
    clipAtPhysicalRadius δ 0<clipAtPhysicalRadius δ r:=by
  have one:(1/2:ℝ)<1:=by norm_num
  have h:(1/2:ℝ)<(r+δ)/(2*δ):=(lt_div_iff₀ (by linarith)).mpr (by linarith)
  have base:clipAtPhysicalRadius δ 0=1/2:=by
    unfold clipAtPhysicalRadius
    rw [zero_add,show δ/(2*δ)=(1/2:ℝ) by field_simp]
    norm_num
  rw [base]
  exact (lt_min one h).trans_le (le_max_right _ _)

def measuredWholeTime {X:Type*}(a:ℝ→X→X)(r:X→ℝ)(δ:ℝ)(x:X):ℝ:=
    ∫s:ℝ,clipAtPhysicalRadius δ (r (a s x))-clipAtPhysicalRadius 1 s

/-- Integration only uses the *difference* of the two physical cutoffs.
The resulting clock has its exact stationary shift at every real time on
the original swept sheet, without integrating a nonvanishing constant tail. -/
theorem measured_two_sided_stationary_strip_pays_its_own_whole_time_with_exact_translation
    {X:Type*}[TopologicalSpace X](a:ℝ→X→X)(r:X→ℝ)(δ:ℝ)(dp:0<δ)
    (group:∀s t y,a (s+t) y=a s (a t y))
    (ct:∀x,Continuous (fun s:ℝ=>r (a s x)))
    (trapped:∀p:X,∃T:ℝ,0≤T ∧ (∀s,T≤s→δ<r (a s p)) ∧ ∀s,s≤ -T→ r (a s p)< -δ):
    ∀s p, measuredWholeTime a r δ (a s p)=measuredWholeTime a r δ p+s:=by
  intro s p
  obtain ⟨T,d,tr,lo⟩:=trapped p
  let B:=max T 1
  have hi:T≤B:=le_max_left _ _
  have pos:(1:ℝ)≤B:=le_max_right _ _
  let f:=fun t:ℝ=>clipAtPhysicalRadius δ (r (a t p));let ζ:=clipAtPhysicalRadius 1
  have h:=(original_renormalized_whole_real_average_translation f ζ ((physical_radius_clip_continuous δ).comp (ct p)) (physical_radius_clip_continuous 1) B (d.trans hi)
    (fun t ht=>clip_zero_below δ dp (lo t (by linarith)).le)
    (fun t ht=>clip_one_above δ dp (tr t (hi.trans ht)).le)
    (fun t ht=>clip_zero_below 1 zero_lt_one (by linarith))
    (fun t ht=>clip_one_above 1 zero_lt_one (pos.trans ht)) s)
  change (∫ t:ℝ,clipAtPhysicalRadius δ (r (a t (a s p)))-ζ t)=_
  simp_rw [←group]
  exact h
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.measured_two_sided_stationary_strip_pays_its_own_whole_time_with_exact_translation
