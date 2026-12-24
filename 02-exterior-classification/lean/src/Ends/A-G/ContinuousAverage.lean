import C30RSeatEndsSheetAverage
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open Set Filter Function Topology MeasureTheory
namespace EMClassification.C30RSeatEnds
noncomputable section

private theorem true_finite_window (f:ℝ→ℝ)(B:ℝ)(p:0≤B)(cut:∀t,t≤ -B ∨ B≤t→f t=0):
    (∫t:ℝ,f t)=∫t in -B..B,f t:=by
  rw [intervalIntegral.integral_of_le (by linarith only [p]),←integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with t
  by_cases h:t∈Ioc (-B) B
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h]
    apply cut
    by_contra! bad
    exact h ⟨bad.1,bad.2.le⟩

private theorem true_finite_integrable (f:ℝ→ℝ)(fc:Continuous f)(B:ℝ)(cut:∀t,t≤ -B ∨ B≤t→f t=0):Integrable f:=by
  have it:IntegrableOn f (Icc (-B) B):=fc.continuousOn.integrableOn_compact isCompact_Icc
  have ht:Integrable ((Icc (-B) B).indicator f):=(integrable_indicator_iff measurableSet_Icc).mpr it
  apply ht.congr
  filter_upwards with t
  by_cases h:t∈Icc (-B) B
  · exact indicator_of_mem h f
  · rw [indicator_of_notMem h]
    symm;apply cut;by_contra! no;exact h ⟨no.1.le,no.2.le⟩

/-- A locally uniform physical escape estimate proves continuity of the
actual whole-line average, not just a different interval formula at each
point. The stationary evolution need only be continuous. -/
theorem the_measured_whole_time_is_continuous_from_its_actual_locally_uniform_stationary_exit_strips
    {X:Type*}[TopologicalSpace X](a:ℝ→X→X)(r:X→ℝ)(δ:ℝ)(dp:0<δ)
    (ct:Continuous (fun z:ℝ×X=>r (a z.1 z.2)))
    (strip:∀p:X,∃T:ℝ,0≤T ∧ ∀ᶠ x in 𝓝 p,(∀s,T≤s→δ<r (a s x)) ∧ ∀s,s≤ -T→ r (a s x)< -δ):
    Continuous (measuredWholeTime a r δ):=by
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨T,tp,v⟩:=strip p
  let B:=max T 1
  have tB:T≤B:=le_max_left _ _
  have one:(1:ℝ)≤B:=le_max_right _ _
  let f:=fun (x:X)(t:ℝ)=>clipAtPhysicalRadius δ (r (a t x))-clipAtPhysicalRadius 1 t
  have cf:Continuous (Function.uncurry f):=((physical_radius_clip_continuous δ).comp (ct.comp (continuous_snd.prodMk continuous_fst))).sub ((physical_radius_clip_continuous 1).comp continuous_snd)
  have ci:Continuous (fun x:X=>∫t in (-B)..B,f x t):=(intervalIntegral.continuous_parametric_primitive_of_continuous (μ:=volume) (a₀:= -B) cf).comp (continuous_id.prodMk continuous_const)
  have same:measuredWholeTime a r δ=ᶠ[𝓝 p]fun x:X=>∫t in -B..B,f x t:=by
    filter_upwards [v] with x hit
    apply true_finite_window (f x) B (tp.trans tB)
    intro t h
    rcases h with small|large
    · simp only [f,clip_zero_below δ dp (hit.2 t (by linarith)).le,clip_zero_below 1 zero_lt_one (by linarith: t≤ -1),sub_self]
    · simp only [f,clip_one_above δ dp (hit.1 t (tB.trans large)).le,clip_one_above 1 zero_lt_one (one.trans large),sub_self]
  exact ci.continuousAt.congr same.symm

/-- If the ordered stationary images of two positions bracket each other for
all times, and one passes its own zero cut strictly while the other is later,
the true average is strictly larger. This uses nonzero continuous density
on a real interval of times, not the measure of a singleton. -/
theorem measured_whole_time_is_strictly_ordered_on_true_affine_fibres
    {X:Type*}[TopologicalSpace X](a:ℝ→X→X)(r:X→ℝ)(δ:ℝ)(dp:0<δ)
    (ct:∀p,Continuous (fun s:ℝ=>r (a s p)))
    (strip:∀p:X,∃T:ℝ,0≤T ∧ (∀s,T≤s→δ<r (a s p)) ∧ ∀s,s≤ -T→ r (a s p)< -δ)
    (x y:X)(order:∀s,r (a s x)<r (a s y))(q:ℝ)(zero:r (a q x)=0):
    measuredWholeTime a r δ x<measuredWholeTime a r δ y:=by
  let F:=fun (z:X)(s:ℝ)=>clipAtPhysicalRadius δ (r (a s z))-clipAtPhysicalRadius 1 s
  have c(z:X):Continuous (F z):=((physical_radius_clip_continuous δ).comp (ct z)).sub (physical_radius_clip_continuous 1)
  have it(z:X):Integrable (F z):=by
    obtain ⟨T,tp,hi,lo⟩:=strip z
    let B:=max T 1
    have tB:T≤B:=le_max_left _ _
    have one:(1:ℝ)≤B:=le_max_right _ _
    apply true_finite_integrable _ (c z) B
    intro s h
    rcases h with l|h
    · simp only [F,clip_zero_below δ dp (lo s (by linarith)).le,clip_zero_below 1 zero_lt_one (by linarith: s≤ -1),sub_self]
    · simp only [F,clip_one_above δ dp (hi s (tB.trans h)).le,clip_one_above 1 zero_lt_one (one.trans h),sub_self]
  have positive0:(F y-F x) q≠0:=by
    have rs:0<r (a q y):=zero ▸ order q
    change (clipAtPhysicalRadius δ (r (a q y))-_)-(clipAtPhysicalRadius δ (r (a q x))-_)≠0
    rw [zero];linarith [clip_above_zero_is_strict δ dp rs]
  have nonnegative:0≤F y-F x:=by
    intro s
    change 0≤(clipAtPhysicalRadius δ (r (a s y))-_)-(clipAtPhysicalRadius δ (r (a s x))-_)
    linarith [clip_mono δ dp (order s).le]
  have v:=integral_pos_of_integrable_nonneg_nonzero ((c y).sub (c x)) ((it y).sub (it x)) nonnegative positive0
  change 0<(∫s:ℝ,F y s-F x s) at v
  rw [integral_sub (it y) (it x)] at v
  exact sub_pos.mp v
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_measured_whole_time_is_continuous_from_its_actual_locally_uniform_stationary_exit_strips
#print axioms EMClassification.C30RSeatEnds.measured_whole_time_is_strictly_ordered_on_true_affine_fibres
