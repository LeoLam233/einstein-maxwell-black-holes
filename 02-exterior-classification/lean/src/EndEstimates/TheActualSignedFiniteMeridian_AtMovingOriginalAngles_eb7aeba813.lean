import C30RTod6TheTrueCompactSharpExhaustionOfAPositivePhysicalEndSelectsOneSmoothPuncturedLimitAndTheSameOriginalSpacetimeGraphEventsAtEveryMovingAngularAndRadialCut
namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric Topology TopologicalSpace Tod4 Tod3.RestHarmonic
open scoped Topology ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false

/-- A bounded continuous displacement has opposite signs on the two sides of
its unique crossing of the identity. Each displacement may have its own bound. -/
private theorem oppositeSidesOfTheActualClockCrossing
    (f:ℝ→ℝ)(h C:ℝ)(fc:Continuous f)(bound:∀t,|f t|≤C)(cross:∀t,t=f t→t=h):
    (∀t<h,t≤f t) ∧ (∀t>h,f t≤t):=by
  let g:=fun t=>t-f t
  have gc:Continuous g:=continuous_id.sub fc
  constructor
  · intro t th
    by_contra! bad
    let a:=min (t-1) (-C-1)
    have at':a<t:=(min_le_left _ _).trans_lt (sub_one_lt _)
    have fa:= (abs_le.mp (bound a)).1
    have za:g a≤0:=by
      change a-f a≤0
      linarith only [show a≤ -C-1 from min_le_right _ _,fa]
    have zt:0≤g t:=sub_nonneg.mpr bad.le
    obtain ⟨z,hz,eq⟩:=intermediate_value_Icc at'.le gc.continuousOn (show 0∈Icc (g a) (g t) from ⟨za,zt⟩)
    have id:=cross z (sub_eq_zero.mp eq)
    exact (not_le_of_gt th) (id ▸ hz.2)
  · intro t th
    by_contra! bad
    let b:=max (t+1) (C+1)
    have tb:t<b:=(lt_add_one t).trans_le (le_max_left _ _)
    have fb:=(abs_le.mp (bound b)).2
    have zb:0≤g b:=by
      change 0≤b-f b
      linarith only [show C+1≤b from le_max_right _ _,fb]
    have zt:g t≤0:=sub_nonpos.mpr bad.le
    obtain ⟨z,hz,eq⟩:=intermediate_value_Icc tb.le gc.continuousOn (show 0∈Icc (g t) (g b) from ⟨zt,zb⟩)
    have id:=cross z (sub_eq_zero.mp eq)
    exact (not_le_of_gt th) (id ▸ hz.1)

/-- Pointwise convergence at every *fixed* original orbit suffices even if
the true angular motion is nontrivial.  Neither uniform convergence at moving
points nor a choice of a second limiting physical section is presumed. -/
theorem c30rTod6_every_convergent_simple_material_clock_crossing_is_a_true_crossing_of_the_same_uncut_original_pointwise_section
    (f:ℕ→ℝ→ℝ)(F:ℝ→ℝ)(h:ℕ→ℝ)(v:ℝ)
    (pages:∀ᶠ n in atTop,Continuous (f n) ∧ (∃C:ℝ,∀t,|f n t|≤C) ∧ ∀t,t=f n t→t=h n)
    (point:∀t,Tendsto (fun n=>f n t) atTop (𝓝 (F t)))
    (levels:Tendsto h atTop (𝓝 v))(continuous:ContinuousAt F v):v=F v:=by
  have left(t:ℝ)(tv:t<v):t≤F t:=by
    apply ge_of_tendsto (point t)
    filter_upwards [pages,levels.eventually (Ioi_mem_nhds tv)] with n p l
    obtain ⟨C,hC⟩:=p.2.1
    exact (oppositeSidesOfTheActualClockCrossing (f n) (h n) C p.1 hC p.2.2).1 t l
  have right(t:ℝ)(vt:v<t):F t≤t:=by
    apply le_of_tendsto (point t)
    filter_upwards [pages,levels.eventually (Iio_mem_nhds vt)] with n p l
    obtain ⟨C,hC⟩:=p.2.1
    exact (oppositeSidesOfTheActualClockCrossing (f n) (h n) C p.1 hC p.2.2).2 t l
  apply le_antisymm
  · exact le_of_tendsto_of_tendsto (show Tendsto id (𝓝[<] v) (𝓝 v) from nhdsWithin_le_nhds)
      (continuous.continuousWithinAt (s:=Iio v)) (by
        filter_upwards [self_mem_nhdsWithin (s:=Iio v) (a:=v)] with x hx
        exact left x hx)
  · exact le_of_tendsto_of_tendsto (continuous.continuousWithinAt (s:=Ioi v))
      (show Tendsto id (𝓝[>] v) (𝓝 v) from nhdsWithin_le_nhds) (by
        filter_upwards [self_mem_nhdsWithin (s:=Ioi v) (a:=v)] with x hx
        exact right x hx)

theorem c30rTod6_the_actual_smoothed_positive_meridian_limit_and_the_original_final_section_give_one_and_the_same_event_even_when_the_original_angle_rotates
    {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
    [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
    {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
    (N:RestActualOriginalPhysicalEndReceipt H τ){E:ℕ→Type*}[∀n,TopologicalSpace (E n)]
    (A:∀n,OpenPartialHomeomorph (C30RBase H) (E n))(u:∀n,E n→ᵇℝ)(w:C30RBase H→ℝ)
    (q:ℝ→C30RBase H)(k:ℕ→ℝ)(t σ:ℝ)(sign:σ^2=1)
    (qc:Continuous q)(ws:Continuous w)
    (pages:∀ᶠ n in atTop,(∀v,q v∈(A n).source) ∧ ∀v,σ*v=u n (A n (q v)) ↔ v=k n)
    (actual:∀p,Tendsto (fun n=>u n (A n p)) atTop (𝓝 (w p)))
    (tc:Tendsto k atTop (𝓝 t)):
    σ*t=w (q t) ∧ (N.product (σ*t,q t)).val=(N.product (w (q t),q t)).val:=by
  have sq:σ*σ=1:=by simpa only [pow_two] using sign
  let f:=fun n v=>σ*u n (A n (q v))
  have pp:∀ᶠ n in atTop,Continuous (f n) ∧ (∃C:ℝ,∀v,|f n v|≤C) ∧ ∀v,v=f n v→v=k n:=by
    filter_upwards [pages] with n pn
    have aq:Continuous (fun v=>A n (q v)):=continuous_iff_continuousAt.mpr
      (fun v=>((A n).continuousAt (pn.1 v)).comp qc.continuousAt)
    refine ⟨continuous_const.mul ((u n).continuous.comp aq),⟨|σ| * ‖u n‖,?_⟩,?_⟩
    · intro v;change |σ*u n (A n (q v))|≤_
      rw [abs_mul];exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using (u n).norm_coe_le_norm (A n (q v))) (abs_nonneg _)
    · intro v id
      apply (pn.2 v).mp
      calc σ*v=σ*(σ*u n (A n (q v))):=congrArg (fun a:ℝ=>σ*a) id
           _=_:=by rw [←mul_assoc,sq,one_mul]
  have root:=c30rTod6_every_convergent_simple_material_clock_crossing_is_a_true_crossing_of_the_same_uncut_original_pointwise_section f (fun v=>σ*w (q v)) k t pp
    (fun v=>(actual (q v)).const_mul σ) tc (continuousAt_const.mul (ws.comp qc).continuousAt)
  have eq:σ*t=w (q t):=by
    calc σ*t=σ*(σ*w (q t)):=congrArg (fun a:ℝ=>σ*a) root
         _=_:=by rw [←mul_assoc,sq,one_mul]
  exact ⟨eq,by rw [eq]⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_every_convergent_simple_material_clock_crossing_is_a_true_crossing_of_the_same_uncut_original_pointwise_section
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_actual_smoothed_positive_meridian_limit_and_the_original_final_section_give_one_and_the_same_event_even_when_the_original_angle_rotates
