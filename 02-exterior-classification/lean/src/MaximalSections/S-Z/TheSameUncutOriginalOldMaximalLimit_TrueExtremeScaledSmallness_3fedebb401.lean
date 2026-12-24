import C30RTod5TheFixedDegenerateRatioWindowChoosesItsOwnSmoothComparisonClockWallAtTheSameUniformPhysicalConeApertureR5

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- A true inner height estimate of the same compact old solutions
passes to their actual global old limit, without requiring any
unproved derivative or picking a second inner angle. -/
theorem c30rTod5_the_same_uncut_original_old_limit_keeps_each_original_inner_end_power_height
    {Q Y:Type*}[TopologicalSpace Q][TopologicalSpace Y]
    (e:OpenPartialHomeomorph Q (ℝ×Y))(κ s₀ B:ℝ)
    (K:ℕ→Set Q)(f:ℕ→Q→ℝ)(k:ℕ→ℕ)(u:Q→ℝ)(km:StrictMono k)
    (inK:∀q:Q,∀ᶠ n in atTop,q∈K n)
    (lim:∀q:Q,Tendsto (fun n=>f (k n) q) atTop (𝓝 (u q)))
    (height:∀ᶠ n in atTop,∀q∈K n,q∈e.source→s₀≤(e q).1→
      |f n q|≤(if κ=0 then B+17*(Real.exp (-(e q).1))^(-(1/2:ℝ))
         else B+5*(Real.exp (-s₀))^(1/2:ℝ))):
    ∀q∈e.source,s₀≤(e q).1→
      |u q|≤(if κ=0 then B+17*(Real.exp (-(e q).1))^(-(1/2:ℝ))
         else B+5*(Real.exp (-s₀))^(1/2:ℝ)):=by
  intro q qs qd
  have late:=km.tendsto_atTop.eventually (height.and (inK q))
  exact le_of_tendsto (lim q).abs (late.mono (fun n h=>h.1 q h.2 qs qd))

/-- In the actual logarithmic labels, the old extreme limit's
pointwise square-root envelope gives small scale-adjusted height
on the whole genuine positive ratio slab, for all original angles
and for every sufficiently small physical scale. -/
theorem c30rTod5_the_same_global_old_extreme_limit_has_uniformly_small_native_height_at_every_physical_ratio_on_its_whole_original_angular_body
    {Q Y:Type*}[TopologicalSpace Q][TopologicalSpace Y]
    (e:OpenPartialHomeomorph Q (ℝ×Y))(b s₀ B:ℝ)
    (tar:e.target=Ioi b×ˢ(univ:Set Y))(u:Q→ℝ)
    (height:∀q∈e.source,s₀≤(e q).1→
      |u q|≤B+17*(Real.exp (-(e q).1))^(-(1/2:ℝ))):
    ∀δ>0,∃ε₀>0,∀ε∈Ioo (0:ℝ) ε₀,∀x∈Icc (1/4:ℝ) 4,∀y:Y,
      let q:=e.symm (-Real.log (ε*x),y)
      q∈e.source ∧ (e q).1= -Real.log (ε*x) ∧
      |ε*u q|≤δ/2:=by
  intro δ δp
  obtain ⟨η,ηp,scale⟩:=c30rTod5_the_actual_extreme_square_root_height_bound_is_small_on_the_whole_true_buffered_scaled_ratio_window B δ δp
  let ε₀:=min η (Real.exp (-max b s₀)/4)
  have ep:0<ε₀:=lt_min ηp (by positivity)
  refine ⟨ε₀,ep,?_⟩
  intro ε εr x xr y q
  have xp:0<x:=(by norm_num:0<(1/4:ℝ)).trans_le xr.1
  have r:0<ε*x:=mul_pos εr.1 xp
  have small:ε*x<Real.exp (-max b s₀):=by
    have hc:ε<Real.exp (-max b s₀)/4:=εr.2.trans_le (min_le_right _ _)
    linarith only [mul_le_mul_of_nonneg_left xr.2 εr.1.le,hc]
  have dep:max b s₀< -Real.log (ε*x):=by
    have q:=Real.log_lt_log r small
    rw [Real.log_exp] at q
    linarith only [q]
  have tgt:(-Real.log (ε*x),y)∈e.target:=by
    rw [tar]
    exact ⟨(le_max_left _ _).trans_lt dep,mem_univ _⟩
  have qs:q∈e.source:=e.map_target tgt
  have qd:(e q).1= -Real.log (ε*x):=congrArg Prod.fst (e.right_inv tgt)
  have H:=height q qs (qd.symm ▸ (le_max_right _ _).trans dep.le)
  rw [qd,neg_neg,Real.exp_log r] at H
  exact ⟨qs,qd,scale ε ⟨εr.1,εr.2.trans_le (min_le_left _ _)⟩ x xr _ H⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_uncut_original_old_limit_keeps_each_original_inner_end_power_height
#print axioms EMClassification.Tod4.c30rTod5_the_same_global_old_extreme_limit_has_uniformly_small_native_height_at_every_physical_ratio_on_its_whole_original_angular_body
