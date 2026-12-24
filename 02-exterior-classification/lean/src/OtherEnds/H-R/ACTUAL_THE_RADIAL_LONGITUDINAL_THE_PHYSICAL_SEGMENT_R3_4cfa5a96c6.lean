import TOD6_HORIZON_GENERATOR_ACTUAL_FIXED_SCREEN_RAY_LONGITUDINAL_R2
open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

theorem other_end_actual_covariant_derivative_field_on_the_original_C2_sheet_is_differentiable
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (G:Cov2) (j K:E→SpaceTimeModel) (x A:E)
    (hG:MetricConnectionAt G (j x)) (hj:ContDiffAt ℝ (1+1) j x) (hK:ContDiffAt ℝ (1+1) K x) :
    DifferentiableAt ℝ (fun y:E => normCutPullNabla G j K y A) x := by
  have dJ : DifferentiableAt ℝ (fderiv ℝ j) x := (hj.fderiv_right (m:=1) (by simp)).differentiableAt (by decide)
  have dK : DifferentiableAt ℝ (fderiv ℝ K) x := (hK.fderiv_right (m:=1) (by simp)).differentiableAt (by decide)
  have dΓ₀ : DifferentiableAt ℝ (chartGamma G) (j x) := hG.Γ
  have dΓ : DifferentiableAt ℝ (fun y:E => chartGamma G (j y)) x := by
    change DifferentiableAt ℝ ((chartGamma G) ∘ j) x
    have hΓ' : HasFDerivAt (chartGamma G) (fderiv ℝ (chartGamma G) (j x)) (j x) := dΓ₀.hasFDerivAt
    have hj' : HasFDerivAt j (fderiv ℝ j x) x := (hj.differentiableAt (by norm_num)).hasFDerivAt
    have hcomp : HasFDerivAt ((chartGamma G) ∘ j) ((fderiv ℝ (chartGamma G) (j x)).comp (fderiv ℝ j x)) x :=
      hΓ'.comp (f:=j) (g:=chartGamma G) x hj'
    exact hcomp.differentiableAt
  exact (dK.clm_apply (differentiableAt_const A)).add
    ((dΓ.clm_apply (dJ.clm_apply (differentiableAt_const A))).clm_apply (hK.differentiableAt (by decide)))

/-- The commutator differentiates the radial-transport law *only in
s*. Thus equality for nearby clocks at this fixed r suffices, including
the end of a closed collection of actual unit flights. -/
theorem other_end_actual_radial_clock_covariant_commutator_on_the_native_closed_strip
    (G:Cov2) (j K:ℝ×ℝ→SpaceTimeModel) (s r:ℝ)
    (hG:∀ᶠ w in 𝓝 (j (s,r)),MetricConnectionAt G w)
    (hj:ContDiffAt ℝ (1+1) j (s,r)) (hK:ContDiffAt ℝ (1+1) K (s,r))
    (hClock:∀ᶠ u:ℝ in 𝓝 s,normCutPullNabla G j K (u,r) (0,1)=0)
    (hR:chartR G (j (s,r)) (fderiv ℝ j (s,r) (0,1)) (fderiv ℝ j (s,r) (1,0)) (K (s,r))=0) :
    normCutPullNabla G j (fun y => normCutPullNabla G j K y (1,0)) (s,r) (0,1)=0 := by
  let W:=fun y:ℝ×ℝ => normCutPullNabla G j K y (0,1)
  have dW := other_end_actual_covariant_derivative_field_on_the_original_C2_sheet_is_differentiable
    G j K (s,r) (0,1) hG.self_of_nhds hj hK
  have hE : HasDerivAt (fun u:ℝ => (u,r)) ((1,0):ℝ×ℝ) s :=
    (hasDerivAt_id' s).prodMk (hasDerivAt_const s r)
  have hD : HasDerivAt (fun u:ℝ => W (u,r)) (fderiv ℝ W (s,r) (1,0)) s :=
    by
      change HasDerivAt (W ∘ (fun u:ℝ => (u,r))) _ s
      exact (dW.hasFDerivAt).comp_hasDerivAt s hE
  have hZ : HasDerivAt (fun u:ℝ => W (u,r)) 0 s :=
    (hasDerivAt_const s (0:SpaceTimeModel)).congr_of_eventuallyEq hClock
  have h₀ : W (s,r)=0 := hClock.self_of_nhds
  have hDZ : normCutPullNabla G j W (s,r) (1,0)=0 := by
    rw [normCutPullNabla,hD.unique hZ,h₀,map_zero,add_zero]
  have hComm := norm_cut_actual_ambient_curvature_pullback G j K (s,r) (0,1) (1,0) hG.self_of_nhds hj hK
  rw [←horizon_generator_chartR_eq_normCurvature hG.self_of_nhds hG,hR,hDZ,sub_zero] at hComm
  exact hComm

end
end EMClassification
#print axioms EMClassification.other_end_actual_covariant_derivative_field_on_the_original_C2_sheet_is_differentiable
#print axioms EMClassification.other_end_actual_radial_clock_covariant_commutator_on_the_native_closed_strip
