import C30RTod5TheOriginalLogCutDepthsGiveTheExactThreePhysicalRatioBandsAndOneFixedRetainedCausalCoreR2
import C30RTod5TheActualThreeInstalledCapMetricsHaveTheSameLeadingNormalizedTimeRadiusAndScreenColumnsUsedForTheirPhysicalSwitchesR2

namespace EMClassification.Tod4
open Set Filter Function Topology
open Tod3.StationaryRicci Tod3.RestHarmonic
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

def c30rTod5NativeSignedAffineRadius (outer:Bool)(ε g u:ℝ):ℝ :=
  if outer then 3*ε-|u|/g else ε/4+|u|/g

def c30rTod5NativeSignedRoundedRadius (outer:Bool)(ε g u:ℝ):ℝ :=
  if outer then c30rTod5TrueOuterRadius ε (3*ε-|u|/g)
  else c30rTod5PhysicalSignedEndRadius ε (u/g)

/-- On the exact ADM and inner transition ratios, not just on an
abstract more distant end, the cap coefficient radius is still the
old physical radius. Its derivative has the correct orientation on
both pages and the exact nonzero inverse gap. -/
theorem c30rTod5_the_true_physical_switch_on_either_page_reads_the_unrounded_native_radius_and_its_actual_signed_derivative
    (outer:Bool)(ε g u:ℝ)(ep:0<ε)(gp:0<g)
    (lo:g*(if outer then ε else ε/4)≤|u|)
    (hi:|u|≤g*(if outer then 2*ε else 3*ε/4)) :
    let r:=c30rTod5NativeSignedAffineRadius outer ε g
    let b:=c30rTod5NativeSignedRoundedRadius outer ε g
    let sgn:ℝ:=if u<0 then -1 else 1
    let dr:ℝ:=(if outer then -sgn else sgn)/g
    (if outer then ε else ε/2)≤r u ∧ r u≤(if outer then 2*ε else ε) ∧
    dr≠0 ∧ b =ᶠ[𝓝 u] r ∧ b u=r u ∧ HasDerivAt r dr u ∧ HasDerivAt b dr u :=by
  intro r b sgn dr
  have ne:u≠0:=by
    intro h
    rw [h,abs_zero] at lo
    have H:0<(if outer then ε else ε/4):=by cases outer <;> simp [ep] <;> positivity
    exact (mul_pos gp H).not_ge lo
  have sx:HasDerivAt (fun z:ℝ=>|z|) sgn u:=by
    rcases lt_or_gt_of_ne ne with neg|pos
    · have Eq:(fun z:ℝ=>|z|)=ᶠ[𝓝 u] (fun z=>-z):=Filter.Eventually.mono (Iio_mem_nhds neg) (fun z h=>abs_of_neg h)
      have d:=((hasDerivAt_id u).neg).congr_of_eventuallyEq Eq
      simpa only [sgn,if_pos neg,id_eq] using d
    · have Eq:(fun z:ℝ=>|z|)=ᶠ[𝓝 u] id:=Filter.Eventually.mono (Ioi_mem_nhds pos) (fun z h=>abs_of_pos h)
      have d:=(hasDerivAt_id u).congr_of_eventuallyEq Eq
      simpa only [sgn,if_neg pos.not_gt,id_eq] using d
  have s0:sgn≠0:=by
    unfold sgn
    split <;> norm_num
  have d0:dr≠0:=by
    unfold dr
    cases outer <;> simp only [Bool.false_eq_true,if_false,if_true,ne_eq,div_eq_zero_iff,
      neg_eq_zero,not_or] <;> exact ⟨s0,gp.ne'⟩
  have I:(if outer then ε else ε/2)≤r u ∧ r u≤(if outer then 2*ε else ε):=by
    have a:(if outer then ε else ε/4)≤|u|/g:=(le_div_iff₀ gp).2 (by rwa [mul_comm])
    have d:|u|/g≤(if outer then 2*ε else 3*ε/4):=(div_le_iff₀ gp).2 (by rwa [mul_comm])
    cases outer <;> simp only [r,c30rTod5NativeSignedAffineRadius,Bool.false_eq_true,if_false,if_true] at * <;> constructor <;> linarith only [a,d]
  have dR:HasDerivAt r dr u:=by
    have H:HasDerivAt (fun z:ℝ=>|z|/g) (sgn/g) u:=sx.div_const g
    cases outer
    · change HasDerivAt (fun z:ℝ=>ε/4+|z|/g) (sgn/g) u
      have Z:HasDerivAt (fun _:ℝ=>ε/4) (0:ℝ) u:=hasDerivAt_const u _
      have out:HasDerivAt (fun z:ℝ=>ε/4+|z|/g) (0+sgn/g) u:=Z.add H
      simpa only [zero_add] using out
    · change HasDerivAt (fun z:ℝ=>3*ε-|z|/g) ((-sgn)/g) u
      have Z:HasDerivAt (fun _:ℝ=>3*ε) (0:ℝ) u:=hasDerivAt_const u _
      have out:HasDerivAt (fun z:ℝ=>3*ε-|z|/g) (0-sgn/g) u:=Z.sub H
      simpa only [zero_sub,neg_div] using out
  have eq:b=ᶠ[𝓝 u] r:=by
    cases outer
    · have p:7*ε/16<r u:=by
        have h:ε/2≤r u:=I.1
        linarith only [ep,h]
      have h:=dR.continuousAt.tendsto.eventually (Ioi_mem_nhds p)
      filter_upwards [h] with v V
      change c30rTod5PhysicalRoundedEndRadius ε (ε/4+|v/g|)=r v
      rw [abs_div,abs_of_pos gp]
      change c30rTod5PhysicalRoundedEndRadius ε (r v)=r v
      exact (c30rTod5_the_actual_signed_radial_band_has_a_single_smooth_positive_plateau_with_its_old_native_units ε ep).2.2.1 _ V.le
    · have p:r u<9*ε/4:=by
        have h:r u≤2*ε:=I.2
        linarith only [ep,h]
      have h:=dR.continuousAt.tendsto.eventually (Iio_mem_nhds p)
      filter_upwards [h] with v V
      change c30rTod5TrueOuterRadius ε (r v)=r v
      exact (c30rTod5_actual_harmonic_outer_radius_has_its_exact_native_and_terminal_regions ε ep).2.2.1 _ V.le
  exact ⟨I.1,I.2,d0,eq,eq.self_of_nhds,dR,dR.congr_of_eventuallyEq eq⟩

/-- Relate the *actual* signed coordinate of a true original logarithmic
point to the coefficient radius, before imposing the switch range. The
parent disk scale and sign are unchanged, so the computed derivative
is the derivative of that original radius on the positive old side. -/
theorem c30rTod5_the_signed_gap_of_the_same_original_log_point_reads_its_exact_physical_radius
    (outer:Bool)(head cut x:ℝ)(xc:x<cut)(hc:head<cut):
    let g:=(c30rTod5PhysicalDepthGap outer cut head)⁻¹
    let ε:=c30rTod5OriginalRatioScale outer cut
    ∀u:ℝ,|u|=g*c30rTod5PhysicalDepthGap outer cut x→
      c30rTod5NativeSignedAffineRadius outer ε g u=c30rTod5PhysicalDepthRadius outer x:=by
  intro g ε u hu
  cases outer
  · have gap:0<Real.exp (-head)-Real.exp (-cut):=
      sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith only [hc]))
    have gp:g≠0:=inv_ne_zero gap.ne'
    change ε/4+|u|/g=Real.exp (-x)
    rw [hu]
    change (4*Real.exp (-cut))/4+(g*(Real.exp (-x)-Real.exp (-cut)))/g=_
    rw [mul_div_cancel_left₀ _ gp]
    ring
  · have gap:0<Real.exp cut-Real.exp head:=sub_pos.mpr (Real.exp_lt_exp.mpr hc)
    have gp:g≠0:=inv_ne_zero gap.ne'
    change 3*ε-|u|/g=Real.exp x
    rw [hu]
    change 3*(Real.exp cut/3)-(g*(Real.exp cut-Real.exp x))/g=_
    rw [mul_div_cancel_left₀ _ gp]
    ring
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_physical_switch_on_either_page_reads_the_unrounded_native_radius_and_its_actual_signed_derivative
#print axioms EMClassification.Tod4.c30rTod5_the_signed_gap_of_the_same_original_log_point_reads_its_exact_physical_radius
