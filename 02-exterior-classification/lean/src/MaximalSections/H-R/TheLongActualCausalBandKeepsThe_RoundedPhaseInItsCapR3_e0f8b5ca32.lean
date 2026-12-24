import C30RTod5EachActualCofinalFilledDoubleRetainsItsOwnChosenOriginalCausalRimAndItsWholeSignedNativeConnectingBandsR4
import C30RTod5TheActualInnerAndOuterSwitchRadiiAreExactlyUnroundedOnBothPagesWithTheirTrueSignedRadialDerivativeR3

namespace EMClassification.Tod4
open Set Function Filter Topology
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

/-- The long causal band sometimes passes past the clipped gap value
one in the original unmodified region. Angular travel uses the real
unclipped gap there. On the actual open switch and whole cap it agrees
with the original clipping exactly, so both directions of travel
use one smooth angular phase from one real model. -/
theorem c30rTod5_the_actual_long_band_has_one_smooth_phase_which_reads_its_native_unrounded_radius_and_the_same_true_cap
    (kind:C30RTod5OriginalCapType)
    (time ε g ang k head b₀ b c h:ℝ)(ep:0<ε)(gp:0<g)(hc:head<c)
    {φ:ℝ→ℝ}{p:OpenPartialHomeomorph ℝ ℝ}
    (E:C30RTod5PhysicalLongRadialBand φ p b₀ b c)
    (shape:∀z,φ z=g*c30rTod5PhysicalDepthGap false c z)
    (gg:g=(c30rTod5PhysicalDepthGap false c head)⁻¹)
    (en:ε=c30rTod5OriginalRatioScale false c) :
    let a(t:ℝ):ℝ:=E.ψ h*(1-2*t)
    let u(t:ℝ):ℝ:=E.factor*a t
    let d(t:ℝ):ℝ:=(if 0≤a t then 1 else -1)*min 1 (E.factor*|a t|)
    let m(t:ℝ):ℝ:=c30rTod5TrueCapPhaseSpeed kind time ε g ang k (u t)
    ContDiff ℝ ∞ m ∧
    (∀t,|d t|<1→u t=d t ∧ m t=c30rTod5TrueCapPhaseSpeed kind time ε g ang k (d t)) ∧
    (∀t,0 < |a t|→|a t|<1→
      let old:=E.extended.symm (|a t|)
      |u t|=φ old ∧ (ε/4+|u t|/g)=c30rTod5PhysicalDepthRadius false old ∧
      (g*(ε/4) ≤ |u t|→m t=time*(match kind with
          | .asymptoticallyFlat=>0
          | .nondegenerate=>ang
          | .degenerate=>ang+c30rTod5PhysicalDepthRadius false old*k))) :=by
  intro a u d m
  have us:ContDiff ℝ ∞ u:=contDiff_const.mul
    (contDiff_const.mul (contDiff_const.sub (contDiff_const.mul contDiff_id)))
  have ms:ContDiff ℝ ∞ m:=
    ((c30rTod5_true_cap_phase_speed_is_smooth_and_unchanged_by_exchange_of_the_actual_copies
      kind time ε g ang k ep).1.comp us)
  have ab(t:ℝ):|u t|=E.factor*|a t|:=by
    change |E.factor*a t|=_
    rw [abs_mul,abs_of_pos E.positiveFactor]
  have dabs(t:ℝ):|d t|=min 1 (E.factor*|a t|):=by
    have z:0≤min 1 (E.factor*|a t|):=le_min zero_le_one (mul_nonneg E.positiveFactor.le (abs_nonneg _))
    dsimp only [d]
    rw [abs_mul,abs_of_nonneg z]
    split <;> norm_num
  refine ⟨ms,?_,?_⟩
  · intro t ht
    have hlt:E.factor*|a t|<1:=by
      by_contra! h
      rw [dabs t,min_eq_left h] at ht
      exact lt_irrefl _ ht
    have eq:u t=d t:=by
      dsimp only [d,u]
      rw [min_eq_right hlt.le]
      by_cases h:0≤a t
      · rw [if_pos h,abs_of_nonneg h,one_mul]
      · have aN:=lt_of_not_ge h
        rw [if_neg h,abs_of_neg aN]
        ring
    exact ⟨eq,congrArg (c30rTod5TrueCapPhaseSpeed kind time ε g ang k) eq⟩
  · intro t ap at₁ old
    have r:=E.read (|a t|) ⟨ap.le,at₁⟩
    have x:old<c:=r.2.2.2.mpr ap
    have ex:|u t|=φ old:=by rw [ab t,E.ratio old,r.2.2.1]
    have rread:ε/4+|u t|/g=c30rTod5PhysicalDepthRadius false old:=by
      rw [en,gg]
      exact c30rTod5_the_signed_gap_of_the_same_original_log_point_reads_its_exact_physical_radius false head c old x hc (u t)
        (by rw [ex,shape,gg])
    refine ⟨ex,rread,?_⟩
    intro lo
    have low:ε/4 ≤ |u t|/g:=(le_div_iff₀ gp).2 (by simpa only [mul_comm] using lo)
    have realRadius:c30rTod5PhysicalSignedEndRadius ε (u t/g)=c30rTod5PhysicalDepthRadius false old:=by
      unfold c30rTod5PhysicalSignedEndRadius
      rw [abs_div,abs_of_pos gp]
      refine ((c30rTod5_the_actual_signed_radial_band_has_a_single_smooth_positive_plateau_with_its_old_native_units ε ep).2.2.1 _ ?_).trans rread
      linarith only [low,ep]
    unfold m c30rTod5TrueCapPhaseSpeed
    rw [realRadius] <;> rfl

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_long_band_has_one_smooth_phase_which_reads_its_native_unrounded_radius_and_the_same_true_cap
