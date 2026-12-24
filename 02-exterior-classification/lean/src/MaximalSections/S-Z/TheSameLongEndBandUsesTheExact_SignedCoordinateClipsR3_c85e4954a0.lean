import C30RTod5TheActualGeneratedCapUsesItsOwnOneDimensionalAngularPhaseForRadialTravelR3
import C30RTod5EveryPointOfTheTrueLongBandKeepsTheExactOriginalHeadDepthAndTheCorrectUnroundedPhysicalPhaseOnItsRetainedSideR2
import C30RTod5TheActualInnerAndOuterSwitchRadiiAreExactlyUnroundedOnBothPagesWithTheirTrueSignedRadialDerivativeR3

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- The chosen smooth cap phase can be used on the whole long band.
Where the actual original tensor is retained, its signed radial
coordinate may already be clipped to one. The phase itself still
uses the unrounded physical radius read in the same original end. -/
theorem c30rTod5_the_old_part_of_the_true_long_band_reads_its_literal_unrounded_phase_at_its_own_original_end_depth
    {φ:ℝ→ℝ}{p:OpenPartialHomeomorph ℝ ℝ}{b₀ b c:ℝ}
    (E:C30RTod5PhysicalLongRadialBand φ p b₀ b c)
    (K:C30RTod5OriginalCapType)(t₀ a k g ε x:ℝ)(gp:0<g)(ep:0<ε)
    (head:ℝ)(early:b₀<head)(late:head<c)(I:x∈Icc (0:ℝ) 1)
    (cut:ℝ)(keep:g*(3*ε/4)<cut)
    (exactRadius:K=.degenerate→ε=4*Real.exp (-c) ∧
      ∀s,φ s=g*(Real.exp (-s)-Real.exp (-c))) :
    let u:=E.ψ head*(1-2*x)
    let ξ:=E.factor*u
    let s:=E.extended.symm |u|
    cut≤min 1 |ξ| →
    c30rTod5TrueCapPhaseSpeed K t₀ ε g a k ξ=
      t₀*(match K with
        | .asymptoticallyFlat=>0
        | .nondegenerate=>a
        | .degenerate=>a+Real.exp (-s)*k):=by
  intro u ξ s through
  cases K with
  | asymptoticallyFlat=>rfl
  | nondegenerate=>rfl
  | degenerate=>
    obtain ⟨scale,shape⟩:=exactRadius rfl
    have s₀:=c30rTod5_the_literal_original_depth_of_each_walking_band_stays_past_its_one_fixed_head_and_retains_its_native_physical_phase
      E head early late x I
    have read:|ξ|=φ s:=s₀.2.2.2.2.2.2.2
    have low : g*(3*ε/4) < |ξ| :=keep.trans_le (through.trans (min_le_right _ _))
    have zu : 3*ε/4 < |ξ|/g :=(lt_div_iff₀ gp).2 (by simpa only [mul_comm] using low)
    have deep:7*ε/16≤ε/4+|ξ|/g:=by linarith only [zu,ep]
    have r:ε/4+|ξ|/g=Real.exp (-s):=by
      rw [read,shape s,mul_div_cancel_left₀ _ gp.ne',scale]
      ring
    have R:c30rTod5PhysicalSignedEndRadius ε (ξ/g)=Real.exp (-s):=by
      change c30rTod5PhysicalRoundedEndRadius ε (ε/4+|ξ/g|)=_
      rw [abs_div,abs_of_pos gp,
        (c30rTod5_the_actual_signed_radial_band_has_a_single_smooth_positive_plateau_with_its_old_native_units ε ep).2.2.1 _ deep,r]
    simp only [c30rTod5TrueCapPhaseSpeed,R]
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_old_part_of_the_true_long_band_reads_its_literal_unrounded_phase_at_its_own_original_end_depth
