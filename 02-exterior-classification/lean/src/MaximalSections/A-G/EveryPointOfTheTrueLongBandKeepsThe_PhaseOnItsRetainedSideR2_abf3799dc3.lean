import C30RTod5TheLongActualCausalBandKeepsTheUnclippedPhysicalPhaseOnItsOriginalPagesAndTheIdenticalRoundedPhaseInItsCapR3
import C30RTod5TheSameActualLongSignedBandAssemblesItsRealPhysicalOldSwitchAndCapDirectionsWithOnePhaseR4

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

/-- Once the true early head is fixed, the whole long band's literal
original log is beyond that head, even in the unmodified pages where
the terminal gap was clipped. On the old nonzero portion the exact
corotating speed therefore uses that old physical radius. -/
theorem c30rTod5_the_literal_original_depth_of_each_walking_band_stays_past_its_one_fixed_head_and_retains_its_native_physical_phase
    {φ:ℝ→ℝ}{p:OpenPartialHomeomorph ℝ ℝ}{b₀ b c:ℝ}
    (E:C30RTod5PhysicalLongRadialBand φ p b₀ b c)
    (h:ℝ)(early:b₀<h)(late:h<c)(t:ℝ)(tI:t∈Icc (0:ℝ) 1):
    let u:=E.ψ h*(1-2*t)
    let ξ:=E.factor*u
    let s:=E.extended.symm |u|
    0<E.ψ h ∧ E.ψ h<1 ∧ |u|≤E.ψ h ∧ |u|<1 ∧ h≤s ∧ s≤c ∧
      (s<c↔t≠1/2) ∧ |ξ|=φ s:=by
  intro u ξ s
  have pos:0<E.ψ h:=by rw [←E.right];exact E.antitone late
  have early1:E.ψ h<1:=by rw [←E.left];exact E.antitone early
  have H:|1-2*t|≤(1:ℝ):=abs_le.mpr ⟨by linarith only [tI.2],by linarith only [tI.1]⟩
  have U:|u|≤E.ψ h:=by
    change |E.ψ h*(1-2*t)|≤_
    rw [abs_mul,abs_of_pos pos]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left H pos.le
  have w:|u|<1:=U.trans_lt early1
  obtain ⟨_,sr,es,st⟩:=E.read _ ⟨abs_nonneg _,w⟩
  have lower:h≤s:=by
    apply E.antitone.le_iff_ge.mp
    rwa [es]
  have eq:s<c↔t≠1/2:=by
    rw [st,abs_pos]
    change E.ψ h*(1-2*t)≠0↔t≠1/2
    constructor
    · intro U0 T
      apply U0
      rw [T,show (1:ℝ)-2*(1/2)=0 by norm_num,mul_zero]
    · intro T j
      rcases mul_eq_zero.mp j with h|h
      · exact pos.ne' h
      · exact T (by linarith only [h])
  refine ⟨pos,early1,U,w,lower,sr.2,eq,?_⟩
  change |E.factor*u|=_
  rw [E.ratio s,es,abs_mul,abs_of_pos E.positiveFactor]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_literal_original_depth_of_each_walking_band_stays_past_its_one_fixed_head_and_retains_its_native_physical_phase
