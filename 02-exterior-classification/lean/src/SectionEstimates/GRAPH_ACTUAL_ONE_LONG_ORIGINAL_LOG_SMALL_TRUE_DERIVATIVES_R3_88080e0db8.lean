import TOD4_STATIONARY_END_TIME_ACTUAL_SLOW_OFFSETS_R3
import Mathlib.Analysis.Calculus.ContDiff.Deriv

open Set Filter Function Topology
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

set_option maxHeartbeats 12000000 in
/-- Both concrete C30R offsets inhabit the same actual log-radius
transition and take the specified inner and outer values on true
intervals. The uniform derivative estimate is independent of
the later choice of the compact core clock. -/
theorem actualGraph_the_original_log_radius_admits_both_explicit_end_offsets_on_one_finite_long_transition
    (x B δ : ℝ) (Bp : 0<B) (δp : 0<δ) :
    ∃ L>0,∃ a b : ℝ→ℝ,
      a=actualStationaryEndTimeOffset x L (-B-2) 0 ∧
      b=actualStationaryEndTimeOffset x L (B+2) (-2) ∧
      ContDiff ℝ ∞ a∧ContDiff ℝ ∞ b ∧
      (∀ y≤x,a y= -B-2∧b y=B+2) ∧
      (∀ y≥x+L,a y=0∧b y= -2) ∧
      ∀ y,|deriv a y|<δ∧|deriv b y|<δ := by
  have DS : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have dc : Continuous (fun y=>|deriv Real.smoothTransition y|) :=
    (DS.continuous_deriv (by simp)).abs
  obtain ⟨q,_,top⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0:ℝ) 1).Nonempty from ⟨0,le_rfl,zero_le_one⟩) dc.continuousOn
  let D := max 1 |deriv Real.smoothTransition q|
  have D0 : 0<D := zero_lt_one.trans_le (le_max_left (1:ℝ) _)
  have Ld (y : ℝ) : |deriv Real.smoothTransition y|≤D := by
    by_cases Y : y∈Icc (0:ℝ) 1
    · exact (top Y).trans (le_max_right (1:ℝ) _)
    · by_cases y0 : y<0
      · have Q : ∀ᶠ z in 𝓝 y,z<0 := Iio_mem_nhds y0
        have E : (Real.smoothTransition : ℝ→ℝ)=ᶠ[𝓝 y] (fun _=>0) :=
          Q.mono (fun _ z=>Real.smoothTransition.zero_of_nonpos (le_of_lt z))
        have S : deriv Real.smoothTransition y=0 :=
          ((hasDerivAt_const y (0:ℝ)).congr_of_eventuallyEq E).deriv
        rw [S,abs_zero]
        exact D0.le
      · have Y' : 1<y := lt_of_not_ge (fun Q=>Y ⟨le_of_not_gt y0,Q⟩)
        have Q : ∀ᶠ z in 𝓝 y,1<z := Ioi_mem_nhds Y'
        have E : (Real.smoothTransition : ℝ→ℝ)=ᶠ[𝓝 y] (fun _=>1) :=
          Q.mono (fun _ z=>Real.smoothTransition.one_of_one_le (le_of_lt z))
        have S : deriv Real.smoothTransition y=0 :=
          ((hasDerivAt_const y (1:ℝ)).congr_of_eventuallyEq E).deriv
        rw [S,abs_zero]
        exact D0.le
  let L := 1+(B+4)*D/δ
  have E0 : 0<B+4 := by linarith only [Bp]
  have L0 : 0<L := by dsimp only [L];positivity
  have Lv : (B+4)*D/L<δ := by
    apply (div_lt_iff₀ L0).mpr
    have Eq : δ*L=δ+(B+4)*D := by
      dsimp only [L]
      field_simp [δp.ne']
    rw [Eq]
    linarith only [δp]
  let a := actualStationaryEndTimeOffset x L (-B-2) 0
  let b := actualStationaryEndTimeOffset x L (B+2) (-2)
  have ap := actualStationary_end_time_offset_matches x L (-B-2) 0 L0
  have bp := actualStationary_end_time_offset_matches x L (B+2) (-2) L0
  refine ⟨L,L0,a,b,rfl,rfl,actualStationary_end_time_offset_smooth _ _ _ _,
    actualStationary_end_time_offset_smooth _ _ _ _,fun y Y=>⟨ap.1 y Y,bp.1 y Y⟩,
    fun y Y=>⟨ap.2 y Y,bp.2 y Y⟩,?_⟩
  have small (v₀ v₁ y : ℝ) (V : |v₁-v₀|≤B+4) :
      |deriv (actualStationaryEndTimeOffset x L v₀ v₁) y|<δ := by
    rw [(actualStationary_end_time_offset_derivative x L v₀ v₁ y L0).deriv,abs_mul,abs_div,abs_of_pos L0]
    calc
      _ = |v₁-v₀| * |deriv Real.smoothTransition ((y-x)/L)| / L := by ring
      _≤(B+4)*D/L := div_le_div_of_nonneg_right
        (mul_le_mul V (Ld _) (abs_nonneg _) E0.le) L0.le
      _<δ := Lv
  intro y
  refine ⟨small (-B-2) 0 y ?_,small (B+2) (-2) y ?_⟩
  · rw [abs_of_nonneg (by linarith only [Bp] : 0≤(0:ℝ)-(-B-2))]
    linarith only
  · rw [abs_of_nonpos (by linarith only [Bp] : (-2:ℝ)-(B+2)≤0)]
    linarith only

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualGraph_the_original_log_radius_admits_both_explicit_end_offsets_on_one_finite_long_transition
