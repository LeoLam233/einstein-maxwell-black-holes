import C30RTod5EveryTrueOriginalLateBarrierPointIsInItsOwnPureCapClosedActiveBandOrUnmodifiedCollarUsingTheSameSignedCharts
import C30RTod5TheSameTrueRadialCutoffsReadAllPhysicalAnnuliAndBothSignedCopies

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

/-- In the real outer end the overlap is between the two actual
physical Cartesian radii ε and 2ε. Its soft radial cap uses exactly
the same signed gap and weights as the actual double. -/
theorem c30rTod5_the_true_outer_regions_and_their_cutoff_weight_use_the_same_literal_harmonic_radius
    (r ε g d:ℝ)(ep:0<ε)(gp:0<g)(small:2*g*ε<1)
    (owned:r≤3*ε)(gap:d=min 1 (g*(3*ε-r))):
    (d<g*ε↔2*ε<r) ∧ (d∈Icc (g*ε) (2*g*ε)↔r∈Icc ε (2*ε)) ∧
      (2*g*ε<d↔r<ε) ∧
      c30rTod5ActualRadialFillCutoff (g*ε) (2*g*ε) d=Real.smoothTransition ((r-ε)/ε):=by
  have id:g*ε<2*g*ε:=by nlinarith only [mul_pos gp ep]
  have K(a:ℝ)(a₀:a<1):a≤d↔a≤g*(3*ε-r):=by
    rw [gap,le_min_iff];exact ⟨And.right,fun h=>⟨a₀.le,h⟩⟩
  have J(a:ℝ)(a₀:a<1):d≤a↔g*(3*ε-r)≤a:=by
    rw [gap,min_le_iff]
    exact ⟨fun h=>h.resolve_left (not_le_of_gt a₀),Or.inr⟩
  have low:g*ε≤d↔r≤2*ε:=by
    rw [K _ (id.trans small)]
    constructor
    · intro h
      have t:=le_of_mul_le_mul_left h gp
      linarith
    · intro h
      apply mul_le_mul_of_nonneg_left _ gp.le
      linarith
  have high:d≤2*g*ε↔ε≤r:=by
    rw [J _ small,show 2*g*ε=g*(2*ε) by ring]
    constructor
    · intro h
      have t:=le_of_mul_le_mul_left h gp
      linarith
    · intro h
      apply mul_le_mul_of_nonneg_left _ gp.le
      linarith
  have raw:2*g*ε<d↔r<ε:=by rw [←not_le,high,not_le]
  have cap:d<g*ε↔2*ε<r:=by rw [←not_le,low,not_le]
  refine ⟨cap,⟨fun h=>⟨high.mp h.2,low.mp h.1⟩,fun h=>⟨low.mpr h.2,high.mpr h.1⟩⟩,raw,?_⟩
  obtain ⟨_,_,one,zero⟩:=c30rTod5_actual_radial_fill_cutoff_lives_in_the_same_physical_units _ _ id
  by_cases h:r≤ε
  · have hf:2*g*ε≤d:=(K _ small).2 (by
      rw [show (2:ℝ)*g*ε=g*(2*ε) by ring]
      apply mul_le_mul_of_nonneg_left _ gp.le
      linarith)
    rw [zero _ hf]
    exact (Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) ep.le)).symm
  by_cases h₂:2*ε≤r
  · have hf:d≤g*ε:=(J _ (id.trans small)).2 (by
      apply mul_le_mul_of_nonneg_left _ gp.le
      linarith)
    rw [one _ hf]
    have u:1≤(r-ε)/ε:=(le_div_iff₀ ep).mpr (by linarith)
    exact (Real.smoothTransition.one_of_one_le u).symm
  have dl:d≤2*g*ε:=high.mpr (le_of_not_ge h)
  have nz:d<1:=dl.trans_lt small
  have dr:d=g*(3*ε-r):=gap.trans (min_eq_right (by
    by_contra! L
    rw [gap,min_eq_left L.le] at nz
    exact lt_irrefl _ nz))
  rw [dr]
  unfold c30rTod5ActualRadialFillCutoff
  congr 1
  field_simp [gp.ne',ep.ne'] <;> ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_outer_regions_and_their_cutoff_weight_use_the_same_literal_harmonic_radius
