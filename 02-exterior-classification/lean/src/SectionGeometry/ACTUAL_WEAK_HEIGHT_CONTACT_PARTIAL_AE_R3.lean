import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Topology.Perfect

/-! On the contact set of the original weak visible height and an
endpoint, the derivatives along physical lines are those of the
endpoint almost everywhere. The estimate counts neither the
number of switches nor the measure of the contact set. -/
namespace EMClassification.Tod4
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

theorem actualS1_real_line_difference_derivative_vanishes_ae_on_contact
    (f g : ℝ→ℝ) (F : Continuous f) (G : Continuous g) :
    ∀ᵐ t ∂(volume : Measure ℝ),f t=g t→deriv (fun y=>f y-g y) t=0 := by
  let C := {t : ℝ | f t=g t}
  have closed : IsClosed C := isClosed_eq F G
  obtain ⟨V,D,Vc,Dp,E⟩ := exists_countable_union_perfect_of_isClosed closed
  have nV : ∀ᵐ t ∂(volume : Measure ℝ),t∉V := ae_iff.mpr (by
    simpa only [not_not,Set.ofPred_mem_eq] using Vc.measure_zero (volume : Measure ℝ))
  filter_upwards [nV] with t Vt T
  have H : t∈D := by
    have Q : t∈V∪D := E ▸ (show t∈C from T)
    exact Q.resolve_left Vt
  have often : ∃ᶠ y in 𝓝[≠] t,(fun z=>f z-g z) y=0 :=
    (accPt_iff_frequently_nhdsNE.mp (Dp.2 t H)).mono (fun y Y=>by
      have Q : y∈C := E.symm ▸ mem_union_right V Y
      exact sub_eq_zero.mpr Q)
  exact deriv_zero_of_frequently_const often

theorem actualS1_real_line_same_weak_partial_on_endpoint_contact
    (f g : ℝ→ℝ) {Lf Lg : NNReal} (F : LipschitzWith Lf f) (G : LipschitzWith Lg g) :
    ∀ᵐ t ∂(volume : Measure ℝ),f t=g t→deriv f t=deriv g t := by
  have R := actualS1_real_line_difference_derivative_vanishes_ae_on_contact f g
    F.continuous G.continuous
  have Df : ∀ᵐ t ∂(volume : Measure ℝ),DifferentiableAt ℝ f t :=
    F.ae_differentiableAt_of_real
  have Dg : ∀ᵐ t ∂(volume : Measure ℝ),DifferentiableAt ℝ g t :=
    G.ae_differentiableAt_of_real
  filter_upwards [R,Df,Dg] with t T U V E
  exact sub_eq_zero.mp (((U.hasDerivAt.sub V.hasDerivAt).deriv).symm.trans (T E))

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualS1_real_line_difference_derivative_vanishes_ae_on_contact
#print axioms EMClassification.Tod4.actualS1_real_line_same_weak_partial_on_endpoint_contact
