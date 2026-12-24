import C30RTod6AnActualPositiveHalfMaximalGraphAtEitherPhysicalEndpointAndInEitherOriginalNullRulerPaysItsOwnSignedBoundaryPressureAndWeakEquationWithoutAnySuppliedSeamNormalForm

namespace EMClassification.Tod4
open Set Function TopologicalSpace C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel

/-- Fixing the real lifted parameter of the genuine physical metric
does not change its open spacetime domain or any of its written slots.
This small typed use keeps the signed room/regular writer untouched. -/
theorem c30rTod5_the_actual_closed_parameter_clock_keeps_the_same_signed_spacetime_smoothness_on_its_fixed_physical_fiber
    (G:ℝ→Cov2)(W:Set E)(b s:ℝ)(h:c30rTod6ClosedPhysicalClock b=s)
    (joint:∀i j:Ix4,ContDiffOn ℝ ∞
      (fun p:ℝ×E=>G (c30rTod6ClosedPhysicalClock p.1) p.2 i j) (Prod.snd ⁻¹' W)):
    ∀i j:Ix4,ContDiffOn ℝ ∞ (fun z=>G s z i j) W:=by
  intro i j
  let emb:E→ℝ×E:=fun x=>(b,x)
  have hc:ContDiffOn ℝ ∞ emb W:=(contDiff_const.prodMk contDiff_id).contDiffOn
  have map:MapsTo emb W (Prod.snd ⁻¹' W):=fun _ k=>k
  let f:ℝ×E→ℝ:=fun p=>G (c30rTod6ClosedPhysicalClock p.1) p.2 i j
  have hs:ContDiffOn ℝ ∞ f (Prod.snd ⁻¹' W):=joint i j
  have c:ContDiffOn ℝ ∞ (f∘emb) W:=hs.comp hc map
  change ContDiffOn ℝ ∞ (fun z => G (c30rTod6ClosedPhysicalClock b) z i j) W at c
  rw [h] at c
  exact c

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_closed_parameter_clock_keeps_the_same_signed_spacetime_smoothness_on_its_fixed_physical_fiber
