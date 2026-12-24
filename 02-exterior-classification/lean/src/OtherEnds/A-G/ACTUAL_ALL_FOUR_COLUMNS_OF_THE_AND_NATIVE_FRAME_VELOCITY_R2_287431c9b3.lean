import TOD6_HORIZON_GENERATOR_ACTUAL_AUTONOMOUS_FULL_JET_SMOOTH_R2
import Mathlib.Analysis.Calculus.FDeriv.Prod
open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
variable {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Parameters are height, both spatial displacements, and original time,
in that order. The two disks and the heights do not alter the incoming
frame; only original time transports the frame. -/
def genuineFourColumnMarkedInput (z:P) : (ℝ×((ℝ×ℝ)×ℝ)) →L[ℝ] (ℝ×((ℝ×ℝ)×P)) :=
  let h:=ContinuousLinearMap.fst ℝ ℝ ((ℝ×ℝ)×ℝ)
  let q:=ContinuousLinearMap.snd ℝ ℝ ((ℝ×ℝ)×ℝ)
  let b:=(ContinuousLinearMap.fst ℝ (ℝ×ℝ) ℝ).comp q
  let t:=(ContinuousLinearMap.snd ℝ (ℝ×ℝ) ℝ).comp q
  h.prod (b.prod (t.smulRight z))

theorem genuineFourColumnMarkedInput_apply (z:P) (v:ℝ×((ℝ×ℝ)×ℝ)) :
    genuineFourColumnMarkedInput z v=(v.1,(v.2.1,v.2.2 • z)) := rfl

/-- At every launch, not only at zero, this is the full, true derivative,
with the original autonomous time column, in the very same written chart. -/
theorem actual_full_four_column_derivative_of_a_native_orbit_tube_in_one_original_written_chart
    (B : (ℝ×((ℝ×ℝ)×P))→F) (X:P→P) (Z:ℝ→P)
    (q:ℝ×((ℝ×ℝ)×ℝ)) (hZ:HasDerivAt Z (X (Z q.2.2)) q.2.2)
    (hB:DifferentiableAt ℝ B (q.1,(q.2.1,Z q.2.2))) :
    HasFDerivAt (fun v:ℝ×((ℝ×ℝ)×ℝ) => B (v.1,(v.2.1,Z v.2.2)))
      ((fderiv ℝ B (q.1,(q.2.1,Z q.2.2))).comp (genuineFourColumnMarkedInput (X (Z q.2.2)))) q := by
  let h:=ContinuousLinearMap.fst ℝ ℝ ((ℝ×ℝ)×ℝ)
  let c:=ContinuousLinearMap.snd ℝ ℝ ((ℝ×ℝ)×ℝ)
  let b:=(ContinuousLinearMap.fst ℝ (ℝ×ℝ) ℝ).comp c
  let t:=(ContinuousLinearMap.snd ℝ (ℝ×ℝ) ℝ).comp c
  have hT:HasFDerivAt (fun v:ℝ×((ℝ×ℝ)×ℝ) => Z v.2.2) (t.smulRight (X (Z q.2.2))) q:=by
    have hD:=hZ.hasFDerivAt.comp q t.hasFDerivAt
    exact hD
  have hC:HasFDerivAt (fun v:ℝ×((ℝ×ℝ)×ℝ) => (v.1,(v.2.1,Z v.2.2))) (genuineFourColumnMarkedInput (X (Z q.2.2))) q:=
    h.hasFDerivAt.prodMk (b.hasFDerivAt.prodMk hT)
  exact hB.hasFDerivAt.comp q hC

/-- The differential acting on a variable test vector is jointly smooth in
all marked coordinates, launches, and test directions. This lets compactness
be used on the unit sphere without a global trivialization of the carrier. -/
theorem actual_four_column_written_jet_depends_smoothly_even_on_the_test_direction
    (B : (ℝ×((ℝ×ℝ)×P))→F) (X:P→P)
    (q:ℝ×((ℝ×ℝ)×P)) (v:ℝ×((ℝ×ℝ)×ℝ)) (hB:ContDiffAt ℝ ∞ B q) (hX:ContDiffAt ℝ ∞ X q.2.2) :
    ContDiffAt ℝ ∞ (fun u:(ℝ×((ℝ×ℝ)×P))×(ℝ×((ℝ×ℝ)×ℝ)) =>
      fderiv ℝ B u.1 (genuineFourColumnMarkedInput (X u.1.2.2) u.2)) (q,v) := by
  have hD:ContDiffAt ℝ ∞ (fun u:(ℝ×((ℝ×ℝ)×P))×(ℝ×((ℝ×ℝ)×ℝ)) => fderiv ℝ B u.1) (q,v):=
    (hB.fderiv_right (by simp)).comp (f:=Prod.fst) (q,v) contDiffAt_fst
  have hG:ContDiffAt ℝ ∞ (fun u:(ℝ×((ℝ×ℝ)×P))×(ℝ×((ℝ×ℝ)×ℝ)) => X u.1.2.2) (q,v):=
    hX.comp (f:=fun u:(ℝ×((ℝ×ℝ)×P))×(ℝ×((ℝ×ℝ)×ℝ)) => u.1.2.2) (q,v) contDiffAt_fst.snd.snd
  have hI:ContDiffAt ℝ ∞ (fun u:(ℝ×((ℝ×ℝ)×P))×(ℝ×((ℝ×ℝ)×ℝ)) => (u.2.1,(u.2.2.1,u.2.2.2 • X u.1.2.2))) (q,v):=
    contDiffAt_snd.fst.prodMk (contDiffAt_snd.snd.fst.prodMk (contDiffAt_snd.snd.snd.smul hG))
  exact hD.clm_apply hI

end
end EMClassification
#print axioms EMClassification.actual_full_four_column_derivative_of_a_native_orbit_tube_in_one_original_written_chart
#print axioms EMClassification.actual_four_column_written_jet_depends_smoothly_even_on_the_test_direction
