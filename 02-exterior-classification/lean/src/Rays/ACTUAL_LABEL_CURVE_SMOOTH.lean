import GEODESIC_ACTUAL_PARAMETER_JET_R3

open scoped ContDiff
namespace EMClassification

/-- The isotropic sphere-label probe uses rational coordinates and is
smooth in its curve parameter, not merely a first-order witness. -/
theorem actualSphereJet_smooth (a : ActualEndUnitSphere) (v : SpaceModel) (s : ℝ) :
    ContDiffAt ℝ ∞ (actualSphereJet a v) s := by
  let q := fun t : ℝ => ‖v‖^2 * t^2 / 4
  have hq : ContDiffAt ℝ ∞ q s :=
    (contDiffAt_const.mul (contDiffAt_id.pow 2)).div_const 4
  have hp : 0 < 1+q s := by
    have hn : 0 ≤ q s := by unfold q; positivity
    linarith only [hn]
  unfold actualSphereJet
  change ContDiffAt ℝ ∞ (fun t => (1+q t)⁻¹ • ((1-q t) • a.val + t • v)) s
  have hden : ContDiffAt ℝ ∞ (fun t : ℝ => 1+q t) s := contDiffAt_const.add hq
  have hnum : ContDiffAt ℝ ∞ (fun t : ℝ => (1-q t) • a.val + t • v) s :=
    ((contDiffAt_const.sub hq).smul contDiffAt_const).add
      (contDiffAt_id.smul contDiffAt_const)
  exact (hden.inv hp.ne').smul hnum

end EMClassification
#print axioms EMClassification.actualSphereJet_smooth
