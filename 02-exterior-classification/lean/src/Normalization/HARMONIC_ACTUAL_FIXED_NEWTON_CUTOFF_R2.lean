import TOD4_SCHAUDER_ACTUAL_CUTOFF_THREE_HOLDER_R2
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! A single actual Euclidean cutoff for every receiving ball in the
far-end inverse, including the bounded center. -/
namespace EMClassification
open Set Function Metric Tod4
open scoped ContDiff
noncomputable section
set_option autoImplicit false

def normActualHarmonicFixedBump : ContDiffBump (0:SpaceModel) :=
  { rIn:=1, rOut:=2, rIn_pos:=by norm_num, rIn_lt_rOut:=by norm_num }

theorem norm_actual_Harmonic_fixed_bump_support_and_Holder
    (α:ℝ) (a:0<α) (A:α≤1) :
    let χ := (normActualHarmonicFixedBump : SpaceModel→ℝ)
    ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ y,‖y‖≤1→χ y=1) ∧ (∀ y,2<‖y‖→χ y=0) ∧
      (∀ y,0≤χ y ∧ χ y≤1) ∧
      ∃L≥0,∀ y z,|χ y-χ z|≤L*‖y-z‖^α := by
  let b := normActualHarmonicFixedBump
  have χf : ContDiff ℝ ∞ (b:SpaceModel→ℝ) := b.contDiff
  have χc : HasCompactSupport (b:SpaceModel→ℝ) := b.hasCompactSupport
  have X (y:SpaceModel) (h:‖y‖≤1) : b y=1 :=
    b.one_of_mem_closedBall (by
      change y∈closedBall (0:SpaceModel) 1
      simpa only [mem_closedBall,dist_zero_right] using h)
  have Y (y:SpaceModel) (h:2<‖y‖) : b y=0 := by
    by_contra! K
    have M : y∈Function.support (b:SpaceModel→ℝ) := K
    rw [b.support_eq] at M
    have M0 : y∈ball (0:SpaceModel) 2 := M
    exact (not_lt_of_ge h.le) (by simpa only [mem_ball,dist_zero_right] using M0)
  obtain ⟨L,L0,LH⟩ := actualGraph_smooth_compact_Holder_price _ (χf.of_le (by simp)) χc α a A
  exact ⟨χf,χc,X,Y,fun y=>⟨b.nonneg,b.le_one⟩,L,L0,LH.2⟩

end
end EMClassification
#print axioms EMClassification.norm_actual_Harmonic_fixed_bump_support_and_Holder
