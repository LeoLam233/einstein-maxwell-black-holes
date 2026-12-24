import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace EMClassification.PairedFlux

/-- Same signed mixed term as Lemma flux-positive. Twice completing
    the square retains both diagonal estimates; retain both because
    they feed different slots in the switching proof. -/
theorem double_square_control {T H u e G : ℝ}
    (ht : 1/48 ≤ T) (hh : 0 ≤ H)
    (hu : u^2 ≤ (T-1/48)*H)
    (g : H - 2*u*((4/5)*e) + T*((4/5)*e)^2 ≤ G) :
    e^2 ≤ 75*G ∧ H ≤ (48*T)*G := by
  let z : ℝ := (4/5)*e
  change H-2*u*z+T*z^2 ≤ G at g
  have hT0 : 0 ≤ T := by linarith
  have hbig := mul_le_mul_of_nonneg_left g hT0
  have hH : H ≤ (48*T)*G := by
    nlinarith only [hbig,hu,sq_nonneg (u-T*z)]
  have hE : z^2/48 ≤ G := by
    by_cases hEq : T = 1/48
    · have hu0 : u = 0 := by
        rw [hEq,sub_self,zero_mul] at hu
        nlinarith
      rw [hEq,hu0] at g
      nlinarith only [g,hh]
    · have hpos : 0 < T-1/48 := sub_pos.mpr (lt_of_le_of_ne ht (Ne.symm hEq))
      have hg := mul_le_mul_of_nonneg_left g hpos.le
      by_contra! bad
      have hbad := mul_lt_mul_of_pos_left bad hpos
      nlinarith only [hu,hg,hbad,sq_nonneg (u-(T-1/48)*z)]
  have he : e^2 ≤ 75*G := by
    dsimp [z] at hE
    nlinarith only [hE]
  exact ⟨he,hH⟩

theorem double_square_control_source_constants {T H u e G : ℝ}
    (ht : 1/48 ≤ T) (htop : T ≤ 65/16) (hh : 0 ≤ H)
    (hu : u^2 ≤ (T-1/48)*H)
    (g : H - 2*u*((4/5)*e) + T*((4/5)*e)^2 ≤ G) :
    e^2 ≤ 75*G ∧ H ≤ 195*G := by
  obtain ⟨a,b⟩ := double_square_control ht hh hu g
  have hG : 0 ≤ G := by nlinarith only [a,sq_nonneg e]
  have h := mul_le_mul_of_nonneg_right htop hG
  exact ⟨a,by nlinarith only [b,h]⟩

end EMClassification.PairedFlux
-- Unchanged original coefficient rows; explicit default-axiom audit anchors.
#print axioms EMClassification.PairedFlux.double_square_control
#print axioms EMClassification.PairedFlux.double_square_control_source_constants
