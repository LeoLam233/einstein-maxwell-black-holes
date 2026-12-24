import TOD6_HORIZON_MOSER_YOUNG_R4
import Mathlib.Tactic.LinearCombination

namespace EMClassification
noncomputable section

/-- Combined absorption for the test η² W^p. The last term is
the drift against D(W^p), bounded using W ≥ 1 before this lemma.
The principal term involving the derivative of W is nonpositive
and the resulting right side has precisely p² growth. -/
theorem horizon_moser_power_cutoff_absorb {c A J p η Z D : ℝ}
    (hc : 0 < c) (hJ : 0 ≤ J) :
    2*A*η*Z*D + 2*J*η*D + p*J*η^2*Z ≤
      (c/2)*η^2*Z^2 + (4*A^2/c+J)*D^2 +
        (J + (p*J)^2/c)*η^2 := by
  have h₁ := horizon_moser_cutoff_absorb (M:=A) (J:=J) (η:=η) (Z:=Z) (D:=D)
    (show 0 < c/2 by positivity)
  rw [abs_of_nonneg hJ] at h₁
  have h₂ : p*J*η^2*Z ≤ (c/4)*η^2*Z^2 + (p*J)^2/c*η^2 := by
    apply (le_of_mul_le_mul_left ?_ (show 0 < 4*c by positivity))
    field_simp
    have hsq := sq_nonneg (c*η*Z-2*p*J*η)
    nlinarith only [hsq]
  have h₁' : 2*A*η*Z*D + 2*J*η*D ≤
      (c/4)*η^2*Z^2 + (4*A^2/c+J)*D^2 + J*η^2 := by
    convert h₁ using 1
    ring
  linarith only [h₁',h₂]

end
end EMClassification
#print axioms EMClassification.horizon_moser_power_cutoff_absorb

