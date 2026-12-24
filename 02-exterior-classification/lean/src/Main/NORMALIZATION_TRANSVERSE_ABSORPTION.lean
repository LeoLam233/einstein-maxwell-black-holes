import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic

namespace EMClassification

/-- Uniform absorption of the three coupled planar norm estimates
used to exclude the original putative null translation in §2.
All the constants here are independent of the plane height Z. -/
theorem killingTail_transverse_absorption (C ε m a U P : ℝ)
    (hC : 1 ≤ C) (he : 0 ≤ ε) (hs : 10*C^2*ε ≤ 1)
    (hm : 0 ≤ m) (ha : 0 ≤ a) (hU : 0 ≤ U) (hP : 0 ≤ P)
    (hb : a ≤ C*(m+P))
    (hc : U ≤ C*ε*(a+P))
    (hd : m ≤ C*(P+ε*U+ε^2*(m+a+P))) :
    m+a+U ≤ 12*C^2*P := by
  let W := m+a+U
  have hW : 0 ≤ W := by dsimp [W]; linarith only [hm,ha,hU]
  have hCp : 0 ≤ C := by linarith only [hC]
  have hC2 : 1 ≤ C^2 := by nlinarith only [hC,sq_nonneg (C-1)]
  have hε : ε ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hC2 he
    nlinarith only [this,hs]
  have hε2 := mul_le_mul_of_nonneg_right hε he
  have h0 : 0 ≤ C*ε := mul_nonneg hCp he
  have hU' : U ≤ C*ε*(W+P) := hc.trans (mul_le_mul_of_nonneg_left (by dsimp [W]; linarith only [hm,hU]) h0)
  have hleft : ε^2*(m+a+P) ≤ ε*(W+P) := by
    have hp : 0 ≤ m+a+P := by linarith only [hm,ha,hP]
    have hh : ε^2 ≤ ε := by nlinarith only [hε2]
    exact (mul_le_mul_of_nonneg_right hh hp).trans
      (mul_le_mul_of_nonneg_left (by dsimp [W]; linarith only [hU]) he)
  have hright : ε*U ≤ ε*W :=
    mul_le_mul_of_nonneg_left (by dsimp [W]; linarith only [hm,ha]) he
  have hmid : m ≤ C*(2*P+2*ε*W) := by
    apply hd.trans (mul_le_mul_of_nonneg_left _ hCp)
    have hp := mul_le_mul_of_nonneg_right hε hP
    nlinarith only [hleft,hright,hp]
  have hW' : W ≤ (1+C)*m+C*P+C*ε*(W+P) := by
    dsimp only [W] at ⊢ hU'
    nlinarith only [hb,hU']
  have hmid' := mul_le_mul_of_nonneg_left hmid (show 0 ≤ 1+C by linarith only [hCp])
  have hcp1 : C*ε*P ≤ C*P := by
    have hh := mul_le_mul_of_nonneg_right hε (mul_nonneg hCp hP)
    nlinarith only [hh]
  have hcPC : C*P ≤ C^2*P := by
    have hh := mul_le_mul_of_nonneg_right hC (mul_nonneg hCp hP)
    nlinarith only [hh]
  have hcW : C*ε*W ≤ C^2*ε*W := by
    have hh := mul_le_mul_of_nonneg_right hC (mul_nonneg h0 hW)
    nlinarith only [hh]
  have last := mul_le_mul_of_nonneg_right hs hW
  change W ≤ _
  nlinarith only [hW',hmid',hcp1,hcPC,hcW,last]

/-- Once the weighted last Stokes comparison is proved, positivity
of the Maxwell/Killing mass integral gives immediate exclusion at
any sufficiently large plane height. -/
theorem killingTail_null_weight_contradiction (δ Zδ P C : ℝ)
    (hP : 0 < P) (hlarge : C < δ*Zδ)
    (h : δ*Zδ*P^2 ≤ C*P^2) : False :=
  (not_le_of_gt hlarge) (le_of_mul_le_mul_right h (sq_pos_of_pos hP))

end EMClassification
#print axioms EMClassification.killingTail_transverse_absorption
#print axioms EMClassification.killingTail_null_weight_contradiction
