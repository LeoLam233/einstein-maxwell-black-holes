import NORMALIZATION_RADIAL_ABSORPTION_R2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-! The finite ray estimate of C30R L355–381. Only a compact radial
window is maximized; the bound is uniform in its outer cutoff and
retains either chosen endpoint for the true Killing skew matrix. -/
namespace EMClassification
open Set Filter MeasureTheory
noncomputable section
set_option maxRecDepth 3500
set_option maxHeartbeats 3000000

theorem norm_original_radial_fundamental_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (V F : ℝ→E) (B : ℝ→ℝ) {a b : ℝ} (ab : a≤b)
    (hv : ContinuousOn V (Icc a b)) (hf : ContinuousOn F (Icc a b))
    (hb : ContinuousOn B (Icc a b))
    (d : ∀r∈Ioo a b,HasDerivAt V (F r) r)
    (price : ∀r∈Icc a b,‖F r‖≤B r) :
    ‖V b-V a‖≤∫r in a..b,B r := by
  rw [←intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ab hv d (hf.intervalIntegrable_of_Icc ab)]
  exact (intervalIntegral.norm_integral_le_integral_norm ab).trans
    (intervalIntegral.integral_mono_on ab (hf.norm.intervalIntegrable_of_Icc ab) (hb.intervalIntegrable_of_Icc ab) price)

theorem original_killing_radial_skew_variation {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (L dL : ℝ→E) (α R U C B : ℝ)
    (ha : 0<α) (hR : 0<R) (hC : 0≤C) (hB : 0≤B)
    (l : ContinuousOn L (Icc R U)) (dl : ContinuousOn dL (Icc R U))
    (eq : ∀r∈Ioo R U,HasDerivAt L (dL r) r)
    (dBound : ∀r∈Icc R U,‖dL r‖≤C*B*r^(-1-α : ℝ)) :
    ∀r∈Icc R U,∀b∈Icc R U,‖L r-L b‖≤C*B*(R^(-α)/α) := by
  have one {a b : ℝ} (aR : R≤a) (ab : a≤b) (bU : b≤U) :
      ‖L b-L a‖≤C*B*(R^(-α)/α) := by
    have inc : Icc a b⊆Icc R U := fun r h=>⟨aR.trans h.1,h.2.trans bU⟩
    have ib : Ioo a b⊆Ioo R U := fun r h=>⟨aR.trans_lt h.1,h.2.trans_le bU⟩
    have fn : ContinuousOn (fun r:ℝ=>C*B*r^(-1-α : ℝ)) (Icc a b) :=
      continuousOn_const.mul (fun r hr=>
        (continuousAt_id.rpow_const (Or.inl (hR.trans_le (inc hr).1).ne')).continuousWithinAt)
    have h := norm_original_radial_fundamental_bound L dL (fun r=>C*B*r^(-1-α : ℝ)) ab
      (l.mono inc) (dl.mono inc) fn (fun t ht=>eq t (ib ht)) (fun t ht=>dBound t (inc ht))
    rw [intervalIntegral.integral_const_mul] at h
    have A := killingTail_power_integral α a b ha (hR.trans_le aR) ab
    have W : a^(-α)/α≤R^(-α)/α :=
      div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hR aR (neg_nonpos.mpr ha.le)) ha.le
    exact h.trans <| mul_le_mul_of_nonneg_left (A.trans W) (mul_nonneg hC hB)
  intro r hr b hb
  rcases le_total b r with h|h
  · exact one hb.1 h hr.2
  · rw [norm_sub_rev]
    exact one hr.1 h hb.2

theorem original_killing_finite_ray_absorbed {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (T dT : ℝ→E) (L dL : ℝ→F) (α R U C : ℝ) (ha : 0<α)
    (hR : 0<R) (hU : R≤U) (hC : 0≤C)
    (small : ((C^2+C)*(R^(-α)/α)+C*R^(-α))≤1/2)
    (t : ContinuousOn T (Icc R U)) (dt : ContinuousOn dT (Icc R U))
    (l : ContinuousOn L (Icc R U)) (dl : ContinuousOn dL (Icc R U))
    (eqT : ∀r∈Ioo R U,HasDerivAt T (dT r) r)
    (eqL : ∀r∈Ioo R U,HasDerivAt L (dL r) r)
    (dTPrice : ∀r∈Icc R U,‖dT r‖≤C*‖L r‖+C*r^(-1-α : ℝ)*‖T r‖)
    (dLPrice : ∀r∈Icc R U,‖dL r‖≤C*r^(-2-α : ℝ)*‖T r‖+C*r^(-1-α : ℝ)*‖L r‖)
    (b : ℝ) (hb : b∈Icc R U) :
    ∀r∈Icc R U,‖T r‖/r+‖L r‖≤2*(‖T R‖/R+(1+C)*‖L b‖) := by
  let P := fun r=>‖T r‖/r+‖L r‖
  have radius (r : ℝ) (hr : r∈Icc R U) : 0<r := hR.trans_le hr.1
  have cP : ContinuousOn P (Icc R U) := (t.norm.div continuousOn_id (fun r hr=>(radius r hr).ne')).add l.norm
  obtain ⟨s,hs,hh⟩ := isCompact_Icc.exists_isMaxOn (show (Icc R U).Nonempty from ⟨R,le_rfl,hU⟩) cP
  let B := P s
  have b0 : 0≤B := add_nonneg (div_nonneg (norm_nonneg _) (radius s hs).le) (norm_nonneg _)
  have eb (r : ℝ) (hr : r∈Icc R U) : P r≤B := hh hr
  have eL (r : ℝ) (hr : r∈Icc R U) : ‖dL r‖≤C*B*r^(-1-α : ℝ) := by
    have hid : r^(-2-α : ℝ)=r^(-1-α : ℝ)/r := by
      rw [div_eq_mul_inv,←Real.rpow_neg_one,←Real.rpow_add (radius r hr)];congr 1;ring
    calc
      _ ≤ C*r^(-2-α : ℝ)*‖T r‖+C*r^(-1-α : ℝ)*‖L r‖ := dLPrice r hr
      _ = (C*r^(-1-α : ℝ))*P r := by rw [hid];unfold P;ring
      _ ≤ (C*r^(-1-α : ℝ))*B := mul_le_mul_of_nonneg_left (eb r hr) (mul_nonneg hC (Real.rpow_nonneg (radius r hr).le _))
      _ = _ := by ring
  let W := R^(-α)/α
  have var := original_killing_radial_skew_variation L dL α R U C B ha hR hC b0 l dl eqL eL
  have Lprice (r : ℝ) (hr : r∈Icc R U) : ‖L r‖≤‖L b‖+C*B*W := by
    have e := norm_add_le (L r-L b) (L b)
    rw [sub_add_cancel] at e
    linarith only [e,var r hr b hb]
  let A := C*(‖L b‖+C*B*W)+C*R^(-α)*B
  have W0 : 0≤W := div_nonneg (Real.rpow_nonneg hR.le _) ha.le
  have A0 : 0≤A := add_nonneg (mul_nonneg hC (add_nonneg (norm_nonneg _)
    (mul_nonneg (mul_nonneg hC b0) W0))) (mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hR.le _)) b0)
  have Tprice (r : ℝ) (hr : r∈Icc R U) : ‖dT r‖≤A := by
    have S : ‖T r‖/r≤B := by have e:=eb r hr; dsimp [P] at e; linarith only [e,norm_nonneg (L r)]
    have hid : r^(-1-α : ℝ)=r^(-α)/r := by
      rw [div_eq_mul_inv,←Real.rpow_neg_one,←Real.rpow_add (radius r hr)];congr 1;ring
    have coeff : r^(-α)≤R^(-α) :=
      Real.rpow_le_rpow_of_nonpos hR hr.1 (neg_nonpos.mpr ha.le)
    calc
      _ ≤ C*‖L r‖+C*r^(-1-α : ℝ)*‖T r‖ := dTPrice r hr
      _ = C*‖L r‖+(C*r^(-α))*(‖T r‖/r) := by rw [hid];ring
      _ ≤ C*(‖L b‖+C*B*W)+(C*r^(-α))*B := add_le_add
        (mul_le_mul_of_nonneg_left (Lprice r hr) hC) (mul_le_mul_of_nonneg_left S (mul_nonneg hC (Real.rpow_nonneg (radius r hr).le _)))
      _ ≤ A := add_le_add (le_refl _) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left coeff hC) b0)
  have TC (r : ℝ) (hr : r∈Icc R U) : ‖T r‖/r≤‖T R‖/R+A := by
    have i : Icc R r⊆Icc R U := fun x hx=>⟨hx.1,hx.2.trans hr.2⟩
    have j : Ioo R r⊆Ioo R U := fun x hx=>⟨hx.1,hx.2.trans_le hr.2⟩
    have m := norm_original_radial_fundamental_bound T dT (fun _=>A) hr.1 (t.mono i) (dt.mono i)
      continuousOn_const (fun x hx=>eqT x (j hx)) (fun x hx=>Tprice x (i hx))
    rw [intervalIntegral.integral_const,smul_eq_mul] at m
    have h := norm_add_le (T r-T R) (T R)
    rw [sub_add_cancel] at h
    have H : ‖T r‖≤‖T R‖+(r-R)*A := by linarith only [h,m]
    calc
      _ ≤ (‖T R‖+(r-R)*A)/r := div_le_div_of_nonneg_right H (radius r hr).le
      _ = ‖T R‖/r+((r-R)/r)*A := by ring
      _ ≤ ‖T R‖/R+1*A := add_le_add (div_le_div_of_nonneg_left (norm_nonneg _) hR hr.1)
        (mul_le_mul_of_nonneg_right ((div_le_iff₀ (radius r hr)).mpr (by linarith only [hR])) A0)
      _ = _ := by rw [one_mul]
  have Csum : B≤‖T R‖/R+(1+C)*‖L b‖+((C^2+C)*W+C*R^(-α))*B := by
    have H := add_le_add (TC s hs) (Lprice s hs)
    change B≤_ at H
    dsimp only [A] at H
    nlinarith only [H]
  have Bclose : B≤2*(‖T R‖/R+(1+C)*‖L b‖) := by
    have E := mul_le_mul_of_nonneg_right small b0
    change ((C^2+C)*W+C*R^(-α))*B≤(1/2)*B at E
    linarith only [Csum,E]
  exact fun r hr=>(eb r hr).trans Bclose

end
end EMClassification
#print axioms EMClassification.norm_original_radial_fundamental_bound
#print axioms EMClassification.original_killing_radial_skew_variation
#print axioms EMClassification.original_killing_finite_ray_absorbed
