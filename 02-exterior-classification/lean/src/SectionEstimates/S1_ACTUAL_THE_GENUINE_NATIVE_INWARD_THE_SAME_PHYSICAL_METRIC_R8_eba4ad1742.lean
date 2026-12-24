import TOD4_TOD5_S1_ACTUAL_NATIVE_SHIFT_CONVOLUTION_TAKES_THE_ACTUAL_CLOSED_HEIGHT_VALUE_AND_ITS_OWN_OPEN_DERIVATIVES_R5
import TOD4_TOD5_S1_ACTUAL_THE_SAME_NATIVE_METRIC_AND_OBSERVER_LIPSCHITZ_PRICES_PAY_THE_MOVED_CONE_FOR_INWARD_SMOOTHING_R4

namespace EMClassification.Tod4
open Set Filter Function Topology Metric MeasureTheory
open scoped Topology ContDiff
noncomputable section

set_option maxHeartbeats 2400000 in
private theorem actualS1_nativeShift_lowerAverage
    (u w κ : SpaceModel→ℝ) (a x v : SpaceModel) (t c : ℝ)
    (mass : (∫ y : SpaceModel,κ y)=1) (ki : Integrable κ) (pos : ∀ y,0≤κ y)
    (J : Integrable (fun y : SpaceModel=>κ y • fderiv ℝ u (x+a-y)))
    (D : HasFDerivAt w (∫ y : SpaceModel,κ y • fderiv ℝ u (x+a-y)) x)
    (bound : ∀ᵐ y ∂(volume : Measure SpaceModel),κ y≠0→c≤t-fderiv ℝ u (x+a-y) v) :
    c≤t-fderiv ℝ w x v := by
  let L := ContinuousLinearMap.apply ℝ ℝ v
  let I := fun y : SpaceModel=>κ y • fderiv ℝ u (x+a-y)
  have Q : (∫ y,I y) v=∫ y,(I y) v := (L.integral_comp_comm J).symm
  have VI : Integrable (fun y : SpaceModel=>κ y*fderiv ℝ u (x+a-y) v) :=
    L.integrable_comp J
  have P : ∀ᵐ y ∂(volume : Measure SpaceModel),c*κ y≤t*κ y-κ y*fderiv ℝ u (x+a-y) v := by
    filter_upwards [bound] with y Y
    by_cases Y' : κ y=0
    · simp [Y']
    · nlinarith only [mul_le_mul_of_nonneg_right (Y Y') (pos y)]
  have A := integral_mono_ae (ki.const_mul c) ((ki.const_mul t).sub VI) P
  change (∫ y : SpaceModel,c*κ y)≤∫ y : SpaceModel,t*κ y-κ y*fderiv ℝ u (x+a-y) v at A
  rw [integral_sub (ki.const_mul t) VI,integral_const_mul,integral_const_mul,mass,mul_one,mul_one] at A
  rw [D.fderiv,Q]
  simpa only [I,_root_.smul_apply,smul_eq_mul] using A

set_option maxHeartbeats 4200000 in
/-- Test the original averaged differential at the *new* physical
cone. The same chart metric controls the movement both in clock
height and along the transverse screen; the literal original
time column has unit norm and exact conormal evaluation one.
This applies to the inward shift selected by the real signed gap. -/
theorem actualS1_the_true_native_inward_average_pays_one_strict_margin_on_the_cone_of_its_own_moved_graph
    (s : Set SpaceModel) (u w κ : SpaceModel→ℝ) (a x : SpaceModel) (X : x∈s)
    (ε m η ν δ : ℝ) (ε₀ : 0≤ε) (m₀ : 0<m) (η₀ : 0<η) (ν₀ : 0≤ν)
    (support : ∀ y,ε<‖y‖→κ y=0) (sample : ∀ y,κ y≠0→x+a-y∈s)
    {L : NNReal} (uL : LipschitzOnWith L u s) (near : |w x-u x|≤(L:ℝ)*(‖a‖+ε))
    (O : Set (ℝ×SpaceModel)) (g : (ℝ×SpaceModel)→(ℝ×SpaceModel)→L[ℝ](ℝ×SpaceModel)→L[ℝ]ℝ)
    {C : NNReal} (gL : LipschitzOnWith C g O)
    (δB : (1+2*(L:ℝ))*(‖a‖+ε)≤δ)
    (loss : (C:ℝ)*δ≤η) (pay : (C:ℝ)≤2*ν*η) (small : ν*δ≤1/2) (stable : ν*δ≤m/4)
    (ki : Integrable κ) (pos : ∀ y,0≤κ y) (mass : (∫ y : SpaceModel,κ y)=1)
    (FI : Integrable (fun y : SpaceModel=>κ y • fderiv ℝ u (x+a-y)))
    (FD : HasFDerivAt w (∫ y : SpaceModel,κ y • fderiv ℝ u (x+a-y)) x)
    (v : ℝ×SpaceModel) (v₁ : ‖v‖=1) :
    let e : ℝ×SpaceModel := (1,0)
    let P := (w x,x)
    P∈O→g P v v≤0→g P v e≤-2*η→
    (∀ᵐ y ∂(volume : Measure SpaceModel),κ y≠0→
      let z := x+a-y
      let q := (u z,z)
      q∈O∧g q e e≤0∧g q e v=g q v e∧
        ∀ b : ℝ×SpaceModel,g q b b≤0→g q b e<0→m*‖b‖≤b.1-fderiv ℝ u z b.2)→
    m/4≤v.1-fderiv ℝ w x v.2 := by
  intro e P PO causal future G
  have en : ‖e‖=1 := by simp [e,Prod.norm_def]
  have constant : LipschitzOnWith 0 (fun _ : ℝ×SpaceModel=>e) O := by
    apply LipschitzOnWith.of_dist_le_mul
    intro q _ q' _
    simp
  apply actualS1_nativeShift_lowerAverage u w κ a x v.2 v.1 (m/4) mass ki pos FI FD
  filter_upwards [G] with y Y
  intro ky
  let z := x+a-y
  let q := (u z,z)
  have B : ‖z-x‖≤‖a‖+ε := by
    rw [show z-x=a-y by dsimp [z]; abel]
    exact (norm_sub_le _ _).trans (add_le_add_right (le_of_not_gt fun H=>ky (support y H)) _)
  have ez : dist q P≤δ := by
    have N := uL.dist_le_mul z (sample y ky) x X
    rw [Real.dist_eq,dist_eq_norm] at N
    have S : |u z-w x|≤(2*(L:ℝ))*(‖a‖+ε) := by
      have h := abs_sub_le (u z) (u x) (w x)
      rw [abs_sub_comm (u x) (w x)] at h
      linarith only [h,N.trans (mul_le_mul_of_nonneg_left B L.property),near]
    rw [dist_eq_norm]
    change max ‖u z-w x‖ ‖z-x‖≤δ
    rw [Real.norm_eq_abs]
    have R : 0≤‖a‖+ε := add_nonneg (norm_nonneg _) ε₀
    have l : 0≤(2*(L:ℝ))*(‖a‖+ε) := mul_nonneg (by positivity) R
    have aδ : ‖a‖+ε≤(1+2*(L:ℝ))*(‖a‖+ε) := by rw [add_mul,one_mul]; exact le_add_of_nonneg_right l
    have sδ : (2*(L:ℝ))*(‖a‖+ε)≤(1+2*(L:ℝ))*(‖a‖+ε) := by
      rw [add_mul,one_mul]; exact le_add_of_nonneg_left R
    exact max_le ((S.trans sδ).trans δB) (B.trans (aδ.trans δB))
  obtain ⟨qO,et,es,old⟩ := Y ky
  have wloss : ((C:ℝ)*1+‖g P‖*((0:NNReal):ℝ))*dist q P≤η := by
    simp only [mul_one,NNReal.coe_zero,mul_zero,add_zero]
    exact (mul_le_mul_of_nonneg_left ez C.property).trans loss
  obtain ⟨square,orient⟩ :=
    actualS1_same_native_metric_and_observer_lipschitz_bounds_pay_the_shifted_unit_cone_and_its_future_sign
      O g (fun _=>e) gL constant qO PO v v₁ 1 ‖g P‖ η en.le le_rfl η₀ wloss causal future
  let ℓ : (ℝ×SpaceModel)→L[ℝ]ℝ :=
    ContinuousLinearMap.fst ℝ ℝ SpaceModel-(fderiv ℝ u z).comp (ContinuousLinearMap.snd ℝ ℝ SpaceModel)
  have ℓe : ℓ e≤1 := by simp [ℓ,e]
  have sm : ν*dist q P*‖e‖≤1/2 := by
    rw [en,mul_one]
    exact (mul_le_mul_of_nonneg_left ez ν₀).trans small
  have H := actualS1_moved_original_cone_loses_at_most_old_observer_conormal_times_height
    (g q) v e ℓ (dist q P) (C:ℝ) η ν m 1 dist_nonneg η₀ ν₀ pay m₀.le square et es orient v₁ sm old ℓe
  change m/2-ν*1*dist q P≤v.1-fderiv ℝ u z v.2 at H
  have bound := (mul_le_mul_of_nonneg_left ez ν₀).trans stable
  have fin : m/4≤m/2-ν*1*dist q P := by rw [mul_one]; linarith only [bound]
  exact fin.trans H

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_the_true_native_inward_average_pays_one_strict_margin_on_the_cone_of_its_own_moved_graph
