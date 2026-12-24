import integration_tod3.RestNewtonActualRadialMoments
import integration_tod3.RestNewtonActualNearCriticalMoment

/-! A simultaneous far-zone centered estimate for the actual Newton
kernel and its differentiated kernels. A true translated near ball,
a compact first moment, and a true radial tail are the only prices.
The kernel and source used for subtraction are not replaced. -/
namespace EMClassification.Tod3.RestNewton
open Set Filter Function Metric MeasureTheory Tod4
open scoped Topology ENNReal
noncomputable section
set_option autoImplicit false

def actualRestSourceWeight (t : ℝ) (y : SpaceModel) : ℝ :=
  (1+‖y‖)^(-t)

def actualRestWeightedCenteredPrice (q t A B C r J : ℝ) : ℝ :=
  (B*C*r^(-q-1))*J+
    (A*C*(r/2)^(-t))*(4*Real.pi*((r/2)^(3-q)/(3-q)))+
    (A*((r/2)^(-q)+r^(-q))*C)*(4*Real.pi*(r/2)^(3-t)/(t-3))

theorem actual_rest_source_weight_is_continuous (t : ℝ) :
    Continuous (actualRestSourceWeight t) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  unfold actualRestSourceWeight
  exact (continuous_const.add continuous_norm).continuousAt.rpow_const
    (Or.inl (by positivity : (1+‖y‖:ℝ)≠0))

theorem actual_rest_source_weight_uniform (t : ℝ) (t0 : 0≤t) (y : SpaceModel) :
    actualRestSourceWeight t y≤1 := by
  have H := Real.rpow_le_rpow_of_nonpos zero_lt_one
    (show (1:ℝ)≤1+‖y‖ from le_add_of_nonneg_right (norm_nonneg _)) (neg_nonpos.mpr t0)
  simpa only [actualRestSourceWeight,Real.one_rpow] using H

theorem actual_rest_source_weight_true_tail (t : ℝ) (t0 : 0≤t) (y : SpaceModel)
    (y0 : 0<‖y‖) :
    actualRestSourceWeight t y≤‖y‖^(-t) :=
  Real.rpow_le_rpow_of_nonpos y0 (le_add_of_nonneg_left zero_le_one) (neg_nonpos.mpr t0)

theorem actual_rest_weighted_source_integrable
    (f : SpaceModel→ℝ) (t C : ℝ) (t3 : 3<t) (C0 : 0≤C)
    (fm : Measurable f) (fs : ∀y,|f y|≤C*actualRestSourceWeight t y) :
    Integrable f volume := by
  let U := closedBall (0:SpaceModel) 1
  let L := fun y : SpaceModel=>actualRestRadialTail 1 (-t) ‖y‖
  let K := fun y=>C*U.indicator (fun _ : SpaceModel=>(1:ℝ)) y+C*L y
  have I0 : IsCompact U := isCompact_closedBall _ _
  have I1 : Integrable (U.indicator (fun _ : SpaceModel=>(1:ℝ))) volume :=
    (integrable_indicator_iff I0.measurableSet).mpr (integrableOn_const I0.measure_lt_top.ne)
  have I2 : Integrable L volume :=
    (actual_rest_true_radial_power_tail_integrable 1 (-t) zero_lt_one (by linarith only [t3])).1
  have KI : Integrable K volume := (I1.const_mul C).add (I2.const_mul C)
  apply KI.mono' fm.aestronglyMeasurable
  apply ae_of_all
  intro y
  rw [Real.norm_eq_abs]
  have t0 : 0≤t := by linarith only [t3]
  by_cases hy : ‖y‖≤1
  · have hU : y∈U := by simpa only [U,mem_closedBall,dist_zero_right] using hy
    have hL : L y=0 := indicator_of_notMem (fun h : 1<‖y‖=>not_lt_of_ge hy h) _
    have F := (fs y).trans (mul_le_mul_of_nonneg_left
      (actual_rest_source_weight_uniform t t0 y) C0)
    simpa only [K,indicator_of_mem hU,hL,mul_zero,add_zero] using F
  · have h : 1<‖y‖ := lt_of_not_ge hy
    have hU : y∉U := by simpa only [U,mem_closedBall,dist_zero_right] using hy
    have hL : L y=‖y‖^(-t) := indicator_of_mem h _
    have F := (fs y).trans (mul_le_mul_of_nonneg_left
      (actual_rest_source_weight_true_tail t t0 y (zero_lt_one.trans h)) C0)
    simpa only [K,indicator_of_notMem hU,hL,mul_zero,zero_add] using F

set_option maxHeartbeats 950000 in
theorem actual_rest_weighted_centered_same_source
    (k f : SpaceModel→ℝ) (q t A B C J : ℝ)
    (q0 : 0<q) (q3 : q<3) (t3 : 3<t) (A0 : 0≤A) (B0 : 0≤B) (C0 : 0≤C)
    (km : Measurable k) (fm : Measurable f)
    (ks : ∀y,|k y|≤A*‖y‖^(-q))
    (fs : ∀y,|f y|≤C*actualRestSourceWeight t y)
    (x : SpaceModel) (x0 : 0<‖x‖)
    (ki : ∀y,‖y‖≤‖x‖/2 →
      |k (x-y)-k x|≤B*‖x‖^(-q-1)*‖y‖)
    (j : (∫ y in closedBall (0:SpaceModel) (‖x‖/2),‖y‖*actualRestSourceWeight t y)≤J) :
    Integrable (fun y=>(k (x-y)-k x)*f y) volume ∧
      (∫ y,|(k (x-y)-k x)*f y|)≤actualRestWeightedCenteredPrice q t A B C ‖x‖ J := by
  let r := ‖x‖
  let s := r/2
  let U := closedBall (0:SpaceModel) s
  let E := fun y=>(k (x-y)-k x)*f y
  let W := fun y : SpaceModel=>‖y‖*actualRestSourceWeight t y
  let M := U.indicator W
  let K := actualRestNewtonNear x s (-q)
  let L := fun y : SpaceModel=>actualRestRadialTail s (-t) ‖y‖
  let d1 := B*C*r^(-q-1)
  let d2 := A*C*s^(-t)
  let d3 := A*(s^(-q)+r^(-q))*C
  let G := fun y => d1*M y+d2*K y+d3*L y
  have s0 : 0<s := half_pos x0
  have Uc : IsCompact U := isCompact_closedBall _ _
  have MI : Integrable M volume := (integrable_indicator_iff Uc.measurableSet).mpr
    ((continuous_norm.mul (actual_rest_source_weight_is_continuous t)).continuousOn.integrableOn_compact Uc)
  obtain ⟨IK,IV⟩ := actual_rest_Newton_shifted_near_power x s (-q) s0 (by linarith only [q3])
  obtain ⟨IL,LV⟩ := actual_rest_true_radial_power_tail_integrable s (-t) s0 (by linarith only [t3])
  have KI : Integrable K volume := IK
  have LI : Integrable L volume := IL
  have GI : Integrable G volume := ((MI.const_mul _).add (KI.const_mul _)).add (LI.const_mul _)
  have M0 (y : SpaceModel) : 0≤M y := indicator_nonneg
    (fun z _=>mul_nonneg (norm_nonneg z) (Real.rpow_nonneg (by positivity) _)) y
  have K0 (y : SpaceModel) : 0≤K y := indicator_nonneg
    (fun z _=>Real.rpow_nonneg (norm_nonneg _) _) ‖y-x‖
  have L0 (y : SpaceModel) : 0≤L y := indicator_nonneg
    (fun z _=>Real.rpow_nonneg (norm_nonneg _) _) ‖y‖
  have d10 : 0≤d1 := by dsimp [d1,r]; positivity
  have d20 : 0≤d2 := by dsimp [d2]; positivity
  have d30 : 0≤d3 := by dsimp [d3,r]; positivity
  have ng : -q≤0 := neg_nonpos.mpr q0.le
  have nt : -t≤0 := by linarith only [t3]
  have gBound (y : SpaceModel) : |E y|≤G y := by
    change |(k (x-y)-k x)*f y|≤_
    rw [abs_mul]
    by_cases hy : y∈U
    · have yr : ‖y‖≤r/2 := by simpa only [U,s,mem_closedBall,dist_zero_right] using hy
      have a := mul_le_mul (ki y yr) (fs y) (abs_nonneg _)
        (by positivity : 0≤B*r^(-q-1)*‖y‖)
      have hEq : (B*r^(-q-1)*‖y‖)*(C*actualRestSourceWeight t y)=d1*M y := by
        unfold d1 M W
        rw [indicator_of_mem hy]
        ring
      exact (a.trans_eq hEq).trans (by
        unfold G
        linarith only [mul_nonneg d20 (K0 y),mul_nonneg d30 (L0 y)])
    · have yr : s<‖y‖ := by simpa only [U,mem_closedBall,dist_zero_right,not_le] using hy
      have fy : |f y|≤C*L y := by
        have Le : L y=‖y‖^(-t) := indicator_of_mem yr _
        rw [Le]
        exact (fs y).trans (mul_le_mul_of_nonneg_left
          (actual_rest_source_weight_true_tail t (by linarith only [t3]) y (s0.trans yr)) C0)
      have fn : |f y|≤C*s^(-t) := by
        refine (fs y).trans (mul_le_mul_of_nonneg_left ?_ C0)
        exact Real.rpow_le_rpow_of_nonpos s0 (by linarith only [yr]) nt
      have kab := (abs_sub (k (x-y)) (k x)).trans (add_le_add (ks (x-y)) (ks x))
      refine (mul_le_mul_of_nonneg_right kab (abs_nonneg _)).trans ?_
      change (A*‖x-y‖^(-q)+A*r^(-q))*|f y|≤G y
      by_cases yn : ‖x-y‖<s
      · have ke : K y=‖x-y‖^(-q) := by
          by_cases ee : y=x
          · subst y
            simp [K,actualRestNewtonNear,graphNewtonNearHolder,Real.zero_rpow (ne_of_lt (neg_lt_zero.mpr q0))]
          · have a := actual_rest_Newton_near_power_at_nonzero_point x y s (-q) ee
              (by rw [norm_sub_rev]; exact yn)
            rwa [norm_sub_rev] at a
        rw [←ke,add_mul]
        have g1 : (A*K y)*|f y|≤d2*K y :=
          (mul_le_mul_of_nonneg_left fn (mul_nonneg A0 (K0 y))).trans_eq (by unfold d2; ring)
        have g2 : (A*r^(-q))*|f y|≤d3*L y := calc
          _≤(A*r^(-q))*(C*L y) := mul_le_mul_of_nonneg_left fy (by positivity)
          _≤_ := by
            unfold d3
            have h : 0≤A*s^(-q)*C*L y := mul_nonneg (mul_nonneg (mul_nonneg A0 (Real.rpow_nonneg s0.le _)) C0) (L0 y)
            nlinarith only [h]
        unfold G
        linarith only [g1,g2,mul_nonneg d10 (M0 y)]
      · have ka : A*‖x-y‖^(-q)+A*r^(-q)≤A*(s^(-q)+r^(-q)) := by
          rw [mul_add]
          exact add_le_add (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos s0 (le_of_not_gt yn) ng) A0) (le_refl _)
        have g : (A*‖x-y‖^(-q)+A*r^(-q))*|f y|≤d3*L y :=
          (mul_le_mul ka fy (abs_nonneg _) (by positivity)).trans_eq (by unfold d3; ring)
        exact g.trans (by unfold G; linarith only [mul_nonneg d10 (M0 y),mul_nonneg d20 (K0 y)])
  have EM : Measurable E := (((km.comp (measurable_const.sub measurable_id)).sub measurable_const).mul fm)
  have EI : Integrable E volume := GI.mono' EM.aestronglyMeasurable
    (ae_of_all _ (fun y=>by simpa only [Real.norm_eq_abs] using gBound y))
  refine ⟨EI,(integral_mono EI.abs GI gBound).trans ?_⟩
  have mb : (∫ y,M y)≤J := by
    rw [show (∫ y,M y)=(∫ y in U,W y) from integral_indicator Uc.measurableSet]
    exact j
  have kb : (∫ y,K y)=4*Real.pi*(s^(3-q)/(3-q)) := by
    simpa only [K,show -q+3=3-q by ring] using IV
  have lb : (∫ y,L y)=4*Real.pi*s^(3-t)/(t-3) := by
    simpa only [L,show -t+3=3-t by ring,show -(3-t)=t-3 by ring] using LV
  have I12 : Integrable (fun y=>d1*M y+d2*K y) volume :=
    (MI.const_mul _).add (KI.const_mul _)
  change (∫ y,d1*M y+d2*K y+d3*L y)≤_
  rw [integral_add I12 (LI.const_mul _),
    integral_add (MI.const_mul _) (KI.const_mul _),integral_const_mul,
    integral_const_mul,integral_const_mul,kb,lb]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left mb d10) (le_refl _)) (le_refl _)

theorem actual_rest_weighted_kernel_plus_same_mass
    (k f : SpaceModel→ℝ) (x : SpaceModel)
    (I : Integrable (fun y=>(k (x-y)-k x)*f y) volume)
    (If : Integrable f volume) (P : ℝ)
    (E : (∫ y,|(k (x-y)-k x)*f y|)≤P) :
    Integrable (fun y=>k (x-y)*f y) volume ∧
    |(∫ y,k (x-y)*f y)-k x*(∫ y,f y)|≤P := by
  let g := fun y=>(k (x-y)-k x)*f y
  have h : (fun y=>k (x-y)*f y)=(fun y=>g y+k x*f y) := by
    funext y
    dsimp [g]
    ring
  have J : Integrable (fun y=>k x*f y) volume := If.const_mul _
  refine ⟨h.symm▸I.add J,?_⟩
  rw [h,integral_add I J,integral_const_mul,add_sub_cancel_right]
  have I0 : |∫ y,g y|≤∫ y,|g y| := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ:=volume) g
  exact I0.trans E

#print axioms actual_rest_weighted_source_integrable
#print axioms actual_rest_weighted_centered_same_source
#print axioms actual_rest_weighted_kernel_plus_same_mass
end
end EMClassification.Tod3.RestNewton
