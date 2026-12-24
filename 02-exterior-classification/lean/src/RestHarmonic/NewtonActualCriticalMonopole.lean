import integration_tod3.RestNewtonActualRadialMoments
import integration_tod3.RestNewtonActualNearCriticalMoment
import TOD4_SCHAUDER_NEWTON_ACTUAL_CONVOLUTION_R3

/-! The original C30R critical Newton step for a genuine same-field
source with |f(y)|≤C(1+|y|)^−4. Its total charge and near/far
subtraction refer to exactly the same Bochner integrals. The
truncated first moment produces the real log/r² error. -/
namespace EMClassification.Tod3.RestNewton
open Set Filter Function Metric MeasureTheory Tod4
open scoped Topology ContDiff ENNReal
noncomputable section
set_option autoImplicit false

def actualRestCriticalSourceBound (f : SpaceModel→ℝ) (C : ℝ) : Prop :=
  0≤C ∧ Measurable f ∧ ∀ y,|f y|≤C/(1+‖y‖)^4

theorem actual_rest_critical_source_tail_pointwise
    (f : SpaceModel→ℝ) (C : ℝ) (H : actualRestCriticalSourceBound f C) (y : SpaceModel)
    (r0 : 0<‖y‖) :
    |f y|≤C*‖y‖^(-4:ℝ) := by
  calc
    _≤C/(1+‖y‖)^4 := H.2.2 y
    _≤C/‖y‖^4 := div_le_div_of_nonneg_left H.1 (by positivity)
      (pow_le_pow_left₀ (norm_nonneg _) (by linarith : ‖y‖≤1+‖y‖) 4)
    _=_ := by
      rw [div_eq_mul_inv,show (-4:ℝ)= -(↑(4:ℕ):ℝ) by norm_num,Real.rpow_neg r0.le,Real.rpow_natCast]

theorem actual_rest_critical_source_is_integrable
    (f : SpaceModel→ℝ) (C : ℝ) (H : actualRestCriticalSourceBound f C) : Integrable f volume := by
  let U := closedBall (0:SpaceModel) 1
  let J := fun y : SpaceModel=>actualRestRadialTail 1 (-4) ‖y‖
  let G := fun y=>C*U.indicator (fun _=>(1:ℝ)) y+C*J y
  have UC : IsCompact U := isCompact_closedBall _ _
  have U0 : Integrable (U.indicator (fun _=>(1:ℝ))) volume :=
    (integrable_indicator_iff UC.measurableSet).mpr (integrableOn_const UC.measure_lt_top.ne)
  have J0 : Integrable J volume := (actual_rest_true_radial_power_tail_integrable 1 (-4) zero_lt_one (by norm_num)).1
  have GI : Integrable G volume := (U0.const_mul C).add (J0.const_mul C)
  apply GI.mono' H.2.1.aestronglyMeasurable
  apply ae_of_all
  intro y
  rw [Real.norm_eq_abs]
  by_cases hy : ‖y‖≤1
  · have F : |f y|≤C := (H.2.2 y).trans ((div_le_iff₀ (by positivity)).mpr
        (le_mul_of_one_le_right H.1 (by
          simpa only [one_pow] using pow_le_pow_left₀ zero_le_one
            (show (1:ℝ)≤1+‖y‖ by linarith only [norm_nonneg y]) 4)))
    have hU : y∈U := by simpa only [U,mem_closedBall,dist_zero_right] using hy
    have hJ : J y=0 := indicator_of_notMem (fun h : 1<‖y‖=>not_lt_of_ge hy h) _
    simpa only [G,indicator_of_mem hU,hJ,mul_one,mul_zero,add_zero] using F
  · have h : 1<‖y‖ := lt_of_not_ge hy
    have hU : y∉U := by simpa only [U,mem_closedBall,dist_zero_right] using hy
    have hJ : J y=‖y‖^(-4:ℝ) := indicator_of_mem h _
    simpa only [G,indicator_of_notMem hU,hJ,mul_zero,zero_add] using
      actual_rest_critical_source_tail_pointwise f C H y (zero_lt_one.trans h)

def actualRestNewtonRenormalizedKernel (x y : SpaceModel) : ℝ :=
  ‖x-y‖⁻¹-‖x‖⁻¹

theorem actual_rest_inner_subtracted_kernel_price
    (x y : SpaceModel) (h0 : 0<‖x‖) (h : ‖y‖≤‖x‖/2) :
    |actualRestNewtonRenormalizedKernel x y|≤2*‖y‖/‖x‖^2 := by
  let r := ‖x‖
  let d := ‖x-y‖
  have e : |r-d|≤‖y‖ := by
    have W := abs_norm_sub_norm_le x (x-y)
    rwa [sub_sub_cancel] at W
  have b : r/2≤d := by
    have B := (abs_le.mp e).2
    have X : ‖y‖≤r/2 := h
    linarith only [B,X]
  have d0 : 0<d := (half_pos h0).trans_le b
  have rr : 0<r := h0
  have q : d⁻¹-r⁻¹=(r-d)/(d*r) := by field_simp [d0.ne',rr.ne']
  change |d⁻¹-r⁻¹|≤2*‖y‖/r^2
  rw [q,abs_div,abs_of_pos (mul_pos d0 rr)]
  calc
    _≤‖y‖/(d*r) := (div_le_div_iff_of_pos_right (mul_pos d0 rr)).mpr e
    _≤‖y‖/(r^2/2) := div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (by nlinarith only [mul_le_mul_of_nonneg_right b rr.le])
    _=_ := by ring

def actualRestCriticalRemainderPrice (C R : ℝ) : ℝ :=
  C*(2*(volume : Measure SpaceModel).real (closedBall 0 1)+32*Real.pi+8*Real.pi*Real.log (R/2))/R^2

set_option maxHeartbeats 950000 in
theorem actual_rest_critical_same_kernel_subtraction
    (f : SpaceModel→ℝ) (C : ℝ) (H : actualRestCriticalSourceBound f C)
    (x : SpaceModel) (r2 : 2≤‖x‖) :
    let E := fun y=>actualRestNewtonRenormalizedKernel x y*f y
    Integrable E volume ∧ (∫ y,|E y|)≤actualRestCriticalRemainderPrice C ‖x‖ := by
  let r := ‖x‖
  let s := r/2
  let U := closedBall (0:SpaceModel) s
  let E := fun y=>actualRestNewtonRenormalizedKernel x y*f y
  let M := U.indicator actualRestCriticalMomentDensity
  let K := actualRestNewtonNear x s (-1)
  let L := fun y : SpaceModel=>actualRestRadialTail s (-4) ‖y‖
  let G := fun y=>(2*C/r^2)*M y+(16*C/r^4)*K y+(3*C/r)*L y
  have r0 : 0<r := by linarith only [r2]
  have s1 : 1≤s := by unfold s r; linarith only [r2]
  have s0 : 0<s := half_pos r0
  have C0 : 0≤C := H.1
  have IU : MeasurableSet U := isClosed_closedBall.measurableSet
  obtain ⟨MI,MB⟩ := actual_rest_critical_true_truncated_first_moment s s1
  have IM : Integrable M volume := (integrable_indicator_iff IU).mpr MI
  obtain ⟨IK,KV⟩ := actual_rest_Newton_shifted_near_power x s (-1) s0 (by norm_num)
  have IK' : Integrable K volume := IK
  obtain ⟨IL,LV⟩ := actual_rest_true_radial_power_tail_integrable s (-4) s0 (by norm_num)
  have IL' : Integrable L volume := IL
  have GI : Integrable G volume := ((IM.const_mul _).add (IK'.const_mul _)).add (IL'.const_mul _)
  have M0 (y : SpaceModel) : 0≤M y := indicator_nonneg
    (fun z _=>div_nonneg (norm_nonneg z) (by positivity)) y
  have K0 (y : SpaceModel) : 0≤K y := indicator_nonneg
    (fun z _=>Real.rpow_nonneg (norm_nonneg _) _) ‖y-x‖
  have L0 (y : SpaceModel) : 0≤L y := indicator_nonneg
    (fun z _=>Real.rpow_nonneg (norm_nonneg _) _) ‖y‖
  have c1 : 0≤2*C/r^2 := by positivity
  have c2 : 0≤16*C/r^4 := by positivity
  have c3 : 0≤3*C/r := by positivity
  have gBound (y : SpaceModel) : |E y|≤G y := by
    rw [show |E y|=|actualRestNewtonRenormalizedKernel x y| * |f y| by rw [abs_mul]]
    by_cases hy : y∈U
    · have yR : ‖y‖≤s := by simpa only [U,mem_closedBall,dist_zero_right] using hy
      have e := actual_rest_inner_subtracted_kernel_price x y r0 yR
      have kg := mul_le_mul e (H.2.2 y) (abs_nonneg _) (by positivity : 0≤2*‖y‖/r^2)
      have W : (2*‖y‖/r^2)*(C/(1+‖y‖)^4)=(2*C/r^2)*M y := by
        unfold M actualRestCriticalMomentDensity
        rw [indicator_of_mem hy]
        ring
      rw [W] at kg
      exact kg.trans (by
        unfold G
        linarith only [mul_nonneg c2 (K0 y),mul_nonneg c3 (L0 y)])
    · have yR : s<‖y‖ := by simpa only [U,mem_closedBall,dist_zero_right,not_le] using hy
      have yn : 0<‖y‖ := s0.trans yR
      have ft : |f y|≤C*L y := by
        unfold L actualRestRadialTail
        rw [indicator_of_mem (show ‖y‖ ∈ Ioi s from yR)]
        exact actual_rest_critical_source_tail_pointwise f C H y yn
      have fd : |f y|≤16*C/r^4 := by
        refine (H.2.2 y).trans ?_
        have rD : (r/2)^4≤(1+‖y‖)^4 := pow_le_pow_left₀ s0.le (by linarith only [yR]) _
        have V := div_le_div_of_nonneg_left H.1 (pow_pos s0 _) rD
        have V' : C/(r/2)^4=16*C/r^4 := by ring
        exact V.trans_eq V'
      have t : |actualRestNewtonRenormalizedKernel x y|≤‖x-y‖⁻¹+r⁻¹ := by
        unfold actualRestNewtonRenormalizedKernel
        change |‖x-y‖⁻¹-r⁻¹|≤‖x-y‖⁻¹+r⁻¹
        calc
          _≤|‖x-y‖⁻¹|+|r⁻¹| := abs_sub _ _
          _=_ := by rw [abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),abs_of_nonneg (inv_nonneg.mpr r0.le)]
      refine (mul_le_mul_of_nonneg_right t (abs_nonneg _)).trans ?_
      rw [add_mul]
      by_cases near : ‖x-y‖<s
      · have eq : ‖x-y‖⁻¹=K y := by
          by_cases e : y=x
          · subst y
            simp [K,actualRestNewtonNear,graphNewtonNearHolder]
          · have A := actual_rest_Newton_near_power_at_nonzero_point x y s (-1) e
              (by rw [norm_sub_rev]; exact near)
            rw [Real.rpow_neg_one,norm_sub_rev] at A
            exact A.symm
        have fst : ‖x-y‖⁻¹*|f y|≤(16*C/r^4)*K y := by
          rw [eq,mul_comm (16*C/r^4)]
          exact mul_le_mul_of_nonneg_left fd (K0 y)
        have sc : r⁻¹*|f y|≤(3*C/r)*L y := calc
          _≤r⁻¹*(C*L y) := mul_le_mul_of_nonneg_left ft (inv_nonneg.mpr r0.le)
          _=(C/r)*L y := by ring
          _≤_ := mul_le_mul_of_nonneg_right ((div_le_div_iff_of_pos_right r0).mpr (by linarith only [C0])) (L0 y)
        unfold G
        linarith only [fst,sc,mul_nonneg c1 (M0 y)]
      · have dB : ‖x-y‖⁻¹≤2/r := by
          have h : s≤‖x-y‖ := le_of_not_gt near
          have hpos : 0<‖x-y‖ := s0.trans_le h
          have B := (inv_le_inv₀ hpos s0).mpr h
          rw [show s⁻¹=2/r by unfold s; rw [inv_div]] at B
          exact B
        have hU' : (‖x-y‖⁻¹+r⁻¹)*|f y|≤(3*C/r)*L y := by
          have b : ‖x-y‖⁻¹+r⁻¹≤3/r := by
            refine (add_le_add (show ‖x-y‖⁻¹≤2/r from dB) (le_refl r⁻¹)).trans_eq ?_
            ring
          exact (mul_le_mul b ft (abs_nonneg _) (by positivity)).trans_eq (by ring)
        rw [←add_mul]
        unfold G
        linarith only [hU',mul_nonneg c1 (M0 y),mul_nonneg c2 (K0 y)]
  have EM : Measurable E :=
    (((measurable_const.sub measurable_id).norm.inv).sub measurable_const).mul H.2.1
  have EI : Integrable E volume := GI.mono' EM.aestronglyMeasurable
    (ae_of_all _ (fun y=>by simpa only [Real.norm_eq_abs] using gBound y))
  refine ⟨EI,(integral_mono EI.abs GI gBound).trans ?_⟩
  have KM : (∫ y,K y)=(4*Real.pi)*(s^2/2) := by
    norm_num [K,Real.rpow_natCast] at KV ⊢
    exact KV
  have LN : (∫ y,L y)=(4*Real.pi)/s := by
    norm_num [L,Real.rpow_neg_one,div_eq_mul_inv] at LV ⊢
    exact LV
  have MV : (∫ y,M y)≤(volume : Measure SpaceModel).real (closedBall 0 1)+(4*Real.pi)*Real.log s := by
    rw [show (∫ y,M y)=(∫ y in U,actualRestCriticalMomentDensity y) from integral_indicator IU]
    exact MB
  have I12 : Integrable (fun y=>2*C/r^2*M y+16*C/r^4*K y) volume :=
    (IM.const_mul _).add (IK'.const_mul _)
  change (∫ y,2*C/r^2*M y+16*C/r^4*K y+3*C/r*L y)≤_
  rw [integral_add I12 (IL'.const_mul _),
    integral_add (IM.const_mul _) (IK'.const_mul _),integral_const_mul,
    integral_const_mul,integral_const_mul,KM,LN]
  calc
    _≤(2*C/r^2)*(volume.real (closedBall (0:SpaceModel) 1)+4*Real.pi*Real.log s)+
        16*C/r^4*(4*Real.pi*(s^2/2))+3*C/r*(4*Real.pi/s) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left MV c1) (le_refl _)) (le_refl _)
    _=actualRestCriticalRemainderPrice C r := by
      have h : r≠0 := r0.ne'
      have ss : s≠0 := s0.ne'
      unfold actualRestCriticalRemainderPrice
      change _=C*(2*volume.real (closedBall (0:SpaceModel) 1)+32*Real.pi+8*Real.pi*Real.log s)/r^2
      generalize Real.log s=R
      field_simp [h,ss]
      unfold s
      ring

theorem actual_rest_critical_Newton_monopole
    (f : SpaceModel→ℝ) (C : ℝ) (H : actualRestCriticalSourceBound f C) (x : SpaceModel)
    (r2 : 2≤‖x‖) :
    Integrable (fun y=>graphNewtonPotential (x-y)*f y) volume ∧
      |(∫ y,graphNewtonPotential (x-y)*f y)
        -graphNewtonPotential x*(∫ y,f y)|≤graphNewtonScale*actualRestCriticalRemainderPrice C ‖x‖ := by
  let E := fun y=>actualRestNewtonRenormalizedKernel x y*f y
  have fI := actual_rest_critical_source_is_integrable f C H
  obtain ⟨EI,P⟩ := actual_rest_critical_same_kernel_subtraction f C H x r2
  let a := graphNewtonScale
  have a0 : 0≤a := by unfold a graphNewtonScale; positivity
  have eq : (fun y=>graphNewtonPotential (x-y)*f y) =
      (fun y=> (-a)*E y+graphNewtonPotential x*f y) := by
    funext y
    rw [actualNewton_potential_length,actualNewton_potential_length]
    unfold E actualRestNewtonRenormalizedKernel a
    ring
  have I1 : Integrable (fun y=>(-a)*E y) volume := EI.const_mul _
  have I2 : Integrable (fun y=>graphNewtonPotential x*f y) volume := fI.const_mul _
  refine ⟨eq.symm ▸ I1.add I2,?_⟩
  rw [eq,integral_add I1 I2,integral_const_mul,integral_const_mul,add_sub_cancel_right,abs_mul,abs_neg,
    abs_of_nonneg a0]
  have I : |∫ x,E x|≤∫ x,|E x| := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ:=volume) E
  exact mul_le_mul_of_nonneg_left (I.trans P) a0

#print axioms actual_rest_critical_source_is_integrable
#print axioms actual_rest_critical_same_kernel_subtraction
#print axioms actual_rest_critical_Newton_monopole
end
end EMClassification.Tod3.RestNewton