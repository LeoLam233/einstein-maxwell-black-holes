import integration_tod3.RestNewtonActualRadialMoments
import integration_tod3.RestNewtonActualNearCriticalMoment
import TOD4_SCHAUDER_NEWTON_ACTUAL_CONVOLUTION_R3

/-! Subcritical same-source renormalized Newton gain on the
true Euclidean far chart. For a source O(r^(-2-p)), 0<p<1,
the actual convolution is absolutely convergent and O(r^-p);
no source integrability at infinity is falsely required here. -/
namespace EMClassification.Tod3.RestNewton
open Set Filter Function Metric MeasureTheory Tod4
open scoped Topology ContDiff ENNReal
noncomputable section
set_option autoImplicit false

def actualRestShortSourceDecay (p : ℝ) (y : SpaceModel) : ℝ :=
  (1+‖y‖)^(-2-p)

def actualRestNewtonSubcriticalPrice (p C s : ℝ) : ℝ :=
  C/s*((volume : Measure SpaceModel).real (closedBall 0 1)+4*Real.pi*s^(1-p)/(1-p))+
    C*s^(-2-p)*((4*Real.pi)*(s^2/2))+
    (4*C)*((4*Real.pi)*s^(-p)/p)

theorem actual_rest_subcritical_true_truncated_mass (p s : ℝ) (p0 : 0<p) (p1 : p<1)
    (s1 : 1≤s) :
    IntegrableOn (actualRestShortSourceDecay p) (closedBall (0:SpaceModel) s) volume ∧
    (∫ y in closedBall (0:SpaceModel) s,actualRestShortSourceDecay p y)≤
      (volume : Measure SpaceModel).real (closedBall 0 1)+4*Real.pi*s^(1-p)/(1-p) := by
  let U := closedBall (0:SpaceModel) 1
  let K := closedBall (0:SpaceModel) s
  let J := actualRestRadialAnnulus 1 s
  let V := fun y : SpaceModel=>‖y‖^(-2-p)
  let Q := U.indicator (fun _ : SpaceModel=>(1:ℝ))+J.indicator V
  have F : Continuous (actualRestShortSourceDecay p) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    unfold actualRestShortSourceDecay
    exact ((continuous_const.add continuous_norm).continuousAt.rpow_const
      (Or.inl (by positivity : (1+‖y‖:ℝ)≠0)))
  have I : IntegrableOn (actualRestShortSourceDecay p) K volume :=
    F.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have Uc : IsCompact U := isCompact_closedBall _ _
  have Jc : IsCompact J := Recovery.actual_MP_closed_annulus_is_compact 0 1 s
  have U1 : Integrable (U.indicator (fun _=>(1:ℝ))) volume :=
    (integrable_indicator_iff Uc.measurableSet).mpr (integrableOn_const Uc.measure_lt_top.ne)
  have J1 : Integrable (J.indicator V) volume :=
    (integrable_indicator_iff Jc.measurableSet).mpr
      ((actual_rest_radial_power_continuous_on_annulus 1 s (-2-p) zero_lt_one).integrableOn_compact Jc)
  have QI : Integrable Q volume := U1.add J1
  have Q0 (y : SpaceModel) : 0≤Q y :=
    add_nonneg (indicator_nonneg (fun _ _=>zero_le_one) y)
      (indicator_nonneg (fun z _=>Real.rpow_nonneg (norm_nonneg _) _) y)
  have pp : (-2:ℝ)-p≤0 := by linarith only [p0]
  have budget (y : SpaceModel) (hy : y∈K) : actualRestShortSourceDecay p y≤Q y := by
    have yr : ‖y‖≤s := by simpa only [K,mem_closedBall,dist_zero_right] using hy
    by_cases hy1 : ‖y‖≤1
    · have M := Real.rpow_le_rpow_of_nonpos (show (0:ℝ)<1 by norm_num)
        (show (1:ℝ)≤1+‖y‖ by linarith only [norm_nonneg y]) pp
      rw [Real.one_rpow] at M
      have w : y∈U := by simpa only [U,mem_closedBall,dist_zero_right] using hy1
      exact M.trans (by
        unfold Q
        rw [Pi.add_apply,indicator_of_mem w]
        exact le_add_of_nonneg_right (indicator_nonneg (fun z _=>Real.rpow_nonneg (norm_nonneg z) _) y))
    · have y1 : 1<‖y‖ := lt_of_not_ge hy1
      have y0 : 0<‖y‖ := zero_lt_one.trans y1
      have Jm : y∈J := (actual_rest_radial_annulus_mem y 1 s).mpr ⟨y1.le,yr⟩
      have M := Real.rpow_le_rpow_of_nonpos y0 (show ‖y‖≤1+‖y‖ by linarith) pp
      exact M.trans (by
        unfold Q
        rw [Pi.add_apply,indicator_of_mem Jm]
        exact le_add_of_nonneg_left (indicator_nonneg (fun _ _=>zero_le_one) y))
  refine ⟨I,?_⟩
  calc
    _≤∫ y in K,Q y := integral_mono_ae I QI.integrableOn
      ((ae_restrict_mem (μ:=volume) isClosed_closedBall.measurableSet).mono budget)
    _≤∫ y,Q y := calc
      _≤∫ y in (univ:Set SpaceModel),Q y :=
        setIntegral_mono_set QI.integrableOn (Eventually.of_forall Q0)
          (Eventually.of_forall (fun _ _=>mem_univ _))
      _=_ := setIntegral_univ
    _≤_ := by
      change (∫ y,U.indicator (fun _ : SpaceModel=>(1:ℝ)) y+J.indicator V y)≤_
      rw [integral_add U1 J1,integral_indicator Uc.measurableSet,integral_indicator Jc.measurableSet,
        integral_const,smul_eq_mul,mul_one,
        actual_rest_radial_power_in_true_annular_measure 1 s (-2-p) zero_lt_one]
      simp only [U,Measure.real,Measure.restrict_apply_univ]
      have E : 2+(-2-p)= -p := by ring
      rw [E,actual_rest_radial_power_interval_primitive 1 s (-p) zero_lt_one s1 (by linarith only [p1]),
        show -p+1=1-p by ring,Real.one_rpow]
      have B : 0≤(1:ℝ)/(1-p) := by positivity
      have P := mul_le_mul_of_nonneg_left (sub_le_self (s^(1-p)/(1-p)) B) (by positivity : 0≤4*Real.pi)
      simpa only [mul_div_assoc,Measure.real] using add_le_add (le_refl (volume.real (closedBall (0:SpaceModel) 1))) P

set_option maxHeartbeats 950000 in
theorem actual_rest_subcritical_Newton_same_far_source
    (f : SpaceModel→ℝ) (p C : ℝ) (p0 : 0<p) (p1 : p<1) (C0 : 0≤C)
    (fm : Measurable f) (price : ∀ y,|f y|≤C*actualRestShortSourceDecay p y)
    (x : SpaceModel) (r2 : 2≤‖x‖) :
    Integrable (fun y=>graphNewtonPotential (x-y)*f y) volume ∧
      (∫ y,|graphNewtonPotential (x-y)*f y|)≤
        graphNewtonScale*actualRestNewtonSubcriticalPrice p C (‖x‖/2) := by
  let r := ‖x‖
  let s := r/2
  let U := closedBall (0:SpaceModel) s
  let F := fun y=>‖x-y‖⁻¹*f y
  let M := U.indicator (actualRestShortSourceDecay p)
  let N := actualRestNewtonNear x s (-1)
  let L := fun y : SpaceModel=>actualRestRadialTail s (-3-p) ‖y‖
  let B := fun y=>(C/s)*M y+(C*s^(-2-p))*N y+(4*C)*L y
  have sc : 1≤s := by unfold s r; linarith only [r2]
  have s0 : 0<s := zero_lt_one.trans_le sc
  have pp : (-2:ℝ)-p≤0 := by linarith only [p0]
  have r0 : 0<r := by linarith only [r2]
  obtain ⟨MI,MB⟩ := actual_rest_subcritical_true_truncated_mass p s p0 p1 sc
  have Um : MeasurableSet U := isClosed_closedBall.measurableSet
  have M1 : Integrable M volume := (integrable_indicator_iff Um).mpr MI
  obtain ⟨N1,NB⟩ := actual_rest_Newton_shifted_near_power x s (-1) s0 (by norm_num)
  obtain ⟨L1,LB⟩ := actual_rest_true_radial_power_tail_integrable s (-3-p) s0 (by linarith only [p0])
  have BI : Integrable B volume := ((M1.const_mul _).add (N1.const_mul _)).add (L1.const_mul _)
  have M0 (y : SpaceModel) : 0≤M y := indicator_nonneg (fun _ _=>Real.rpow_nonneg (by positivity) _) y
  have N0 (y : SpaceModel) : 0≤N y := indicator_nonneg (fun z _=>Real.rpow_nonneg (norm_nonneg _) _) ‖y-x‖
  have L0 (y : SpaceModel) : 0≤L y := indicator_nonneg (fun z _=>Real.rpow_nonneg (norm_nonneg _) _) ‖y‖
  have b0 : 0≤C/s := by positivity
  have b1 : 0≤C*s^(-2-p) := by positivity
  have gBound (y : SpaceModel) : |F y|≤B y := by
    have P : |F y|=‖x-y‖⁻¹ * |f y| := by
      unfold F
      rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    rw [P]
    by_cases u : y∈U
    · have uR : ‖y‖≤s := by simpa only [U,mem_closedBall,dist_zero_right] using u
      have d : s≤‖x-y‖ := by
        have N := norm_add_le (x-y) y
        rw [sub_add_cancel] at N
        unfold s r at uR ⊢
        linarith only [uR,N]
      have Y : ‖x-y‖⁻¹≤s⁻¹ := (inv_le_inv₀ (s0.trans_le d) s0).mpr d
      have E : s⁻¹*(C*actualRestShortSourceDecay p y)=(C/s)*M y := by
        unfold M
        rw [indicator_of_mem u]
        ring
      have V := (mul_le_mul Y (price y) (abs_nonneg _) (inv_nonneg.mpr s0.le)).trans_eq E
      exact V.trans (by unfold B; linarith only [mul_nonneg b1 (N0 y),mul_nonneg (by positivity : 0≤4*C) (L0 y)])
    · have S : s<‖y‖ := by simpa only [U,mem_closedBall,dist_zero_right,not_le] using u
      have yf : 0<‖y‖ := s0.trans S
      have sPrice : |f y|≤C*s^(-2-p) := (price y).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos s0 (by linarith only [S,norm_nonneg y]) pp) C0)
      by_cases v : ‖x-y‖<s
      · have hX : ‖x-y‖⁻¹=N y := by
          by_cases e : y=x
          · subst y
            simp [N,actualRestNewtonNear,graphNewtonNearHolder]
          · have E := actual_rest_Newton_near_power_at_nonzero_point x y s (-1) e
              (by rwa [norm_sub_rev])
            rw [Real.rpow_neg_one,norm_sub_rev] at E
            exact E.symm
        rw [hX]
        have B0 := mul_le_mul_of_nonneg_left sPrice (N0 y)
        rw [mul_comm (N y) (C*s^(-2-p))] at B0
        exact B0.trans (by unfold B; linarith only [mul_nonneg b0 (M0 y),mul_nonneg (by positivity : 0≤4*C) (L0 y)])
      · have D : s≤‖x-y‖ := le_of_not_gt v
        have d0 := s0.trans_le D
        have step : ‖y‖≤4*‖x-y‖ := by
          have H := norm_add_le x (y-x)
          rw [add_comm x (y-x),sub_add_cancel,norm_sub_rev y x] at H
          unfold s r at D
          linarith only [D,H,norm_nonneg (x-y)]
        have k : ‖x-y‖⁻¹≤4/‖y‖ := by
          rw [←one_div]
          exact (div_le_div_iff₀ d0 yf).mpr (by simpa only [one_mul] using step)
        have fY : |f y|≤C*‖y‖^(-2-p) := (price y).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos yf (by linarith) pp) C0)
        have E : (4/‖y‖)*(C*‖y‖^(-2-p))=(4*C)*L y := by
          unfold L actualRestRadialTail
          rw [indicator_of_mem (show ‖y‖∈Ioi s from S),div_eq_mul_inv,←Real.rpow_neg_one]
          calc
            _=(4*C)*(‖y‖^(-1:ℝ)*‖y‖^(-2-p)) := by ring
            _=_ := by rw [←Real.rpow_add yf,show (-1:ℝ)+(-2-p)= -3-p by ring]
        have H := (mul_le_mul k fY (abs_nonneg _) (by positivity : 0≤4/‖y‖)).trans_eq E
        exact H.trans (by unfold B; linarith only [mul_nonneg b0 (M0 y),mul_nonneg b1 (N0 y)])
  have Fm : Measurable F := (measurable_const.sub measurable_id).norm.inv.mul fm
  have FI : Integrable F volume := BI.mono' Fm.aestronglyMeasurable
    (ae_of_all _ (fun y=>by simpa only [Real.norm_eq_abs] using gBound y))
  have a0 : 0≤graphNewtonScale := by unfold graphNewtonScale; positivity
  have eq : (fun y=>graphNewtonPotential (x-y)*f y)=(fun y=>(-graphNewtonScale)*F y) := by
    funext y
    rw [actualNewton_potential_length]
    unfold F
    ring
  rw [eq]
  refine ⟨FI.const_mul _,?_⟩
  have absEq : (fun y=>|graphNewtonPotential (x-y)*f y|)=(fun y=>graphNewtonScale*|F y|) := by
    funext y
    have e := congrFun eq y
    change graphNewtonPotential (x-y)*f y=(-graphNewtonScale)*F y at e
    rw [e,abs_mul,abs_neg,abs_of_nonneg a0]
  rw [absEq,integral_const_mul]
  refine mul_le_mul_of_nonneg_left ((integral_mono FI.abs BI gBound).trans ?_) a0
  have NV : (∫ y,N y)=(4*Real.pi)*(s^2/2) := by
    simpa only [N,show (-1:ℝ)+3=2 by norm_num,Real.rpow_two] using NB
  have LV : (∫ y,L y)=(4*Real.pi)*s^(-p)/p := by
    simpa only [L,show (-3:ℝ)-p+3= -p by ring,neg_neg] using LB
  have A : (∫ y,M y)≤(volume : Measure SpaceModel).real (closedBall 0 1)+4*Real.pi*s^(1-p)/(1-p) := by
    unfold M
    rw [integral_indicator Um]
    exact MB
  have I12 : Integrable (fun y=>C/s*M y+C*s^(-2-p)*N y) volume :=
    (M1.const_mul _).add (N1.const_mul _)
  change (∫ y,C/s*M y+C*s^(-2-p)*N y+4*C*L y)≤_
  rw [integral_add I12 (L1.const_mul _),
    integral_add (M1.const_mul _) (N1.const_mul _),integral_const_mul,integral_const_mul,
    integral_const_mul,NV,LV]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left A b0) (le_refl _)) (le_refl _)

#print axioms actual_rest_subcritical_true_truncated_mass
#print axioms actual_rest_subcritical_Newton_same_far_source
end
end EMClassification.Tod3.RestNewton