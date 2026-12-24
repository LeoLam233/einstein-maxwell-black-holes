import integration_tod3.RestNewtonActualSameFieldRates
import integration_tod3.RestNewtonActualQuantitativeRates

/-! No derivative is lost in the subcritical Newton improvement:
the genuine first kernel is absolutely integrable against the very
same source O(r^(-2-p)), even when the source itself is not L¹. -/
namespace EMClassification.Tod3.RestNewton
open Set Filter Metric MeasureTheory Tod4
open scoped Topology ContDiff ENNReal
noncomputable section
set_option autoImplicit false

def restGradientSubcriticalPrice (p C s : ℝ) : ℝ :=
  C*s^(-2:ℝ)*((volume : Measure SpaceModel).real (closedBall 0 1)+4*Real.pi*s^(1-p)/(1-p))+
    C*s^(-2-p)*(4*Real.pi*s)+(16*C)*(4*Real.pi*s^(-1-p)/(1+p))

set_option maxHeartbeats 800000 in
theorem actual_rest_subcritical_gradient_same_far_source
    (f : SpaceModel→ℝ) (p C : ℝ) (p0 : 0<p) (p1 : p<1) (C0 : 0≤C)
    (fm : Measurable f) (fB : ∀y,|f y|≤C*actualRestShortSourceDecay p y)
    (x : SpaceModel) (x2 : 2≤‖x‖) (i : Ix3) :
    Integrable (fun y=>graphNewtonGradient (x-y) i*f y) volume ∧
      (∫ y,|graphNewtonGradient (x-y) i*f y|)≤
        graphNewtonScale*restGradientSubcriticalPrice p C (‖x‖/2) := by
  let r := ‖x‖
  let s := r/2
  let U := closedBall (0:SpaceModel) s
  let M := U.indicator (actualRestShortSourceDecay p)
  let N := actualRestNewtonNear x s (-2)
  let L := fun y : SpaceModel=>actualRestRadialTail s (-4-p) ‖y‖
  let a := C*s^(-2:ℝ)
  let b := C*s^(-2-p)
  let c := 16*C
  let G := fun y=>a*M y+b*N y+c*L y
  let F := fun y=>graphNewtonGradient (x-y) i*f y
  have κ : 0≤graphNewtonScale := by unfold graphNewtonScale; positivity
  have s1 : 1≤s := by unfold s r; linarith only [x2]
  have s0 : 0<s := zero_lt_one.trans_le s1
  have nm : (-2:ℝ)-p≤0 := by linarith only [p0]
  have Uc : IsCompact U := isCompact_closedBall _ _
  obtain ⟨Mi,Mb⟩ := actual_rest_subcritical_true_truncated_mass p s p0 p1 s1
  have MI : Integrable M volume := (integrable_indicator_iff Uc.measurableSet).mpr Mi
  obtain ⟨Ni,Nb⟩ := actual_rest_Newton_shifted_near_power x s (-2) s0 (by norm_num)
  obtain ⟨Li,Lb⟩ := actual_rest_true_radial_power_tail_integrable s (-4-p) s0 (by linarith only [p0])
  have NI : Integrable N volume := Ni
  have LI : Integrable L volume := Li
  have GI : Integrable G volume := ((MI.const_mul a).add (NI.const_mul b)).add (LI.const_mul c)
  have ZM (y : SpaceModel) : 0≤M y := indicator_nonneg
    (fun _ _=>Real.rpow_nonneg (by positivity) _) y
  have ZN (y : SpaceModel) : 0≤N y := indicator_nonneg
    (fun _ _=>Real.rpow_nonneg (norm_nonneg _) _) ‖y-x‖
  have ZL (y : SpaceModel) : 0≤L y := indicator_nonneg
    (fun _ _=>Real.rpow_nonneg (norm_nonneg _) _) ‖y‖
  have a0 : 0≤a := by unfold a; positivity
  have b0 : 0≤b := by unfold b; positivity
  have c0 : 0≤c := by unfold c; positivity
  have pB (y : SpaceModel) : ‖x-y‖^(-2:ℝ)*|f y|≤G y := by
    by_cases h : y∈U
    · have yR : ‖y‖≤s := by simpa only [U,mem_closedBall,dist_zero_right] using h
      have E := norm_add_le (x-y) y
      rw [sub_add_cancel] at E
      have d : s≤‖x-y‖ := by
        dsimp [s,r] at yR ⊢
        linarith only [E,yR]
      have k := Real.rpow_le_rpow_of_nonpos s0 d (by norm_num : (-2:ℝ)≤0)
      have H := mul_le_mul k (fB y) (abs_nonneg _) (Real.rpow_nonneg s0.le _)
      have e : s^(-2:ℝ)*(C*actualRestShortSourceDecay p y)=a*M y := by
        unfold a M
        rw [indicator_of_mem h]
        ring
      exact (H.trans_eq e).trans (by
        unfold G
        linarith only [mul_nonneg b0 (ZN y),mul_nonneg c0 (ZL y)])
    · have yR : s<‖y‖ := by simpa only [U,mem_closedBall,dist_zero_right,not_le] using h
      have y0 : 0<‖y‖ := s0.trans yR
      have v : |f y|≤b := (fB y).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos s0 (by linarith only [yR]) nm) C0)
      by_cases n : ‖x-y‖<s
      · have No : N y=‖x-y‖^(-2:ℝ) := by
          by_cases z : y=x
          · subst y
            simp [N,actualRestNewtonNear,graphNewtonNearHolder,Real.zero_rpow (by norm_num : (-2:ℝ)≠0)]
          · have J := actual_rest_Newton_near_power_at_nonzero_point x y s (-2) z
              (by rw [norm_sub_rev]; exact n)
            rwa [norm_sub_rev] at J
        have P : ‖x-y‖^(-2:ℝ)*|f y|≤b*N y := by
          rw [←No,mul_comm b]
          exact mul_le_mul_of_nonneg_left v (ZN y)
        exact P.trans (by unfold G; linarith only [mul_nonneg a0 (ZM y),mul_nonneg c0 (ZL y)])
      · have H : s≤‖x-y‖ := le_of_not_gt n
        have T := norm_add_le x (y-x)
        rw [add_comm x (y-x),sub_add_cancel,norm_sub_rev y x] at T
        have B : ‖y‖/4≤‖x-y‖ := by
          unfold s r at H
          linarith only [T,H,norm_nonneg (x-y)]
        have k := Real.rpow_le_rpow_of_nonpos (by positivity : 0<‖y‖/4) B
          (by norm_num : (-2:ℝ)≤0)
        have e : (‖y‖/4)^(-2:ℝ)=16*‖y‖^(-2:ℝ) := by
          rw [Real.div_rpow y0.le (by norm_num : (0:ℝ)≤4),
            show (4:ℝ)^(-2:ℝ)=1/16 by
              rw [show (-2:ℝ)= -(↑(2:ℕ):ℝ) by norm_num,Real.rpow_neg (by norm_num : (0:ℝ)≤4),
                Real.rpow_natCast]
              norm_num]
          ring
        rw [e] at k
        have f0 := (fB y).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos y0 (by linarith) nm) C0)
        have e0 : L y=‖y‖^(-4-p) := indicator_of_mem yR _
        have P : ‖x-y‖^(-2:ℝ)*|f y|≤c*L y := calc
          _≤(16*‖y‖^(-2:ℝ))*(C*‖y‖^(-2-p)) :=
            mul_le_mul k f0 (abs_nonneg _) (by positivity)
          _=c*(‖y‖^(-2:ℝ)*‖y‖^(-2-p)) := by unfold c; ring
          _=_ := by rw [e0,←Real.rpow_add y0,show (-2:ℝ)+(-2-p)= -4-p by ring]
        exact P.trans (by unfold G; linarith only [mul_nonneg a0 (ZM y),mul_nonneg b0 (ZN y)])
  have Fm : Measurable F := ((actual_rest_weighted_Newton_gradient_measurable i).comp
    (measurable_const.sub measurable_id)).mul fm
  have fG (y : SpaceModel) : |F y|≤graphNewtonScale*G y := by
    change |graphNewtonGradient (x-y) i*f y|≤_
    rw [abs_mul]
    exact ((mul_le_mul_of_nonneg_right (actual_rest_Newton_gradient_size (x-y) i) (abs_nonneg _)).trans_eq
      (mul_assoc _ _ _)).trans (mul_le_mul_of_nonneg_left (pB y) κ)
  have FI : Integrable F volume := (GI.const_mul _).mono' Fm.aestronglyMeasurable
    (ae_of_all _ (fun y=>by simpa only [Real.norm_eq_abs] using fG y))
  refine ⟨FI,(integral_mono FI.abs (GI.const_mul _) fG).trans ?_⟩
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ κ
  have I12 : Integrable (fun y=>a*M y+b*N y) volume := (MI.const_mul _).add (NI.const_mul _)
  have mc : (∫ y,M y)≤(volume : Measure SpaceModel).real (closedBall 0 1)+4*Real.pi*s^(1-p)/(1-p) := by
    unfold M
    rw [integral_indicator Uc.measurableSet]
    exact Mb
  have nc : (∫ y,N y)=4*Real.pi*s := by
    simpa only [N,show (-2:ℝ)+3=1 by norm_num,Real.rpow_one,div_one] using Nb
  have lc : (∫ y,L y)=4*Real.pi*s^(-1-p)/(1+p) := by
    simpa only [L,show (-4:ℝ)-p+3= -1-p by ring,show -((-1:ℝ)-p)=1+p by ring] using Lb
  change (∫ y,a*M y+b*N y+c*L y)≤_
  rw [integral_add I12 (LI.const_mul _),integral_add (MI.const_mul _) (NI.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,nc,lc]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left mc a0) (le_refl _)) (le_refl _)

theorem actual_rest_same_field_subcritical_gradient_gain
    (W : SpaceModel→ℝ) (b C p A : ℝ) (init : actualRestInitialJets W b C)
    (p0 : 0<p) (p1 : p<1) (A0 : 0≤A)
    (Hs : ∀y,|graphCoreLaplacian W y|≤A*actualRestShortSourceDecay p y)
    (x : SpaceModel) (r2 : 2≤‖x‖) (i : Ix3) :
    |graphDir (endUnitAxis i) W x|≤graphNewtonScale*restGradientSubcriticalPrice p A (‖x‖/2) := by
  let f := graphCoreLaplacian W
  rcases init with ⟨b0,C0,hw,w0,d0⟩
  have fm : Measurable f := by
    unfold f graphCoreLaplacian
    simp only [Fin.sum_univ_three]
    exact (((graphCoreHessian_smooth W hw 0 0).continuous.measurable.add
      (graphCoreHessian_smooth W hw 1 1).continuous.measurable).add
      (graphCoreHessian_smooth W hw 2 2).continuous.measurable)
  obtain ⟨I,price⟩ := actual_rest_subcritical_gradient_same_far_source f p A p0 p1 A0 fm Hs x r2 i
  have R := actual_rest_gradient_from_same_Laplacian W x i b C b0 C0 hw w0 d0 I
  have H : |∫ y,graphNewtonGradient (x-y) i*f y|≤∫ y,|graphNewtonGradient (x-y) i*f y| := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ:=volume)
      (fun y=>graphNewtonGradient (x-y) i*f y)
  change (∫ y,graphNewtonGradient (x-y) i*f y)=graphDir (endUnitAxis i) W x at R
  rw [R] at H
  exact H.trans price

#print axioms actual_rest_subcritical_gradient_same_far_source
#print axioms actual_rest_same_field_subcritical_gradient_gain
end
end EMClassification.Tod3.RestNewton
