import integration_tod3.SpinActualOuterSameRadialDerivative
import integration_tod3.PairedFluxActualStrongOuterMaxwellPrice
import integration_tod3.SpinDiracRayFactor

/-! Actual signed radial Maxwell coefficient and the integrable
logarithmic error used by C30R's cylinder integrating factor.
The graph speed can still have the weaker squared price η² here. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 RestHarmonic RestNewton SpinClifford PairedGeometry SwitchedFlux
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 16000000

theorem actual_outer_dot_price_from_true_frame_squares
    (u v : V3) (U V : ℝ) (U₀ : 0≤U) (V₀ : 0≤V)
    (ud : sq3 u≤U^2) (vd : sq3 v≤V^2) : |dot3 u v|≤3*U*V := by
  have bd (w : V3) (B : ℝ) (B₀ : 0≤B) (W : sq3 w≤B^2) (i : Ix3) : |w i|≤B := by
    rw [←Real.sqrt_sq_eq_abs,←Real.sqrt_sq B₀]
    exact Real.sqrt_le_sqrt ((actual_outer_sq3_component_le w i).trans W)
  rw [show dot3 u v=∑ i : Ix3,u i*v i by simp [dot3,Fin.sum_univ_three]]
  calc
    _≤∑ i : Ix3,|u i*v i| := Finset.abs_sum_le_sum_abs _ _
    _≤∑ _i : Ix3,U*V := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (bd u U U₀ ud i) (bd v V V₀ vd i) (abs_nonneg _) U₀
    _=_ := by simp [Finset.sum_const,nsmul_eq_mul,mul_assoc]

theorem actual_outer_signed_E_radial_log_price_with_weak_shift
    (h : SpatialCov2) (x θ : SpaceModel) (P : SpaceModel→ℝ)
    (S : ActualPairSlot) (E X db da dj : V3) (b r l A D H T K η : ℝ)
    (sy : ∀ i j,h x i j=h x j i)
    (po : ∀ v : V3,v≠0→0<spinPhysicalQuadratic (h x) v)
    (r₀ : 0<r) (l₀ : 0≤l) (_A₀ : 0≤A) (D₀ : 0≤D) (H₁ : 1≤H) (T₀ : 0≤T)
    (η₀ : 0≤η) (η₁ : η≤1/2)
    (radius : r/2≤S.n) (lapse : |S.n-r|≤D*l)
    (θB : ∀ i : Ix3,|θ i|≤1) (θS : sq3 θ.ofLp=1)
    (Pcart : ∀ i,|graphDir (endUnitAxis i) P x-θ i|≤A*l/r)
    (hb : sq3 ((actualSpinCoframe (h x)).mulVec (r • θ.ofLp))≤T^2)
    (rows : actualNativeFrameD h P x=S.n • E-cross3 X S.magnetic ∧
      db=(-S.n) • S.magnetic-cross3 X E ∧
      da=S.n • S.E₁-cross3 X S.B₁ ∧ dj=(-S.n) • S.B₁-cross3 X S.E₁)
    (xb : sq3 (S.n⁻¹ • X)≤η^2)
    (dp : sq3 (S.n⁻¹ • actualNativeFrameD h P x)≤H^2)
    (dbb : sq3 (S.n⁻¹ • db)≤η^2)
    (dab : sq3 (S.n⁻¹ • da)≤η^4) (djb : sq3 (S.n⁻¹ • dj)≤η^4)
    (aB : |S.a|≤H) (jB : |S.j|≤H) (rb : |b/S.m|≤η)
    (ηrate : η^2≤K*l/r) :
    let F := EStar S E b-(1/2:ℝ) • cross3 X S.c
    let W := (actualSpinCoframe (h x)).mulVec (r • θ.ofLp)
    |dot3 F W-1|≤(96*H*T*K+6*A+2*D)*l/r := by
  intro F W
  have np : 0<S.n := (half_pos r₀).trans_le radius
  have H₀ : 0≤H := zero_le_one.trans H₁
  have eQ := actual_outer_true_signed_E_error_same_Maxwell_price S E X
    (actualNativeFrameD h P x) db da dj b η H η₀ η₁ H₁ np rows xb dp dbb dab djb
    aB jB rb 1 (by norm_num)
  let V := S.n⁻¹ • actualNativeFrameD h P x
  have fQ : sq3 (F-V)≤(32*H*η^2)^2 := by
    have Y := mul_nonneg (sq_nonneg H) (show (0:ℝ)≤η^4 by positivity)
    exact eQ.trans (by nlinarith only [Y])
  have Wq := actual_outer_dot_price_from_true_frame_squares (F-V) W
    (32*H*η^2) T (by positivity) T₀ fQ hb
  have Wb : |dot3 (F-V) W|≤96*H*T*(K*l/r) := by
    refine Wq.trans ?_
    have N := mul_le_mul_of_nonneg_left ηrate (by positivity : 0≤96*H*T)
    nlinarith only [N]
  have cart : |dot3 (fun i=>graphDir (endUnitAxis i) P x) θ.ofLp-1|≤3*(A*l/r) := by
    have R : dot3 (fun i=>graphDir (endUnitAxis i) P x) θ.ofLp-1=
        ∑ i : Ix3,(graphDir (endUnitAxis i) P x-θ i)*θ i := by
      simp only [sq3,dot3] at θS
      simp only [dot3,sub_mul,Finset.sum_sub_distrib,Fin.sum_univ_three,θS]
    rw [R]
    calc
      _≤∑ i : Ix3,|(graphDir (endUnitAxis i) P x-θ i)*θ i| := Finset.abs_sum_le_sum_abs _ _
      _≤∑ _i : Ix3,A*l/r := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (θB i)).trans (Pcart i)
      _=_ := by simp [Finset.sum_const,nsmul_eq_mul]
  have rn : 0<r/S.n := div_pos r₀ np
  have n2 : |r/S.n|≤2 := by
    rw [abs_of_pos rn]
    exact (div_le_iff₀ np).mpr (by linarith only [radius])
  have n1 : |r/S.n-1|≤2*D*l/r := by
    rw [show r/S.n-1=(r-S.n)/S.n by field_simp [np.ne'],abs_div,abs_of_pos np,abs_sub_comm r S.n]
    refine (div_le_div_of_nonneg_right lapse np.le).trans ?_
    have R : (D*l)/S.n≤(D*l)/(r/2) := div_le_div_of_nonneg_left (mul_nonneg D₀ l₀) (half_pos r₀) radius
    exact R.trans_eq (by ring)
  have pQ : |dot3 V W-1|≤(6*A+2*D)*l/r := by
    rw [show dot3 V W=(r/S.n)*dot3 (fun i=>graphDir (endUnitAxis i) P x) θ.ofLp from
      actual_spin_radial_native_normalized_same_cartesian h P x θ r S.n sy po]
    rw [show r/S.n*dot3 (fun i=>graphDir (endUnitAxis i) P x) θ.ofLp-1=
      (r/S.n)*(dot3 (fun i=>graphDir (endUnitAxis i) P x) θ.ofLp-1)+(r/S.n-1) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    exact (add_le_add (mul_le_mul n2 cart (abs_nonneg _) (by norm_num)) n1).trans_eq (by ring)
  have R : dot3 F W-1=dot3 (F-V) W+(dot3 V W-1) := by
    rw [show dot3 (F-V) W=dot3 F W-dot3 V W by
      unfold dot3
      simp only [Pi.sub_apply,sub_mul]
      ring]
    ring
  rw [R]
  exact (abs_add_le _ _).trans ((add_le_add Wb pQ).trans_eq (by ring))

theorem actual_log_cylinder_signed_error_has_uniform_integral
    (E : ℝ→ℝ) (Ec : Continuous E) (s₀ K : ℝ) (_s₀pos : 0≤s₀) (K₀ : 0≤K)
    (price : ∀ s≥s₀,|E s-1|≤K*((1+Real.log (Real.exp s))/Real.exp s)) :
    IntegrableOn (fun t=>E t-1) (Ici s₀) ∧
      (∫ t in Ici s₀,|E t-1|)≤4*K*Real.exp (-s₀/2) := by
  let major : ℝ→ℝ := fun t=>2*K*Real.exp ((-1/2:ℝ)*t)
  have M : IntegrableOn major (Ioi s₀) :=
    (integrableOn_exp_mul_Ioi (show (-1/2:ℝ)<0 by norm_num) s₀).const_mul (2*K)
  have eqm : (volume : Measure ℝ).restrict (Ici s₀)=(volume : Measure ℝ).restrict (Ioi s₀) :=
    Measure.restrict_congr_set Ioi_ae_eq_Ici.symm
  have b (t : ℝ) (ht : t∈Ioi s₀) : |E t-1|≤major t := by
    have P := price t ht.le
    rw [Real.log_exp] at P
    have L : 1+t≤2*Real.exp (t/2) := by
      have Q := Real.add_one_le_exp (t/2)
      linarith only [Q]
    refine P.trans ?_
    unfold major
    have R : (2*Real.exp (t/2))/(Real.exp t)=2*Real.exp ((-1/2:ℝ)*t) := by
      rw [mul_div_assoc,←Real.exp_sub]
      congr 2
      ring
    calc
      _≤K*((2*Real.exp (t/2))/Real.exp t) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right L (Real.exp_pos t).le) K₀
      _=_ := by rw [R]; ring
  have ae : ∀ᵐ t ∂volume.restrict (Ioi s₀),|E t-1|≤major t :=
    (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall b)
  have ef : IntegrableOn (fun t=>E t-1) (Ioi s₀) :=
    M.mono' (Ec.sub continuous_const).aestronglyMeasurable
      (ae.mono fun t h=>by simpa only [Real.norm_eq_abs] using h)
  refine ⟨?_,?_⟩
  · change Integrable (fun t=>E t-1) (volume.restrict (Ici s₀))
    rw [eqm]
    exact ef
  rw [eqm]
  refine (integral_mono_ae ef.abs M ae).trans_eq ?_
  unfold major
  rw [integral_const_mul,integral_exp_mul_Ioi (show (-1/2:ℝ)<0 by norm_num)]
  rw [show (-1/2:ℝ)*s₀= -s₀/2 by ring]
  ring

#print axioms actual_outer_dot_price_from_true_frame_squares
#print axioms actual_outer_signed_E_radial_log_price_with_weak_shift
#print axioms actual_log_cylinder_signed_error_has_uniform_integral
end
end EMClassification.Tod3.SpinEnd
