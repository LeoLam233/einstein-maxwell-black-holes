import integration_tod3.RestActualTwistCriticalAssembly
import integration_tod3.RestActualBothChargeCyclicPrice
import integration_tod3.RestActualFarMaxwellRecovery

namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Tod4 RestNewton ChartCovariance
open scoped Topology BigOperators ContDiff Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

theorem rest_actual_far_volume_defect_from_true_Zeroth_metric :
    ∃ δ>0,∃ K≥0,
      ∀ G∈closedBall originalRestFlatMetric δ,
        |Real.sqrt (-G.det)-1|≤K*‖G-originalRestFlatMetric‖ ∧ 1/2≤Real.sqrt (-G.det) := by
  let a (_ : Unit) (G : RestMetricMatrix) := Real.sqrt (-G.det)
  have eta : originalRestFlatMetric∈restTimelikeCoefficientDomain := by
    rw [←rest_actual_eta_equals_original_flat]
    exact rest_actual_eta_is_timelike
  have η : Real.sqrt (-originalRestFlatMetric.det)=1 := by
    rw [←rest_actual_eta_equals_original_flat,ηLorentzFour_det,neg_neg,Real.sqrt_one]
  obtain ⟨R,R0,K,K0,_D,_S,J⟩ := rest_actual_finite_smooth_coefficients_uniform
    _ restTimelikeCoefficientDomain_open a (fun _=>restTimelike_volume_smooth) _ eta
  let δ := min R (1/(2*(K+1)))
  have δ0 : 0<δ := lt_min R0 (by positivity)
  have base : originalRestFlatMetric∈closedBall originalRestFlatMetric R := mem_closedBall_self R0.le
  refine ⟨δ,δ0,K,K0,fun G hG=>?_⟩
  have E := J () G (closedBall_subset_closedBall (min_le_left _ _) hG) _ base
  change |Real.sqrt (-G.det)-Real.sqrt (-originalRestFlatMetric.det)|≤_ at E
  rw [η] at E
  refine ⟨E,?_⟩
  have W : ‖G-originalRestFlatMetric‖≤δ := by
    simpa only [mem_closedBall,dist_eq_norm] using hG
  have B : K*‖G-originalRestFlatMetric‖≤1/2 := calc
    _≤(K+1)*‖G-originalRestFlatMetric‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _≤(K+1)*(1/(2*(K+1))) :=
      mul_le_mul_of_nonneg_left (W.trans (min_le_right _ _)) (by positivity)
    _=_ := by field_simp [show K+1≠0 by positivity]
  linarith only [(abs_le.mp (E.trans B)).1]

theorem rest_actual_far_two_physical_Faraday_and_dual_rates
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S)
    (tail : ∀ x : SpaceModel,S<‖x‖ → restTimeWrittenSlice τ x∈V) :
    ∃ R≥1,∃ K≥0,∀ x : SpaceModel,R<‖x‖→
      let z := restTimeWrittenSlice τ x
      let F := C.faraday
      let B := restWrittenSignedDual C.orientation C.metric F
      let ρ := Real.sqrt (-(C.metric z).det)
      (∀ a b,|restWrittenMetricInv C.metric z a b|≤K) ∧
      (∀ a b,|restWrittenMetricInv C.metric z a b-originalRestFlatMetric a b|≤K/‖x‖) ∧
      ρ≤K ∧ |ρ-1|≤K/‖x‖ ∧
      restMaxwellAllSlotSize (F z)≤K/‖x‖^2 ∧ restMaxwellAllSlotSize (B z)≤K/‖x‖^2 := by
  obtain ⟨A,A0,P⟩ := rest_actual_critical_native_state_has_common_pure_C1 L
  obtain ⟨δ₁,δ₁0,M,M0,Box⟩ := rest_actual_near_flat_inverse_and_volume_are_uniform
  obtain ⟨δ₂,δ₂0,N,N0,density⟩ := rest_actual_far_volume_defect_from_true_Zeroth_metric
  let δ := min δ₁ δ₂
  have δ0 : 0<δ := lt_min δ₁0 δ₂0
  let R := max (max (2*L.radius) 1) (max S (max (A/δ) (512*M*A*(M+1))))
  have R1 : 1≤R := (le_max_right _ _).trans (le_max_left _ _)
  let K := M+16*M*A+N*A+1536*A
  have K0 : 0≤K := by unfold K; positivity
  refine ⟨R,R1,K,K0,?_⟩
  intro x hx
  let r := ‖x‖
  let z := restTimeWrittenSlice τ x
  let g := C.metric
  let F := C.faraday
  let σ := C.orientation
  let B := restWrittenSignedDual σ g F
  let ρ := Real.sqrt (-(g z).det)
  have r0 : 0<r := zero_lt_one.trans_le (R1.trans hx.le)
  have rP : max (2*L.radius) 1<r := (le_max_left _ _).trans_lt hx
  have zV : z∈V := tail _ (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hx)
  have Mδ : A/r≤δ := by
    apply (div_le_iff₀ r0).mpr
    have H : A/δ≤r := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx.le
    linarith only [(div_le_iff₀ δ0).mp H]
  have gNorm : ‖g z-originalRestFlatMetric‖≤A/r := by
    apply (Matrix.norm_le_iff (div_nonneg A0 r0.le)).mpr
    intro a b
    rw [Matrix.sub_apply,Real.norm_eq_abs]
    exact (P x rP (Sum.inl (a,b))).1
  have inside : g z∈closedBall originalRestFlatMetric δ :=
    mem_closedBall.mpr (by rw [dist_eq_norm]; exact gNorm.trans Mδ)
  obtain ⟨hdet,hM,hρ⟩ := Box _ (closedBall_subset_closedBall (min_le_left _ _) inside)
  obtain ⟨rhoDiff,rhoLower⟩ := density _ (closedBall_subset_closedBall (min_le_right _ _) inside)
  have ρinv : ρ⁻¹≤2 := by
    have rho0 : 0<ρ := (by norm_num : (0:ℝ)<1/2).trans_le rhoLower
    rw [←one_div]
    exact (div_le_iff₀ rho0).mpr (by linarith only [rhoLower])
  let ε := 16*M*A/r
  have ε0 : 0≤ε := by unfold ε; positivity
  have hε (a b : Ix4) : |restWrittenMetricInv g z a b-originalRestFlatMetric a b|≤ε :=
    (rest_actual_inverse_flat_defect_slot_price g z M (A/r) (isUnit_iff_ne_zero.mpr hdet.ne)
      hM (fun a b=>(P x rP (Sum.inl (a,b))).1) a b).trans_eq (by unfold ε; ring)
  have hsmall : 32*ε*(M+1)≤1 := by
    have H : 512*M*A*(M+1)≤r :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx.le
    have E : 32*ε*(M+1)=512*M*A*(M+1)/r := by unfold ε; ring
    rw [E]
    exact (div_le_iff₀ r0).mpr (by simpa only [one_mul] using H)
  have hJ (m : Bool) (i : Ix3) : |chartPartial (C.potential m) z i.succ|≤A/r^2 := by
    have E := rest_actual_stationary_spatial_jet_same_state C τ x zV (i,Sum.inr m)
    cases m <;> exact (le_of_eq (congrArg abs E)).trans ((P x rP _).2 i)
  have hF (i : Ix3) : |F z 0 i.succ|≤A/r^2 :=
    (le_of_eq (congrArg abs (C.electricRead z zV i.succ).symm)).trans (hJ false i)
  have hB (i : Ix3) : |B z 0 i.succ|≤A/r^2 :=
    (le_of_eq (congrArg abs (C.magneticRead z zV i.succ).symm)).trans (hJ true i)
  have sqA : 0≤A/r^2 := by positivity
  obtain ⟨J,J0,hJ⟩ := C.LorentzFrame z zV
  have mB (i : Ix3) : |σ*hodgeTwo g B z 0 i.succ|≤A/r^2 := by
    have X := rest_actual_physical_signed_two_Hodge_on_same_field g F z σ C.sign J J0 hJ (C.skew z zV)
    have E := congrArg (fun V : Matrix Ix4 Ix4 ℝ=>V 0 i.succ) X
    change σ*hodgeTwo g B z 0 i.succ= -F z 0 i.succ at E
    rw [E,abs_neg]
    exact hF i
  have pack (U : Cov2) (sk : ∀ a b,U z a b= -U z b a)
      (e : ∀ i : Ix3,|U z 0 i.succ|≤A/r^2) (h : ∀ i : Ix3,|σ*hodgeTwo g U z 0 i.succ|≤A/r^2) :
      restMaxwellAllSlotSize (U z)≤(1536*A)/r^2 := by
    have P := rest_actual_far_Maxwell_two_contractions_control_same_field g U z σ M ε 2 (A/r^2) (A/r^2)
      C.sign hdet M0 ε0 (by norm_num) sqA sqA ρinv hM hε hsmall sk e h
    unfold restMaxwellAllSlotSize
    refine (Finset.sum_le_sum (fun a (_ : a∈Finset.univ)=>Finset.sum_le_sum
      (fun b (_ : b∈Finset.univ)=>P a b))).trans_eq ?_
    norm_num [Finset.sum_const,nsmul_eq_mul]
    ring
  change (∀ a b,|restWrittenMetricInv g z a b|≤K) ∧
    (∀ a b,|restWrittenMetricInv g z a b-originalRestFlatMetric a b|≤K/r) ∧
    ρ≤K ∧ |ρ-1|≤K/r ∧ restMaxwellAllSlotSize (F z)≤K/r^2 ∧ restMaxwellAllSlotSize (B z)≤K/r^2
  have Mn : 0≤16*M*A := mul_nonneg (by positivity) A0
  have Nn : 0≤N*A := mul_nonneg N0 A0
  have E₁ : M≤K := by unfold K; linarith only [Mn,Nn,A0]
  have E₂ : 16*M*A≤K := by unfold K; linarith only [M0,Nn,A0]
  have E₃ : N*A≤K := by unfold K; linarith only [M0,Mn,A0]
  have E₄ : 1536*A≤K := by unfold K; linarith only [M0,Mn,Nn]
  refine ⟨fun a b=>(hM a b).trans E₁,fun a b=>(hε a b).trans (div_le_div_of_nonneg_right E₂ r0.le),
    hρ.trans E₁,rhoDiff.trans ?_,?_,?_⟩
  · exact ((mul_le_mul_of_nonneg_left gNorm N0).trans_eq (by ring)).trans
      (div_le_div_of_nonneg_right E₃ r0.le)
  · exact (pack F (C.skew z zV) hF hB).trans (div_le_div_of_nonneg_right E₄ (sq_nonneg r))
  · exact (pack B (rest_actual_stationary_twoForm_skew C true z zV) hB mB).trans
      (div_le_div_of_nonneg_right E₄ (sq_nonneg r))

#print axioms rest_actual_far_volume_defect_from_true_Zeroth_metric
#print axioms rest_actual_far_two_physical_Faraday_and_dual_rates
end
end EMClassification.Tod3.RestHarmonic