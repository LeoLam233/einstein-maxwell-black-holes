import integration_tod3.RestActualOriginalLapseOrbitJets

/-! The original O₂(r⁻¹) graph height price is paired with the
actual AF inverse and its derivative. In particular the native
estimate on the orbit inverse is produced before bounding q. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric MeasureTheory Function Tod4 SpinClifford ChartCovariance StationaryRicci Recovery RestNewton
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

theorem rest_mass_native_ratio_first_jet_price
    (f U df dU A K r : ℝ) (r0 : 0<r) (A0 : 0≤A) (K0 : 0≤K) (f0 : 1/2≤f)
    (HF : |df|≤A/r^2) (HU : |U|≤K) (HD : |dU|≤16*K^2*(A/r^2)) :
    |U/f|≤2*K ∧ |dU/f-U*df/f^2|≤(32*K^2*A+4*K*A)/r^2 := by
  have fP : 0<f := (by norm_num : (0:ℝ)<1/2).trans_le f0
  constructor
  · rw [abs_div,abs_of_pos fP]
    have P := mul_le_mul_of_nonneg_left f0 (show 0≤2*K by positivity)
    exact (div_le_iff₀ fP).2 (HU.trans (by linarith only [P]))
  · have J₁ : |dU/f|≤32*K^2*A/r^2 := by
      rw [abs_div,abs_of_pos fP]
      apply (div_le_iff₀ fP).2
      have P := mul_le_mul_of_nonneg_left f0 (show 0≤32*K^2*A/r^2 by positivity)
      exact HD.trans ((show 16*K^2*(A/r^2)=(32*K^2*A/r^2)*(1/2) by ring).trans_le P)
    have J₂ : |U*df/f^2|≤4*K*A/r^2 := by
      rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg f)]
      apply (div_le_iff₀ (sq_pos_of_pos fP)).2
      have P := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) f0 2) (show 0≤4*K*A/r^2 by positivity)
      exact (mul_le_mul HU HF (abs_nonneg _) K0).trans
        ((show K*(A/r^2)=(4*K*A/r^2)*(1/2)^2 by ring).trans_le P)
    exact ((abs_sub ..).trans (add_le_add J₁ J₂)).trans_eq (by ring)

theorem rest_mass_original_f_gamma_global_first_prices
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S)
    (tail : ∀ x : SpaceModel,S<‖x‖→ restTimeWrittenSlice τ x∈V) :
    let f := restMassSameWrittenF C τ
    let γ := restMassSameWrittenGamma C τ
    ∃ R A B : ℝ,1≤R ∧ 0≤A ∧ 0≤B ∧ ∀ x : SpaceModel,R<‖x‖→
      DifferentiableAt ℝ f x ∧ |f x|≤A ∧
      (∀ i : Ix3, |normCutSpatialPartial f x i|≤A/‖x‖^2) ∧
      ∀ i j : Ix3,DifferentiableAt ℝ (fun y=>(γ y)⁻¹ i j) x ∧ |(γ x)⁻¹ i j|≤B ∧
        ∀ a : Ix3,|normCutSpatialPartial (fun y=>(γ y)⁻¹ i j) x a|≤B/‖x‖^2 := by
  let f := restMassSameWrittenF C τ
  let γ := restMassSameWrittenGamma C τ
  let g := C.metric
  obtain ⟨A₀,Apos,W⟩ := rest_actual_critical_native_state_has_common_pure_C1 L
  obtain ⟨R₀,R01,K,K0,H⟩ := rest_actual_far_two_physical_Faraday_and_dual_rates L tail
  let R := max R₀ (max S (max (2*L.radius) (max 1 (2*A₀+1))))
  let A := 2+A₀
  let B := 2*K+32*K^2*A₀+4*K*A₀
  refine ⟨R,A,B,R01.trans (le_max_left _ _),by unfold A; positivity,by unfold B; positivity,?_⟩
  intro x hx
  let z := restTimeWrittenSlice τ x
  let r := ‖x‖
  have hR₀ := (le_max_left R₀ _).trans_lt hx
  have hR₁ := (le_max_right R₀ _).trans_lt hx
  have hR₂ := (le_max_right S _).trans_lt hR₁
  have hR₃ := (le_max_right (2*L.radius) _).trans_lt hR₂
  have r1 : 1<r := (le_max_left _ _).trans_lt hR₃
  have r0 := zero_lt_one.trans r1
  have zV : z∈V := tail x ((le_max_left S _).trans_lt hR₁)
  have hB := W x (max_lt ((le_max_left _ _).trans_lt hR₂) r1)
  have W₀ := (hB (.inl (0,0))).1
  have WF : |C.state τ (.inl (0,0)) x|≤1/2 := W₀.trans
    ((div_le_iff₀ r0).2 (by
      have P := (le_max_right (1:ℝ) _).trans_lt hR₃
      linarith only [P]))
  have fLower : 1/2≤f x := by
    change 1/2≤1-C.state τ (.inl (0,0)) x
    linarith only [(le_abs_self _).trans WF]
  have fUpper : |f x|≤2 := by
    have F0 : 0≤f x := (by norm_num : (0:ℝ)≤1/2).trans fLower
    rw [abs_of_nonneg F0]
    change 1-C.state τ (.inl (0,0)) x≤2
    linarith only [(neg_abs_le (C.state τ (.inl (0,0)) x)),WF]
  obtain ⟨fD,dF⟩ := rest_mass_same_written_f_and_first_derivative C τ x zV
  have FBound (a : Ix3) : |normCutSpatialPartial f x a|≤A₀/r^2 := by
    rw [dF a,abs_neg]
    exact (hB (.inl (0,0))).2 a
  refine ⟨fD,fUpper.trans (le_add_of_nonneg_right Apos),fun a=>
    (FBound a).trans (div_le_div_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) (sq_nonneg _)),?_⟩
  have Q := (H x hR₀).1
  have jet (d a b : Ix4) : |restWrittenMetricFirst g z d a b|≤A₀/r^2 := by
    refine Fin.cases ?_ (fun i=>?_) d
    · rw [C.stationaryMetric z zV a b,abs_zero]
      positivity
    · have E := rest_actual_stationary_spatial_jet_same_state C τ x zV (i,.inl (a,b))
      change restWrittenMetricFirst g z i.succ a b=
        graphDir (endUnitAxis i) (C.state τ (.inl (a,b))) x at E
      rw [E]
      exact (hB (.inl (a,b))).2 i
  have SD : ∀ a b,ContDiffAt ℝ ∞ (fun y=>g y a b) z :=
    fun a b=>(C.metricSmooth a b z zV).contDiffAt (C.isOpen.mem_nhds zV)
  have B0 : 2*K≤B := by
    change 2*K≤2*K+32*K^2*A₀+4*K*A₀
    have h1 : 0≤32*K^2*A₀ := by positivity
    have h2 : 0≤4*K*A₀ := by positivity
    linarith only [h1,h2]
  have B1 : 32*K^2*A₀+4*K*A₀≤B := by unfold B; linarith only [K0]
  intro i j
  refine ⟨(rest_mass_same_native_gamma_inverse_derivative C τ x zV i j 0).1,?_,?_⟩
  · rw [rest_mass_same_orbit_inverse_is_spacetime_spatial_over_f C τ x zV]
    have U := rest_mass_native_ratio_first_jet_price (f x) ((g z)⁻¹ i.succ j.succ) 0 0 A₀ K r
      r0 Apos K0 fLower (by rw [abs_zero]; positivity) (Q i.succ j.succ) (by rw [abs_zero]; positivity)
    exact U.1.trans B0
  · intro a
    rw [(rest_mass_same_native_gamma_inverse_derivative C τ x zV i j a).2]
    have HD := rest_actual_inverse_derivative_same_price g z K _ SD
      (isUnit_iff_ne_zero.mpr (C.negativeDet z zV).ne) Q jet a.succ i.succ j.succ
    have U := rest_mass_native_ratio_first_jet_price (f x) ((g z)⁻¹ i.succ j.succ)
      (normCutSpatialPartial f x a) (restWrittenInverseFirst g z a.succ i.succ j.succ)
      A₀ K r r0 Apos K0 fLower (FBound a) (Q i.succ j.succ) HD
    exact U.2.trans (div_le_div_of_nonneg_right B1 (sq_nonneg _))

#print axioms rest_mass_native_ratio_first_jet_price
#print axioms rest_mass_original_f_gamma_global_first_prices
end
end EMClassification.Tod3.RestHarmonic
