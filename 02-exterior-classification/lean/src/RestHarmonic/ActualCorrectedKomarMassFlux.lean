import integration_tod3.RestActualKomarCyclicPhysicalError
import integration_tod3.RestActualSameADMChargeMassUnits

/-! The imaginary corrected Komar flux uses the original
stationary one-form. Its leading normal slot is D_i g_tt;
the Maxwell correction and Hodge inverse defect are both
one power smaller in the same physical far region. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric MeasureTheory Tod4 SpinClifford RestNewton
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

theorem rest_actual_quantitative_corrected_Komar_mass_cyclic_spatial
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S)
    (tail : ∀ x : SpaceModel,S<‖x‖ → restTimeWrittenSlice τ x∈V) :
    ∃ R≥1,∃ K≥0,∀ x : SpaceModel,R<‖x‖ → ∀ i : Ix3,
      let H := restActualWrittenCorrectedKomarIm C.metric C.faraday C.electric C.magnetic C.orientation
      |C.orientation*restActualCyclicSpatial H (restTimeWrittenSlice τ x) i-
        graphDir (endUnitAxis i) (C.state τ (.inl (0,0))) x|≤K/‖x‖^3 := by
  obtain ⟨R₀,R₁,K,K0,Q⟩ := rest_actual_far_two_physical_Faraday_and_dual_rates L tail
  obtain ⟨A,A0,P⟩ := rest_actual_critical_native_state_has_common_pure_C1 L
  let R := max R₀ (max S (max (2*L.radius) 1))
  let J := 32*A*(K^2*(K+1)+K)+4*A*K
  have J0 : 0≤J := by unfold J; positivity
  refine ⟨R,R₁.trans (le_max_left _ _),J,J0,?_⟩
  intro x hx i
  let r := ‖x‖
  let z := restTimeWrittenSlice τ x
  let g := C.metric
  let σ := C.orientation
  let F := C.faraday
  let G := restWrittenSignedDual σ g F
  let B := restWrittenTimeExterior g
  let H := restActualWrittenCorrectedKomarIm g F C.electric C.magnetic σ
  have hz : z∈V := tail x (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hx)
  have r0 : 0<r := zero_lt_one.trans_le (R₁.trans ((le_max_left _ _).trans_lt hx).le)
  have hp := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hx
  have P' := P x hp
  obtain ⟨hQ,hD,hρ,hρ1,hF,hG⟩ := Q x ((le_max_left _ _).trans_lt hx)
  change |Real.sqrt (-(g z).det)-1|≤K/r at hρ1
  have Δ (j : Ix4) (a b : Ix4) : |restWrittenMetricFirst g z j a b|≤A/r^2 := by
    refine Fin.cases ?_ (fun m=>?_) j
    · rw [C.stationaryMetric z hz a b,abs_zero]
      positivity
    · have E := rest_actual_stationary_spatial_jet_same_state C τ x hz (m,.inl (a,b))
      change restWrittenMetricFirst g z m.succ a b=
        graphDir (endUnitAxis m) (C.state τ (.inl (a,b))) x at E
      rw [E]
      exact (P' (.inl (a,b))).2 m
  have d (a b : Ix4) : |B z a b|≤2*(A/r^2) := by
    unfold B restWrittenTimeExterior
    exact ((abs_sub ..).trans (add_le_add (Δ a 0 b) (Δ b 0 a))).trans_eq (by ring)
  have B32 : restMaxwellAllSlotSize (B z)≤32*A/r^2 := by
    unfold restMaxwellAllSlotSize
    exact (Finset.sum_le_sum (fun a _=>Finset.sum_le_sum (fun b _=>d a b))).trans_eq
      (by simp [Finset.sum_const,nsmul_eq_mul]; ring)
  have hSk (a b : Ix4) : B z a b= -B z b a := by unfold B restWrittenTimeExterior; ring
  let Q₀ := 32*A*(K^2*(K+1)+K)/r^3
  have Q₀0 : 0≤Q₀ := by unfold Q₀; positivity
  have T := rest_actual_signed_Komar_normal_inverse_defect g B z σ K (K/r) K C.sign K0 hSk i hQ hD hρ
  have Tl : |σ*restActualCyclicSpatial (restWrittenSignedDual σ g B) z i+B z 0 i.succ|≤Q₀ := by
    refine T.trans ?_
    have s₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left B32
      (by positivity : 0≤K/r*(K+1))) K0
    have s₂ := mul_le_mul hρ1 B32 (Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>abs_nonneg _)))
      (by positivity)
    exact (add_le_add s₁ s₂).trans_eq (by unfold Q₀; ring)
  have e : |C.electric z|≤A/r := (P' (.inr false)).1
  have m : |C.magnetic z|≤A/r := (P' (.inr true)).1
  have E := rest_actual_corrected_Komar_spatial_slot_comparison g F C.electric C.magnetic σ z i
    Q₀ (A/r) (K/r^2) Q₀0 (by positivity) C.sign e m hF hG Tl
  have h0 : B z 0 i.succ= -graphDir (endUnitAxis i) (C.state τ (.inl (0,0))) x := by
    have W := rest_actual_stationary_spatial_jet_same_state C τ x hz (i,.inl (0,0))
    change restWrittenMetricFirst g z i.succ 0 0=
      graphDir (endUnitAxis i) (C.state τ (.inl (0,0))) x at W
    unfold B restWrittenTimeExterior
    rw [C.stationaryMetric z hz 0 i.succ,W,zero_sub]
  change |σ*restActualCyclicSpatial H z i-graphDir (endUnitAxis i) (C.state τ (.inl (0,0))) x|≤_
  change |σ*restActualCyclicSpatial H z i+B z 0 i.succ|≤_ at E
  rw [h0,←sub_eq_add_neg] at E
  exact E.trans_eq (by unfold Q₀ J; ring)

theorem rest_actual_corrected_Komar_moving_direction_same_mass
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S)
    (tail : ∀ x : SpaceModel,S<‖x‖ → restTimeWrittenSlice τ x∈V)
    (n : ℝ→GraphUnitSphere) :
    let H := restActualWrittenCorrectedKomarIm C.metric C.faraday C.electric C.magnetic C.orientation
    Tendsto (fun r=>restActualPhysicalOrientedFarDensity H τ C.orientation r (n r)) atTop
      (𝓝 (-L.coefficient (.inl (0,0)))) := by
  let H := restActualWrittenCorrectedKomarIm C.metric C.faraday C.electric C.magnetic C.orientation
  let w := C.state τ (.inl (0,0))
  let x := fun r=>restActualFarSpherePoint r (n r)
  let μ := L.coefficient (.inl (0,0))
  have radius : ∀ᶠ r in atTop,‖x r‖=r :=
    (eventually_ge_atTop (0:ℝ)).mono (fun r hr=>rest_actual_farSpherePoint_norm r hr (n r))
  have W := (rest_actual_original_critical_read_on_any_moving_sphere L (.inl (0,0)) x radius).2
  obtain ⟨R,R1,J,J0,E⟩ := rest_actual_quantitative_corrected_Komar_mass_cyclic_spatial L tail
  have P (i : Ix3) : Tendsto (fun r=>restActualWeightedOrientedCyclic H τ C.orientation r (n r) i-
      r^2*graphDir (endUnitAxis i) w (x r)) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) ?_
      (by simpa only [div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero.const_mul J))
    filter_upwards [eventually_gt_atTop R,radius] with r hr hnorm
    have r0 : 0<r := zero_lt_one.trans_le (R1.trans hr.le)
    have q := E (x r) (by rwa [hnorm]) i
    change |C.orientation*restActualCyclicSpatial H (restTimeWrittenSlice τ (x r)) i-
      graphDir (endUnitAxis i) w (x r)|≤J/‖x r‖^3 at q
    rw [hnorm] at q
    rw [sub_zero,Real.norm_eq_abs]
    change |r^2*C.orientation*restActualCyclicSpatial H (restTimeWrittenSlice τ (x r)) i-
      r^2*graphDir (endUnitAxis i) w (x r)|≤J/r
    rw [mul_assoc,←mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left q (sq_nonneg r)).trans_eq (by field_simp [r0.ne'])
  apply rest_actual_moving_angular_charge_from_all_three_cyclic_slots H τ C.orientation (-μ) n
  intro i
  have e := (P i).add (W i)
  rw [zero_add] at e
  apply e.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  have rn : (x r) i/r=(n r).val i := by
    change (r*(n r).val i)/r=_
    field_simp [hr.ne']
  rw [rn]
  change _ + (r^2*graphDir (endUnitAxis i) w (x r)+μ*(n r).val i)=_
  ring

theorem rest_actual_corrected_Komar_mass_angular_flux_limit
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S)
    (tail : ∀ x : SpaceModel,S<‖x‖ → restTimeWrittenSlice τ x∈V)
    (I : ∀ᶠ r in atTop,Integrable (restActualPhysicalOrientedFarDensity
      (restActualWrittenCorrectedKomarIm C.metric C.faraday C.electric C.magnetic C.orientation) τ C.orientation r)
      (volume : Measure SpaceModel).toSphere) :
    let H := restActualWrittenCorrectedKomarIm C.metric C.faraday C.electric C.magnetic C.orientation
    Tendsto (fun r=>restActualPhysicalOrientedFarSphericalAverage H τ C.orientation r)
      atTop (𝓝 (-L.coefficient (.inl (0,0)))) :=
  rest_actual_sphere_average_limit_from_all_moving_directions _ _
    (rest_actual_corrected_Komar_moving_direction_same_mass L tail) I

#print axioms rest_actual_quantitative_corrected_Komar_mass_cyclic_spatial
#print axioms rest_actual_corrected_Komar_moving_direction_same_mass
#print axioms rest_actual_corrected_Komar_mass_angular_flux_limit
end
end EMClassification.Tod3.RestHarmonic
