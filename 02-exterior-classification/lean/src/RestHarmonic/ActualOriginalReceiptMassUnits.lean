import integration_tod3.RestActualOriginalReceiptErnst
import integration_tod3.RestActualNormalizationPhysicalEndReceipt

/-! C30R L4126--27 on the single original-end receipt. Positivity of
the same ADM mass is the only branch input. The mass-unit dilation
and one electromagnetic phase preserve the actual signed spherical
readouts and the physical Ernst/Maxwell limits. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def RestActualOriginalPhysicalEndReceipt.sameADMMass
    {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ} (D : RestActualOriginalPhysicalEndReceipt H τ) : ℝ :=
  D.critical.coefficient (.inl (0,0))/2

theorem rest_mass_actual_receipt_true_mass_and_both_charges_monopoles
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    (s : ℝ) (sC : D.cutRadius<s) (s0 : 0<s)
    (x : ℝ→SpaceModel) (rad : ∀ᶠ r in atTop,‖x r‖=r) :
    let C := D.A.toPhysicalChart
    let Qe := restActualPhysicalOrientedFarSphericalAverage (C.twoForm true) τ C.orientation s
    let Qm := restActualPhysicalOrientedFarSphericalAverage (C.twoForm false) τ C.orientation s
    let ψ := restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart
    Tendsto (fun r : ℝ=>(r:ℂ)*(C.ernst ψ (restTimeWrittenSlice τ (x r))-1))
      atTop (𝓝 (-2*(D.sameADMMass:ℂ))) ∧
    Tendsto (fun r : ℝ=>(r:ℂ)*C.complexPotential (restTimeWrittenSlice τ (x r)))
      atTop (𝓝 ((Qe:ℂ)-Complex.I*(Qm:ℂ))) := by
  intro C Qe Qm ψ
  have E := rest_mass_actual_original_receipt_same_Ernst_and_Maxwell_monopoles H τ D x rad
  have Z : D.critical.coefficient (.inl (0,0))=2*D.sameADMMass := by unfold RestActualOriginalPhysicalEndReceipt.sameADMMass;ring
  obtain ⟨Pe,Pm⟩ := rest_actual_same_Maxwell_charge_identifies_both_PhysicalMonopoles D.critical D.cutDomain s sC s0
  have E1 := E.1
  change Tendsto _ atTop (𝓝 (-(D.critical.coefficient (.inl (0,0)):ℂ))) at E1
  rw [Z,Complex.ofReal_mul,Complex.ofReal_ofNat,←neg_mul] at E1
  refine ⟨E1,?_⟩
  rw [show Qe=D.critical.coefficient (.inr false) from Pe,
    show Qm= -D.critical.coefficient (.inr true) from Pm,Complex.ofReal_neg,mul_neg,sub_neg_eq_add]
  exact E.2

theorem rest_mass_actual_receipt_one_true_mass_unit_and_duality_phase
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    (pos : 0<D.sameADMMass) (s : ℝ) (sC : D.cutRadius<s) (s0 : 0<s) :
    let M := D.sameADMMass
    let C := D.A.toPhysicalChart
    let Qe := restActualPhysicalOrientedFarSphericalAverage (C.twoForm true) τ C.orientation s
    let Qm := restActualPhysicalOrientedFarSphericalAverage (C.twoForm false) τ C.orientation s
    let Q := ((Qe:ℂ)-Complex.I*(Qm:ℂ))/(M:ℂ)
    let q := restActualChargeNormalizingPhase Q
    let β := Real.sqrt (Complex.normSq Q)
    let U := (C.toActualMassUnits M pos).toActualChargePhase q
      (rest_mass_actual_single_phase_normalizes_signed_charge Q).1
    let ψ := restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart ∘
      restActualMassCoordinateDilation M
    0≤β ∧ Tendsto (normOriginalADMSphereMass (normActualMetricOnRestCut U (τ/M))) atTop (𝓝 1) ∧
    (∀ r>0,D.cutRadius<M*r→
      restActualPhysicalOrientedFarSphericalAverage (U.twoForm true) (τ/M) U.orientation r=β ∧
      restActualPhysicalOrientedFarSphericalAverage (U.twoForm false) (τ/M) U.orientation r=0) ∧
    ∀ x : ℝ→SpaceModel,(∀ᶠ r in atTop,‖x r‖=r) →
      Tendsto (fun r : ℝ=>(r:ℂ)*(U.ernst ψ (restTimeWrittenSlice (τ/M) (x r))-1))
        atTop (𝓝 (-2:ℂ)) ∧
      Tendsto (fun r : ℝ=>(r:ℂ)*U.complexPotential (restTimeWrittenSlice (τ/M) (x r)))
        atTop (𝓝 (β:ℂ)) := by
  intro μ C Qe Qm Q q β U ψ
  let P := C.toActualMassUnits μ pos
  let d := restActualMassCoordinateDilation μ
  let φ := restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart
  have q0 : Complex.normSq q=1 := (rest_mass_actual_single_phase_normalizes_signed_charge Q).1
  have a0 : (μ:ℂ)≠0 := Complex.ofReal_ne_zero.mpr pos.ne'
  have adm : Tendsto (normOriginalADMSphereMass (normActualMetricOnRestCut U (τ/μ))) atTop (𝓝 1) := by
    change Tendsto (normOriginalADMSphereMass (normActualMetricOnRestCut (P.toActualChargePhase q q0) (τ/μ))) atTop _
    rw [rest_mass_actual_unit_phase_does_not_change_actual_ADM P (τ/μ) q q0]
    exact rest_mass_actual_unit_dilation_has_ADM_one_in_same_written_fields C τ D.cutRadius D.cutDomain μ pos D.adm
  refine ⟨Real.sqrt_nonneg _,adm,
    rest_mass_actual_normalized_physical_charges_exact_beta_zero C τ D.cutRadius D.cutDomain μ pos s sC s0,?_⟩
  intro x rad
  let y := fun r : ℝ=>μ • x (r/μ)
  have top : Tendsto (fun r : ℝ=>r/μ) atTop atTop := by
    apply tendsto_atTop.2
    intro r
    exact (eventually_ge_atTop (r*μ)).mono (fun t ht=>(le_div_iff₀ pos).mpr ht)
  have yR : ∀ᶠ r in atTop,‖y r‖=r := by
    filter_upwards [top.eventually rad] with r rr
    change ‖μ • x (r/μ)‖=r
    rw [norm_smul,Real.norm_of_nonneg (show 0≤μ from pos.le),rr]
    rw [←mul_div_assoc]
    exact mul_div_cancel_left₀ r (show μ≠0 from pos.ne')
  have Sz (r : ℝ) : d (restTimeWrittenSlice (τ/μ) (x r))=restTimeWrittenSlice τ (y (μ*r)) := by
    rw [rest_mass_actual_dilation_of_real_slice μ τ pos.ne']
    change restTimeWrittenSlice τ (μ • x r)=restTimeWrittenSlice τ (μ • x ((μ*r)/μ))
    rw [mul_div_cancel_left₀ r (show μ≠0 from pos.ne')]
  have top' : Tendsto (fun r : ℝ=>μ*r) atTop atTop := by
    apply tendsto_atTop.2
    intro r
    exact (eventually_ge_atTop (r/μ)).mono (fun t ht=>((div_le_iff₀ pos).mp ht).trans_eq (mul_comm _ _))
  have base := rest_mass_actual_receipt_true_mass_and_both_charges_monopoles H τ D s sC s0 y yR
  let z := fun r=>restTimeWrittenSlice (τ/μ) (x r)
  have Ue (r : ℝ) : U.ernst ψ (z r)=C.ernst φ (d (z r)) := by
    have G := (rest_mass_actual_unit_phase_same_Ernst_and_rotated_Phi P q q0 ψ (z r)).2
    exact G.trans rfl
  have Up (r : ℝ) : U.complexPotential (z r)=q*C.complexPotential (d (z r)) := by
    have G := (rest_mass_actual_unit_phase_same_Ernst_and_rotated_Phi P q q0 ψ (z r)).1
    exact G.trans rfl
  have E := (base.1.comp top').const_mul ((μ:ℂ)⁻¹)
  have Qp := (base.2.comp top').const_mul (q*(μ:ℂ)⁻¹)
  have E0 : (μ:ℂ)⁻¹*(-2*(μ:ℂ))= -2 := by field_simp
  have P0 : q*(μ:ℂ)⁻¹*((Qe:ℂ)-Complex.I*(Qm:ℂ))=(β:ℂ) := by
    rw [mul_assoc,←mul_comm (((Qe:ℂ)-Complex.I*(Qm:ℂ))) ((μ:ℂ)⁻¹),←div_eq_mul_inv]
    exact (rest_mass_actual_single_phase_normalizes_signed_charge Q).2
  change Tendsto (fun r : ℝ=>(μ:ℂ)⁻¹*(((μ*r:ℝ):ℂ)*
    (C.ernst φ (restTimeWrittenSlice τ (y (μ*r)))-1))) atTop (𝓝 ((μ:ℂ)⁻¹*(-2*(μ:ℂ)))) at E
  change Tendsto (fun r : ℝ=>q*(μ:ℂ)⁻¹*(((μ*r:ℝ):ℂ)*
    C.complexPotential (restTimeWrittenSlice τ (y (μ*r))))) atTop
    (𝓝 (q*(μ:ℂ)⁻¹*((Qe:ℂ)-Complex.I*(Qm:ℂ)))) at Qp
  rw [E0] at E
  rw [P0] at Qp
  refine ⟨E.congr ?_,Qp.congr ?_⟩
  · intro r
    rw [←Sz r,←Ue r,Complex.ofReal_mul]
    field_simp
    rfl
  · intro r
    rw [←Sz r,Up r,Complex.ofReal_mul]
    field_simp
    rfl

#print axioms rest_mass_actual_receipt_true_mass_and_both_charges_monopoles
#print axioms rest_mass_actual_receipt_one_true_mass_unit_and_duality_phase
end
end EMClassification.Tod3.RestHarmonic
