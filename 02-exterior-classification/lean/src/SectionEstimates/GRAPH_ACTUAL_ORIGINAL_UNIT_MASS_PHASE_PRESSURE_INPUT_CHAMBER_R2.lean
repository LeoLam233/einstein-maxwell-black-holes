import TOD4_TOD5_GRAPH_ACTUAL_SAME_NORMALIZED_MONOPOLE_VALUES_PAY_TRUE_CHAMBER_R2
import TOD4_TOD5_GRAPH_ACTUAL_ORIGINAL_MASS_PHASE_PRESERVES_SAME_ANNULAR_SLOTS_R4
import TOD4_GRAPH_ACTUAL_BARE_RECEIPT_ERNST_U_MAXWELL_ALL_ORIGINAL_CARTESIAN_WORDS_R3

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification.Tod4
open EMClassification.Tod3.SwitchedFlux EMClassification.Tod3.RestHarmonic
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 1700000 in
/-- One true normalized far annulus lies in the fixed compact
pressure chamber, with the original mass and signed double
spherical flux accounting for its normalized complex coefficient.
No derivative or bounded imaginary reciprocal is presumed. -/
theorem actualOuter_original_unit_mass_phase_pressure_inputs_in_native_fixed_chamber
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    (pos : 0<D.sameADMMass) (q : ℂ) (q0 : Complex.normSq q=1) (s : ℝ) (sC : D.cutRadius<s) (s0 : 0<s) :
    let μ := D.sameADMMass
    let C := D.A.toPhysicalChart
    let ψ := restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart
    let F := (C.toActualMassUnits μ pos).toActualChargePhase q q0
    let ψ' := ψ ∘ restActualMassCoordinateDilation μ
    let E' := fun z=>F.ernst ψ' (restTimeWrittenSlice (τ/μ) z)
    let Φ' := fun z=>F.complexPotential (restTimeWrittenSlice (τ/μ) z)
    let e := restActualPhysicalOrientedFarSphericalAverage (C.twoForm true) τ C.orientation s
    let b := restActualPhysicalOrientedFarSphericalAverage (C.twoForm false) τ C.orientation s
    let β := (q*(μ:ℂ)⁻¹)*((e:ℂ)-Complex.I*(b:ℂ))
    ∃ T≥2,∀ x : SpaceModel,T<‖x‖→MapsTo (actualOuterTrueAnnularErnstInput E' Φ' x)
      (ball 0 2) (actualOuterErnstPhysicalParameterCompact (2*(‖β‖+1))) := by
  intro μ C ψ F ψ' E' Φ' e b β
  let E := fun z=>C.ernst ψ (restTimeWrittenSlice τ z)
  let Φ := fun z=>C.complexPotential (restTimeWrittenSlice τ z)
  let U := actualWeakErnstU E
  let U' := actualWeakErnstU E'
  let γ := (e:ℂ)-Complex.I*(b:ℂ)
  let a := (μ:ℂ)⁻¹
  let k := q*a
  let ε := (1+‖k‖)⁻¹
  have m0 : 0<μ := pos
  have mc : (μ:ℂ)≠0 := Complex.ofReal_ne_zero.mpr m0.ne'
  have ε0 : 0<ε := inv_pos.mpr (by positivity)
  obtain ⟨uR,ui,pR,pi⟩ := actualOuter_original_receipt_U_Phi_same_ADM_and_both_charge_log_remainders H τ D s sC s0
  have uRe : restActualOrdinaryLogRate
      (fun z=>(U z).re-restActualPureMonopole (μ:ℂ).re z) 2 := by
    simpa only [restTrueCartesianIterated,Complex.ofReal_re,List.length_nil,zero_add] using uR []
  have uIm : restActualOrdinaryLogRate
      (fun z=>(U z).im-restActualPureMonopole (μ:ℂ).im z) 2 := by
    simpa only [restTrueCartesianIterated,Complex.ofReal_im,restActualPureMonopole,zero_mul,sub_zero,
      List.length_nil,zero_add] using ui []
  have hre : γ.re=e := by simp [γ]
  have him : γ.im= -b := by simp [γ]
  have pRe : restActualOrdinaryLogRate
      (fun z=>(Φ z).re-restActualPureMonopole γ.re z) 2 := by
    simpa only [restTrueCartesianIterated,hre,List.length_nil,zero_add] using pR []
  have pIm : restActualOrdinaryLogRate
      (fun z=>(Φ z).im-restActualPureMonopole γ.im z) 2 := by
    simpa only [restTrueCartesianIterated,him,List.length_nil,zero_add] using pi []
  obtain ⟨A,_A2,ur⟩ := actualOuter_same_complex_monopole_two_real_log_values_uniform_in_angle U (μ:ℂ) (μ/2)
    (half_pos m0) uRe uIm
  obtain ⟨B,_B2,pr⟩ := actualOuter_same_complex_monopole_two_real_log_values_uniform_in_angle Φ γ ε ε0 pRe pIm
  have read (x : SpaceModel) :
      (‖x‖:ℂ)*U' x=a*((‖μ • x‖:ℂ)*U (μ • x)) ∧
      (‖x‖:ℂ)*Φ' x=k*((‖μ • x‖:ℂ)*Φ (μ • x)) := by
    have h := actualOuter_original_receipt_same_rescaled_ernst_pressure_input H τ D pos q q0 x (0:SpaceModel)
    simp only [actualOuter_same_receipt_mass_phase_slot_values,actualOuterTrueAnnularErnstInput,
      actualGraphOuterDilation,smul_zero,add_zero] at h
    exact ⟨congrArg (fun d : ActualOuterErnstAnnularComplexData=>d.1.1) h,
      congrArg (fun d : ActualOuterErnstAnnularComplexData=>d.1.2) h⟩
  let R := max 2 (max A B/μ)
  apply actualOuter_same_normalized_values_pay_own_physical_annular_chamber E' Φ' β R (le_max_left _ _)
  intro x X
  have X' : max A B < ‖μ • x‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos m0,mul_comm μ]
    exact (div_lt_iff₀ m0).1 ((le_max_right _ _).trans_lt X)
  obtain ⟨Uφ,Fφ⟩ := read x
  have a1 : a*(μ:ℂ)=1 := inv_mul_cancel₀ mc
  have na : ‖a‖=μ⁻¹ := by
    unfold a
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos m0]
  have leε : ‖k‖*ε≤1 := by
    unfold ε
    rw [←div_eq_mul_inv]
    exact (div_le_one (by positivity : 0<1+‖k‖)).2 (by linarith)
  refine ⟨?_,?_⟩
  · change ‖(‖x‖:ℂ)*U' x-1‖≤1/2
    rw [Uφ,←a1,←mul_sub,norm_mul,na]
    exact (mul_le_mul_of_nonneg_left (ur (μ • x) ((le_max_left _ _).trans_lt X')) (inv_nonneg.mpr m0.le)).trans_eq
      (by field_simp [m0.ne'])
  · rw [Fφ,show β=k*γ from rfl,←mul_sub,norm_mul]
    exact (mul_le_mul_of_nonneg_left (pr (μ • x) ((le_max_right _ _).trans_lt X')) (norm_nonneg k)).trans leε

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_original_unit_mass_phase_pressure_inputs_in_native_fixed_chamber

