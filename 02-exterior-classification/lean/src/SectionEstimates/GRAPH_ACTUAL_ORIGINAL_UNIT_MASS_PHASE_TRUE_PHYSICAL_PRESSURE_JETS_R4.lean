import TOD4_TOD5_GRAPH_ACTUAL_ORIGINAL_UNIT_MASS_PHASE_TRUE_PRESSURE_INPUT_JETS_R2
import TOD4_TOD5_GRAPH_ACTUAL_ORIGINAL_UNIT_MASS_PHASE_PRESSURE_INPUT_CHAMBER_R2
import TOD4_GRAPH_ACTUAL_OUTER_NATIVE_COMPACT_CHAIN_COMPLEX_FACTORS

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification.Tod4
open EMClassification.Tod3.SwitchedFlux EMClassification.Tod3.RestHarmonic
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- The physical formulas of C30R for the square of Λ and m. -/
def actualOuterSamePhysicalLamSquare (E Φ : SpaceModel→ℂ) (z : SpaceModel) : ℝ :=
  let p := actualWeakErnstP E z
  let c := actualWeakErnstC E Φ z
  p.re^2+(-p.im)^2+c.re^2+c.im^2-1

def actualOuterSamePhysicalMassCeiling (E Φ : SpaceModel→ℂ) (z : SpaceModel) : ℝ :=
  let p := actualWeakErnstP E z
  let c := actualWeakErnstC E Φ z
  p.re+1-(c.re^2+c.im^2)/2

/-- Exact positive physical read at one sample, using the reciprocal
of the original U and the same original Maxwell quotient. -/
theorem actualOuter_same_annular_chamber_reads_true_positive_pressure
    (E Φ : SpaceModel→ℂ) (x y : SpaceModel) (R : ℝ) (R0 : 0≤R) (x0 : x≠0)
    (T : actualOuterTrueAnnularErnstInput E Φ x y∈actualOuterErnstPhysicalParameterCompact R) :
    let z := actualGraphOuterDilation x (‖x‖/4) y
    let Λ := Real.sqrt (actualOuterSamePhysicalLamSquare E Φ z)
    let m := actualOuterSamePhysicalMassCeiling E Φ z
    0<Λ ∧ 0<m ∧ (actualOuterAnnularErnstPressureFactors∘actualOuterAnnularErnstScalars)
      (actualOuterTrueAnnularErnstInput E Φ x y)=(Λ/‖x‖,Λ/(2*m)) := by
  intro z Λ m
  let r := ‖x‖
  let p := actualWeakErnstP E z
  let c := actualWeakErnstC E Φ z
  let A := actualOuterTrueAnnularErnstInput E Φ x y
  have r0 : 0<r := norm_pos_iff.mpr x0
  have J := actualOuter_original_Ernst_pressure_strict_on_physical_parameter_chamber R R0 A T
  have u0 : actualWeakErnstU E z≠0 := by
    intro Z
    apply J.1
    change (r:ℂ)*actualWeakErnstU E z=0
    rw [Z,mul_zero]
  have eq : actualOuterAnnularErnstScalars A=(((p.re/r,-p.im/r),(c.re,c.im)),r⁻¹) :=
    actualOuter_ernst_annular_complex_parameter_is_same_physical_reciprocal E Φ z r r0.ne' u0
  have q : actualOuterAnnularErnstScaleSquare (actualOuterAnnularErnstScalars A)=
      actualOuterSamePhysicalLamSquare E Φ z / r^2 := by
    rw [eq]
    unfold actualOuterAnnularErnstScaleSquare actualOuterSamePhysicalLamSquare
    change (p.re/r)^2+(-p.im/r)^2+(r⁻¹)^2*(c.re^2+c.im^2-1)=
      (p.re^2+(-p.im)^2+c.re^2+c.im^2-1)/r^2
    field_simp [r0.ne']
   ; ring
  have mr : actualOuterAnnularErnstLapseCeiling (actualOuterAnnularErnstScalars A)=m/r := by
    rw [eq]
    unfold actualOuterAnnularErnstLapseCeiling m actualOuterSamePhysicalMassCeiling
    change p.re/r+r⁻¹*(1-(c.re^2+c.im^2)/2)=(p.re+1-(c.re^2+c.im^2)/2)/r
    field_simp [r0.ne']
   ; ring
  have Q : 0<actualOuterSamePhysicalLamSquare E Φ z := by
    have h := J.2.1
    rw [q] at h
    by_contra! n
    exact h.not_ge (div_nonpos_of_nonpos_of_nonneg n (sq_nonneg r))
  have M : 0<m := by
    have h := J.2.2
    rw [mr] at h
    by_contra! n
    exact h.not_ge (div_nonpos_of_nonpos_of_nonneg n r0.le)
  refine ⟨Real.sqrt_pos.mpr Q,M,?_⟩
  exact actualOuter_same_annular_composite_reads_true_Λ_and_σ E Φ
    (fun v=>Real.sqrt (actualOuterSamePhysicalLamSquare E Φ v))
    (actualOuterSamePhysicalMassCeiling E Φ) x y x0 u0 (Real.sqrt_nonneg _)
    ⟨Real.sq_sqrt Q.le,rfl⟩

set_option maxHeartbeats 1700000 in
/-- In the single physical mass/phase coordinate end, (Λ/R,σ) have
uniform genuine annular Fréchet jets at every prescribed order.
The compact domain, derivative bounds and pointwise pressure
read all concern exactly the same original E and Φ. -/
theorem actualOuter_original_unit_mass_phase_true_pressure_has_uniform_finite_jets
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    (pos : 0<D.sameADMMass) (q : ℂ) (q0 : Complex.normSq q=1)
    (s : ℝ) (sC : D.cutRadius<s) (s0 : 0<s) (N : ℕ) :
    let μ := D.sameADMMass
    let C := D.A.toPhysicalChart
    let ψ := restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart
    let F := (C.toActualMassUnits μ pos).toActualChargePhase q q0
    let ψ' := ψ ∘ restActualMassCoordinateDilation μ
    let E' := fun z=>F.ernst ψ' (restTimeWrittenSlice (τ/μ) z)
    let Φ' := fun z=>F.complexPotential (restTimeWrittenSlice (τ/μ) z)
    ∃ T≥2,∃ K≥1,∃ A>0,∀ x : SpaceModel,T<‖x‖→
      let B := ball (0:SpaceModel) 2
      let P := actualOuterAnnularErnstPressureFactors ∘ actualOuterAnnularErnstScalars ∘
        actualOuterTrueAnnularErnstInput E' Φ' x
      ContDiffOn ℝ ∞ P B ∧
      ∀ y∈B,(∀ j≤N,‖iteratedFDeriv ℝ j P y‖≤j.factorial*A*K^j) ∧
        let z := actualGraphOuterDilation x (‖x‖/4) y
        let Λ := Real.sqrt (actualOuterSamePhysicalLamSquare E' Φ' z)
        let m := actualOuterSamePhysicalMassCeiling E' Φ' z
        0<Λ ∧ 0<m ∧ P y=(Λ/‖x‖,Λ/(2*m)) := by
  intro μ C ψ F ψ' E' Φ'
  obtain ⟨Tc,Tc2,room⟩ :=
    actualOuter_original_unit_mass_phase_pressure_inputs_in_native_fixed_chamber H τ D pos q q0 s sC s0
  obtain ⟨Tj,_Tj2,k,k1,jet⟩ :=
    actualOuter_original_unit_mass_phase_true_pressure_input_uniform_jets H τ D pos q q0 N
  let T := max Tc Tj
  have T2 : 2≤T := Tc2.trans (le_max_left _ _)
  let I := {x : SpaceModel | T<‖x‖}
  let U := ball (0:SpaceModel) 2
  let G := actualOuterAnnularErnstPressureFactors ∘ actualOuterAnnularErnstScalars
  let P (x : I) := actualOuterTrueAnnularErnstInput E' Φ' x.val
  let e := restActualPhysicalOrientedFarSphericalAverage (C.twoForm true) τ C.orientation s
  let b := restActualPhysicalOrientedFarSphericalAverage (C.twoForm false) τ C.orientation s
  let β := (q*(μ:ℂ)⁻¹)*((e:ℂ)-Complex.I*(b:ℂ))
  let B := 2*(‖β‖+1)
  have B0 : 0≤B := by unfold B; positivity
  have PJ (x : I) := jet x.val ((le_max_right _ _).trans_lt x.property)
  have PV (x : I) : MapsTo (P x) U (actualOuterErnstPhysicalParameterCompact B) :=
    room x.val ((le_max_left _ _).trans_lt x.property)
  obtain ⟨A,A0,H⟩ := actualOuter_actual_normalized_Ernst_factors_same_parameter_uniform_jets P U isOpen_ball B B0 k N
    (fun x=>(PJ x).1) PV (fun x=>(PJ x).2)
  obtain ⟨O,_Oo,KO,GS⟩ := actualOuter_actual_normalized_Ernst_has_common_smooth_pressure_room B B0
  refine ⟨T,T2,k,k1,A,A0,fun x X=>?_⟩
  let X' : I := ⟨x,X⟩
  change ContDiffOn ℝ ∞ (G ∘ P X') U ∧ _
  refine ⟨GS.comp (PJ X').1 (fun _ Y=>KO (PV X' Y)),fun y Y=>⟨H X' y Y,?_⟩⟩
  have nx : x≠0 := norm_pos_iff.mp ((by norm_num : (0:ℝ)<2).trans_le (T2.trans X.le))
  exact actualOuter_same_annular_chamber_reads_true_positive_pressure E' Φ' x y B B0 nx (PV X' Y)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_same_annular_chamber_reads_true_positive_pressure
#print axioms EMClassification.Tod4.actualOuter_original_unit_mass_phase_true_pressure_has_uniform_finite_jets

