import TOD4_GRAPH_ACTUAL_OUTER_SAME_COMPLEX_END_DATA_TO_TRUE_PRESSURE_FACTORS_R3
import integration_tod3.RestActualOriginalReceiptMassUnits
import Mathlib.Analysis.Calculus.ContDiff.Bounds

open Set Filter Function Metric
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification.Tod4
open EMClassification.Tod3.SwitchedFlux EMClassification.Tod3.RestHarmonic
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

private def actualOuterComplexLeftScalar (q : ℂ) : ℂ →L[ℝ] ℂ where
  toLinearMap := {
    toFun := fun z => q*z
    map_add' := fun u v => mul_add q u v
    map_smul' := fun a z => by
      simp only [Algebra.smul_def,RingHom.id_apply]
      ring }
  cont := continuous_const.mul continuous_id

/-- The change of the three fixed-annulus pressure slots in the
original mass units and the original single duality phase. -/
def actualOuterSameReceiptMassPhaseSlots (μ : ℝ) (q : ℂ) :
    ActualOuterErnstAnnularComplexData →L[ℝ] ActualOuterErnstAnnularComplexData :=
  let c := ContinuousLinearMap.fst ℝ (ℂ × ℂ) ℝ
  let L := (actualOuterComplexLeftScalar ((μ:ℂ)⁻¹)).comp ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp c)
  let J := (actualOuterComplexLeftScalar (q*(μ:ℂ)⁻¹)).comp ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp c)
  (L.prod J).prod (μ • ContinuousLinearMap.snd ℝ (ℂ × ℂ) ℝ)

theorem actualOuter_same_receipt_mass_phase_slot_values (μ : ℝ) (q : ℂ)
    (x : ActualOuterErnstAnnularComplexData) :
    actualOuterSameReceiptMassPhaseSlots μ q x =
      ((((μ:ℂ)⁻¹*x.1.1),((q*(μ:ℂ)⁻¹)*x.1.2)), μ*x.2) := rfl

/-- The actual mass-unit chart and duality rotation are read on the
same harmonic original coordinates at the same physical points.
In particular, none of the three annular slots is re-estimated on
a different or already-normalized end. -/
theorem actualOuter_original_receipt_same_rescaled_ernst_pressure_input
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    (pos : 0<D.sameADMMass) (q : ℂ) (q0 : Complex.normSq q=1)
    (x y : SpaceModel) :
    let μ := D.sameADMMass
    let C := D.A.toPhysicalChart
    let ψ := restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart
    let F := (C.toActualMassUnits μ pos).toActualChargePhase q q0
    let ψ' := ψ ∘ restActualMassCoordinateDilation μ
    let E := fun z=>C.ernst ψ (restTimeWrittenSlice τ z)
    let Φ := fun z=>C.complexPotential (restTimeWrittenSlice τ z)
    let E' := fun z=>F.ernst ψ' (restTimeWrittenSlice (τ/μ) z)
    let Φ' := fun z=>F.complexPotential (restTimeWrittenSlice (τ/μ) z)
    actualOuterTrueAnnularErnstInput E' Φ' x y =
      actualOuterSameReceiptMassPhaseSlots μ q (actualOuterTrueAnnularErnstInput E Φ (μ • x) y) := by
  intro μ C ψ F ψ' E Φ E' Φ'
  let P := C.toActualMassUnits μ pos
  have D₀ (z : SpaceModel) : restActualMassCoordinateDilation μ (restTimeWrittenSlice (τ/μ) z)
      = restTimeWrittenSlice τ (μ • z) := rest_mass_actual_dilation_of_real_slice μ τ pos.ne' z
  have En (z : SpaceModel) : E' z=E (μ • z) := by
    have h := (rest_mass_actual_unit_phase_same_Ernst_and_rotated_Phi P q q0 ψ'
      (restTimeWrittenSlice (τ/μ) z)).2
    change E' z = C.ernst ψ (restActualMassCoordinateDilation μ (restTimeWrittenSlice (τ/μ) z)) at h
    rw [D₀] at h
    exact h
  have Φn (z : SpaceModel) : Φ' z=q*Φ (μ • z) := by
    have h := (rest_mass_actual_unit_phase_same_Ernst_and_rotated_Phi P q q0 ψ'
      (restTimeWrittenSlice (τ/μ) z)).1
    change Φ' z=q*C.complexPotential
      (restActualMassCoordinateDilation μ (restTimeWrittenSlice (τ/μ) z)) at h
    rw [D₀] at h
    exact h
  have rμ : ‖μ • x‖=μ*‖x‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos pos]
  let z := actualGraphOuterDilation x (‖x‖/4) y
  have Z : actualGraphOuterDilation (μ • x) (‖μ • x‖/4) y = μ • z := by
    rw [rμ]
    change μ • x + (μ*‖x‖/4) • y = μ • (x + (‖x‖/4) • y)
    rw [smul_add,smul_smul,show μ*‖x‖/4=μ*(‖x‖/4) by ring]
  rw [actualOuter_same_receipt_mass_phase_slot_values]
  let w := actualGraphOuterDilation (μ • x) (‖μ • x‖/4) y
  change (((‖x‖:ℂ)*actualWeakErnstU E' z,(‖x‖:ℂ)*Φ' z),‖x‖⁻¹) =
    (((μ:ℂ)⁻¹*((‖μ • x‖:ℂ)*actualWeakErnstU E w),
       (q*(μ:ℂ)⁻¹)*((‖μ • x‖:ℂ)*Φ w)),μ*(‖μ • x‖)⁻¹)
  have Uw : actualWeakErnstU E' z=actualWeakErnstU E (μ • z) := by
    unfold actualWeakErnstU
    rw [En]
  have Zw : w=μ • z := Z
  rw [Zw,Uw,Φn,rμ,Complex.ofReal_mul]
  have mc : (μ:ℂ)≠0 := Complex.ofReal_ne_zero.mpr pos.ne'
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · field_simp [mc]
  · field_simp [mc]
  · change ‖x‖⁻¹ = μ*(μ*‖x‖)⁻¹
    have hμ : μ≠0 := pos.ne'
    rw [mul_inv_rev,mul_comm (‖x‖⁻¹) μ⁻¹,←mul_assoc,mul_inv_cancel₀ hμ,one_mul]

/-- Postcomposing by the exact physical mass/phase slot map only
multiplies a genuine finite jet bound by its linear operator norm. -/
theorem actualOuter_same_mass_phase_slots_preserve_native_jet_budget
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ : ℝ) (q : ℂ) (P : V → ActualOuterErnstAnnularComplexData)
    (x : V) (j : ℕ) (S : ContDiffAt ℝ ∞ P x) :
    ‖iteratedFDeriv ℝ j (actualOuterSameReceiptMassPhaseSlots μ q ∘ P) x‖ ≤
      ‖actualOuterSameReceiptMassPhaseSlots μ q‖ * ‖iteratedFDeriv ℝ j P x‖ := by
  let L := actualOuterSameReceiptMassPhaseSlots μ q
  have eq := L.iteratedFDeriv_comp_left S (i:=j) (by simp)
  change ‖iteratedFDeriv ℝ j (L ∘ P) x‖ ≤ ‖L‖ * ‖iteratedFDeriv ℝ j P x‖
  rw [eq]
  apply ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro v
  change ‖L (iteratedFDeriv ℝ j P x v)‖ ≤ _ * ∏ i, ‖v i‖
  exact ((L.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ((iteratedFDeriv ℝ j P x).le_opNorm v) (norm_nonneg L))).trans_eq
    (by ring)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_same_receipt_mass_phase_slot_values
#print axioms EMClassification.Tod4.actualOuter_original_receipt_same_rescaled_ernst_pressure_input
#print axioms EMClassification.Tod4.actualOuter_same_mass_phase_slots_preserve_native_jet_budget
