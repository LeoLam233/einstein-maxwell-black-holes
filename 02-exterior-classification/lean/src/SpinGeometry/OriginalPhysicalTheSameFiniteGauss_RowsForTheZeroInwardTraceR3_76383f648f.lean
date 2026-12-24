import C30RSeatSpin.OriginalPhysicalTheSameFourPhaseAndADMCorrectionsPreserveLiteralAlternationAndTheExactRawSeamSpanR2
import C30RSeatSpin.OriginalPhysicalTheSameActualOddFiniteGraphPaysItsZeroSwitchAndExactErnstAdjustedShiftAtTheOriginalFaceR3
import C30RSeatSpin.OriginalPhysicalTheSameFinalTangentPairReadsItsTwoFiniteDiracFormsFromItsOneLiteralOriginalFourFieldArray
import _native_ldh_flux_15.C30RSeatFluxCompatFaceRaise

/-! The actual finite Dirac curvature and Killing covector enter the
signed boundary proof through precisely the same clock-free metric
and the four original physical fields. The raw coefficients are the
explicit composition of the one phase/ADM correction with the same
projective curvature coefficient, not a different field at the seam. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Function Matrix Tod4 SpinClifford SpinEnd RestHarmonic Recovery ChartCovariance
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6500

theorem the_actual_finite_Gauss_shift_and_curvature_supply_the_required_original_raw_four_field_rows_of_the_same_zero_inward_face
    (B : ChartBilinear) (T : SpaceTimeModel) (J : SpaceModel→L[ℝ]SpaceTimeModel)
    (U Φ : ℂ) (F : Ix4→ChartBilinear) (α θ a b : ℝ)
    (uu : U≠0) (qn : 1+B T T≠0) :
    let q := 1+B T T
    let d := Complex.normSq U
    let G₀ := nativeOriginalEndCylinderRankForm B T d
    let R := actualNativeFiniteFaceRankMetric B T d 1
    let H := actualNativeFiniteFaceGram G₀ (fun i=>J (endUnitAxis i))
    let L := (actualNativeFiniteFaceTangentialRank B T 1).comp J
    let e := fun v=>knActualPhysicalClockFreeHorizontalFaceRank B T (J v)
    let C := actualFiniteSignedPhaseAndADMCorrectedInputs F α θ a b
    let curv := fun i j=>∑ k:Ix4,actualSpinOriginalFiniteFaceCurvatureFourRealCoefficients U Φ q k*
      C k (e (endUnitAxis i)) (e (endUnitAxis j))
    let s := fun i=>B T (J (endUnitAxis i))/q
    (∀v : Tangent,v≠0→0<spinPhysicalQuadratic H v) →
    H=actualNativeFiniteFaceGram R (fun i=>J (endUnitAxis i)) ∧
    (∀v : SpaceModel,v≠0→0<R (J v) (J v)) ∧
    (∀i,s i=(q/d)*R T (J (endUnitAxis i))) ∧
    ∃c : Ix4→ℝ,∀i j,curv i j=∑ k : Ix4,c k*F k (L (endUnitAxis i)) (L (endUnitAxis j)) := by
  intro q d G₀ R H L e C curv s pos
  have rEq : G₀=R := by
    simp only [G₀,R,nativeOriginalEndCylinderRankForm,actualNativeFiniteFaceRankMetric,one_mul]
  have hin : H=actualNativeFiniteFaceGram R (fun i=>J (endUnitAxis i)) := by
    change actualNativeFiniteFaceGram G₀ (fun i=>J (endUnitAxis i))=_
    rw [rEq]
  have eEq (v : SpaceModel) : e v=L v := by
    change J v+(-(1+B T T)⁻¹ * B T (J v)) • T=J v-(1/(1+1*B T T)*B T (J v)) • T
    rw [one_mul,one_div,neg_mul,neg_smul,sub_eq_add_neg]
  have dn : d≠0 := (Complex.normSq_pos.mpr uu).ne'
  refine ⟨hin,?_,?_,?_⟩
  · intro v vn
    have vo : v.ofLp≠0 := fun z=>vn (congrArg (WithLp.toLp 2) z)
    rw [actual_native_the_true_finite_face_written_Gram_reads_the_same_actual_quadratic_on_every_section_tangent,
      ←hin]
    exact pos v.ofLp vo
  · intro i
    have rq : R T (J (endUnitAxis i))=(d/q^2)*B T (J (endUnitAxis i)) := by
      simpa only [R,q,one_mul] using
        actual_native_the_same_clock_free_rank_metric_pairs_the_actual_Killing_column_with_the_original_covector
          B T (J (endUnitAxis i)) d 1 (by simpa only [one_mul] using qn)
    change B T (J (endUnitAxis i))/q=(q/d)*R T (J (endUnitAxis i))
    rw [rq]
    field_simp [show q≠0 from qn,dn] <;> ring
  · let k := actualSpinOriginalFiniteFaceCurvatureFourRealCoefficients U Φ q
    refine ⟨fun j=>∑ i:Ix4,k i*actualFiniteSignedPhaseCorrectionCoefficient α θ a b i j,?_⟩
    intro i j
    change (∑ h:Ix4,k h*actualFiniteSignedPhaseAndADMCorrectedInputs F α θ a b h
      (e (endUnitAxis i)) (e (endUnitAxis j)))=_
    simp only [eEq]
    exact every_actual_linear_read_of_the_same_finite_Dirac_corrected_fields_uses_only_its_original_four_raw_rows
      F α θ a b k (L (endUnitAxis i)) (L (endUnitAxis j))

#print axioms the_actual_finite_Gauss_shift_and_curvature_supply_the_required_original_raw_four_field_rows_of_the_same_zero_inward_face
end
end EMClassification.Tod3.C30RSeatFlux
