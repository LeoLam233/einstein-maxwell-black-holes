import TOD2_FORWARD_KN_ACTUAL_BOTH_GENUINE_ORIGINAL_PROJECTIVE_FIELDS_AND_THE_UNINTEGRATED_DIRAC_CURRENTS_HAVE_LITERAL_CLOCK_FREE_READS_ON_EVERY_PAIR_H833E976EDB_M107
import _native_ldh_flux_15.C30RSeatFluxProjectivePairValue
import _native_ldh_flux_15.C30RSeatFluxActualGraphClock

/-! The two finite one-sided Dirac fields are read from the actual late
stationary section by the same four original oriented spacetime forms.
Use the already established clock-free physical identities; only a
two-real-coordinate conversion is needed for the finite inward room. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix Tod4 SpinClifford SpinEnd RestHarmonic Recovery ChartCovariance StationaryRicci StationaryTransform StationaryRotation KNConverse
open scoped Topology ContDiff BigOperators Manifold Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 7000
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][TopologicalSpace S][ChartedSpace E M][ChartedSpace V S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

def actualSameFinalOriginalFourPhysicalFormSlots (H:ClassificationInput (M:=M) (S:=S)){τ:ℝ}
    (D:RestActualOriginalPhysicalEndReceipt H τ)(θ:ℝ)(x:M):Ix4→ChartBilinear:=
  let α:=D.a⁻¹
  let H':=knActualInputAtPositiveMarkedStationaryClock H α (inv_pos.mpr D.a0)
  let reg:H'.outside=H.outside:=kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α (inv_pos.mpr D.a0) H.R
  let o:=knActualOrientationOnIdenticalOriginalRegion reg D.orientation
  let e:=fun z=>α*D.electric z
  let b:=fun z=>α*D.magnetic z
  let raw:=actualRecoveryUnrotateTensor H.F (actualOrientedDual D.orientation H.g H.F) (Real.cos θ) (-Real.sin θ)
  ![raw x,actualOrientedDual D.orientation H.g raw x,knActualPhysicalCorrectedRealTwo H' o e b x,actualCorrectedTwistTwo H' o e b x]

theorem the_actual_final_section_reads_its_original_horizontal_finite_curvature_and_electric_forms_from_the_same_physical_four_slots
    (H:ClassificationInput (M:=M) (S:=S)){τ:ℝ}(D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen)(sec:∀q,H.actualOrbitProjection (σ q)=q):
    letI:ChartedSpace V (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let κ:=fun q=>(σ q).val
    ContMDiff CutModel STModel ∞ σ → ∀(q:OrbitSpace H.flow H.outside)(θ:ℝ),
    let x:=κ q
    let J:=mfderiv CutModel STModel κ q
    let T:=D.a⁻¹ • H.T x
    let U:=(1-knActualRawPhysicalMarkedErnst H D x)/2
    let φ:=Complex.mk (Real.cos θ) (Real.sin θ)*knActualOriginalCoulombPotentialAt H D x
    let h:=1+H.g x T T
    let L:=knActualPhysicalClockFreeHorizontalFaceRank (H.g x) T
    let F:=actualSameFinalOriginalFourPhysicalFormSlots H D θ x
    let Q:=knActualGlobalOriginalHorizontalCurvatureAndPairedElectricAt H D σ θ x
    U≠0 → ∀ v w:V,
      Q.1 (J v) (J w)=(∑i:Ix4,actualSpinOriginalFiniteFaceCurvatureFourRealCoefficients U φ h i*F i (L (J v)) (L (J w))) ∧
      Q.2 (J v) (J w)=trueFinitePairedElectricFormValue U φ h F (L (J v)) (L (J w)):=by
  letI:ChartedSpace V (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro κ smooth q θ x J T U φ h L F Q un v w
  obtain ⟨_,_,flat⟩ :=
    from_the_original_ADM_clock_and_true_smooth_section_alone_its_tangent_time_rows_and_Killing_time_row_are_exact H D σ sec smooth q
  let a := J v
  let b := J w
  let f := fun i : Ix4 =>F i (L a) (L b)
  let μ := -(star U/(2*U))
  let Z₂ := μ*Complex.mk (f 2) (f 3)
  let Z₁ := star U*Complex.mk (f 0) (f 1)-φ*Z₂
  let Ω := (-(2*Complex.normSq U/h))*(Z₂.re+(φ/U).re*Z₁.re+(φ/U).im*Z₁.im)
  let β := (1-1/U).im
  have beta : (-(1-U)/U : ℂ)=1-1/U := by
    field_simp [un] <;> ring
  have real :=
    kn_actual_the_full_original_horizontal_projective_pair_and_Dirac_currents_on_the_two_actual_spatial_tangents_of_any_section_are_exactly_the_clock_free_original_Faraday_and_Komar_values_with_the_true_marked_quotients
      H D σ θ x a b un (flat v) (flat w)
  have readΩ : Q.1 a b=Ω := real.2.2.1
  have readB : Q.2 a b=Z₂.im-(β/2)*Ω := by
    have eq := real.2.2.2
    change Q.2 a b=Z₂.im-(((-(1-U)/U).im)/2)*Ω at eq
    rwa [beta] at eq
  let S := (knActualBilinearComplexRankReal (F 2) (F 3) L μ,
    knActualBilinearComplexRankImag (F 2) (F 3) L μ)
  let F₀ := (knActualBilinearComplexRankReal (F 0) (F 1) L (star U),
    knActualBilinearComplexRankImag (F 0) (F 1) L (star U))
  let P := knActualComplexTwoFormsPlusMultiple F₀ S (-φ)
  let Q₀ := knActualPhysicalCurvatureAndElectricPair (h/(2*Complex.normSq U)) β (φ/U) P S
  have sR : S.1 a b=Z₂.re := by
    change μ.re*f 2-μ.im*f 3=_
    rw [show Z₂.re=μ.re*f 2-μ.im*f 3 by exact Complex.mul_re _ _]
  have sI : S.2 a b=Z₂.im := by
    change μ.im*f 2+μ.re*f 3=_
    simp only [Z₂,Complex.mul_im] <;> ring
  have pR : P.1 a b=Z₁.re := by
    change (star U).re*f 0-(star U).im*f 1+(-φ).re*S.1 a b-(-φ).im*S.2 a b=_
    rw [sR,sI]
    simp only [Z₁,Complex.sub_re,Complex.mul_re,Complex.neg_re,Complex.neg_im]
    ring
  have pI : P.2 a b=Z₁.im := by
    change (star U).im*f 0+(star U).re*f 1+(-φ).im*S.1 a b+(-φ).re*S.2 a b=_
    rw [sR,sI]
    simp only [Z₁,Complex.sub_im,Complex.mul_im,Complex.neg_re,Complex.neg_im]
    ring
  have qR : Q₀.1 a b=Ω := by
    change (-(h/(2*Complex.normSq U))⁻¹)*(S.1 a b+(φ/U).re*P.1 a b+(φ/U).im*P.2 a b)=_
    rw [inv_div,sR,pR,pI] <;> rfl
  have qE : Q₀.2 a b=Z₂.im-(β/2)*Ω := by
    change S.2 a b-(β/2)*Q₀.1 a b=_
    rw [qR,sI]
  have paid := both_actual_projective_four_dimensional_tensors_on_one_original_rank_map_have_the_same_four_form_curvature_and_electric_read
    U φ h F L a b
  change Q₀.1 a b=(∑ i:Ix4,actualSpinOriginalFiniteFaceCurvatureFourRealCoefficients U φ h i*f i) ∧
    Q₀.2 a b=trueFinitePairedElectricFormValue U φ h F (L a) (L b) at paid
  exact ⟨readΩ.trans (qR.symm.trans paid.1),readB.trans (qE.symm.trans paid.2)⟩

#print axioms the_actual_final_section_reads_its_original_horizontal_finite_curvature_and_electric_forms_from_the_same_physical_four_slots
end
end EMClassification.Tod3.C30RSeatFlux
