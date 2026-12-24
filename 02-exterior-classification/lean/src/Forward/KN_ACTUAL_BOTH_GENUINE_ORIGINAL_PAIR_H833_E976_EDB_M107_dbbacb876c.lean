import TOD2_FORWARD_KN_ACTUAL_THE_TWO_TRUE_PROJECTIVE_MAXWELL_FIELDS_AND_THEIR_PAIRED_ELECTRIC_AND_CURVATURE_CURRENTS_ARE_ALTERNATING_ON_EVERY_ORIGIN_H2A4F2D6B67_M106
import TOD2_FORWARD_KN_ACTUAL_EVERY_GENUINE_SMOOTH_HORIZONTAL_SECTION_OF_THE_ORIGINAL_ADM_DATA_HAS_A_TRULY_CLOCK_FREE_PAIR_OF_SPATIAL_PROJECTIVE_MAXW_HA289F9D761_M102
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford StationaryRotation StationaryTransform StationaryRicci ChartCovariance KNConverse
open scoped Topology ContDiff Matrix BigOperators Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace E M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def knActualComplexPhysicalTwoRead (F K:ChartBilinear) (v w:E):ℂ:=Complex.mk (F v w) (K v w)

theorem kn_actual_the_full_original_horizontal_projective_pair_and_Dirac_currents_on_the_two_actual_spatial_tangents_of_any_section_are_exactly_the_clock_free_original_Faraday_and_Komar_values_with_the_true_marked_quotients
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (θ:ℝ) (x:M) (v w:TVec x):
    let α:=D.a⁻¹
    let H':=knActualInputAtPositiveMarkedStationaryClock H α (inv_pos.mpr D.a0)
    let reg:H'.outside=H.outside:=kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α (inv_pos.mpr D.a0) H.R
    let o:=knActualOrientationOnIdenticalOriginalRegion reg D.orientation
    let a:=fun z=>α*D.electric z
    let b:=fun z=>α*D.magnetic z
    let KR:=knActualPhysicalCorrectedRealTwo H' o a b
    let KI:=actualCorrectedTwistTwo H' o a b
    let F:=actualRecoveryUnrotateTensor H.F (actualOrientedDual D.orientation H.g H.F) (Real.cos θ) (-Real.sin θ)
    let J:=actualOrientedDual D.orientation H.g F
    let U:=(1-knActualRawPhysicalMarkedErnst H D x)/2
    let φ:=Complex.mk (Real.cos θ) (Real.sin θ)*knActualOriginalCoulombPotentialAt H D x
    let T:=α • H.T x
    let dt:E→L[ℝ]ℝ:=mfderiv STModel RModel (actualRecoveryOriginalSectionClock H D σ) x
    let G:=H.g x
    let L:=knActualPhysicalClockFreeHorizontalFaceRank G T
    let Z₂:= -(star U/(2*U))*knActualComplexPhysicalTwoRead (KR x) (KI x) (L v) (L w)
    let Z₁:=star U*knActualComplexPhysicalTwoRead (F x) (J x) (L v) (L w)-φ*Z₂
    let Ω:= -(2*Complex.normSq U/(1+G T T))*(Z₂.re+(φ/U).re*Z₁.re+(φ/U).im*Z₁.im)
    let β:=(-(1-U)/U).im
    let A:=knActualGlobalOriginalHorizontalFirstFieldAt H D σ θ x
    let B:=knActualGlobalOriginalHorizontalSecondFieldAt H D σ x
    let R:=knActualGlobalOriginalHorizontalCurvatureAndPairedElectricAt H D σ θ x
    U≠0 → dt v=0 → dt w=0 →
      knActualComplexPhysicalTwoRead B.1 B.2 v w=Z₂ ∧ knActualComplexPhysicalTwoRead A.1 A.2 v w=Z₁ ∧
      R.1 v w=Ω ∧ R.2 v w=Z₂.im-(β/2)*Ω:=by
  intro α H' reg o a b KR KI F J U φ T dt G L Z₂ Z₁ Ω β A B R un vh wh
  let d:=Complex.normSq (chiAngle U (Real.pi/2))
  let K:=knActualOriginalSectionRankCLM T (knActualOriginalSectionPrimitiveCLM G T dt d) d
  have dz:d≠0:=by
    change Complex.normSq (chiAngle U (Real.pi/2))≠0
    rw [kn_sZero_actual_angle_uses_U]
    exact (Complex.normSq_pos.mpr un).ne'
  have vr:K v=L v:=kn_actual_on_every_real_section_direction_the_original_unintegrated_rank_gives_the_same_intrinsic_clock_free_face_vector_independently_of_the_stationary_exterior_clock_jet_and_of_the_projective_denominator G T dt d dz v vh
  have wr:K w=L w:=kn_actual_on_every_real_section_direction_the_original_unintegrated_rank_gives_the_same_intrinsic_clock_free_face_vector_independently_of_the_stationary_exterior_clock_jet_and_of_the_projective_denominator G T dt d dz w wh
  have rank(F₀ E₀:ChartBilinear) (c:ℂ):
      knActualComplexPhysicalTwoRead (knActualBilinearComplexRankReal F₀ E₀ K c) (knActualBilinearComplexRankImag F₀ E₀ K c) v w=
        c*knActualComplexPhysicalTwoRead F₀ E₀ (L v) (L w):=by
    apply Complex.ext
    · change c.re*F₀ (K v) (K w)-c.im*E₀ (K v) (K w)=_
      rw [vr,wr]; rfl
    · change c.im*F₀ (K v) (K w)+c.re*E₀ (K v) (K w)=_
      rw [vr,wr,Complex.mul_im]
      change _=c.re*E₀ (L v) (L w)+c.im*F₀ (L v) (L w)
      ring
  have second:knActualComplexPhysicalTwoRead B.1 B.2 v w=Z₂:=rank (KR x) (KI x) _
  let P:=knActualComplexPhysicalHorizontalRankAt H D σ F J (fun z=>star ((1-knActualRawPhysicalMarkedErnst H D z)/2)) x
  have ph:knActualComplexPhysicalTwoRead P.1 P.2 v w=star U*knActualComplexPhysicalTwoRead (F x) (J x) (L v) (L w):=rank (F x) (J x) _
  have first:knActualComplexPhysicalTwoRead A.1 A.2 v w=Z₁:=by
    change knActualComplexPhysicalTwoRead A.1 A.2 v w=star U*knActualComplexPhysicalTwoRead (F x) (J x) (L v) (L w)-φ*Z₂
    rw [←ph,←second]
    apply Complex.ext
    · change P.1 v w+(-φ).re*B.1 v w-(-φ).im*B.2 v w=_;rw [Complex.sub_re,Complex.mul_re]
      change P.1 v w+(-φ.re)*B.1 v w-(-φ.im)*B.2 v w=P.1 v w-(φ.re*B.1 v w-φ.im*B.2 v w)
      ring
    · change P.2 v w+(-φ).im*B.1 v w+(-φ).re*B.2 v w=_;rw [Complex.sub_im,Complex.mul_im]
      change P.2 v w+(-φ.im)*B.1 v w+(-φ.re)*B.2 v w=P.2 v w-(φ.re*B.2 v w+φ.im*B.1 v w)
      ring
  have q:writtenAngleQFirst U φ (Real.pi/2)=φ/U:=by simp [writtenAngleQFirst,sinAngle,kn_sZero_actual_angle_uses_U]
  have b₂:(writtenAngleQSecond U (Real.pi/2)).im=β:=by
    apply congrArg Complex.im
    simp only [writtenAngleQSecond,cosAngle,Real.cos_pi_div_two,Complex.ofReal_zero,add_zero,kn_sZero_actual_angle_uses_U]
    field_simp [un]
    ring
  have cur:R.1 v w=Ω:=by
    change (-((1+G T T)/(2*Complex.normSq U))⁻¹)*(B.1 v w+(writtenAngleQFirst U φ (Real.pi/2)).re*A.1 v w+(writtenAngleQFirst U φ (Real.pi/2)).im*A.2 v w)=_
    rw [inv_div,q,show B.1 v w=Z₂.re from congrArg Complex.re second,show A.1 v w=Z₁.re from congrArg Complex.re first,show A.2 v w=Z₁.im from congrArg Complex.im first]
  refine ⟨second,first,cur,?_⟩
  change B.2 v w-((writtenAngleQSecond U (Real.pi/2)).im/2)*R.1 v w=_
  rw [show B.2 v w=Z₂.im from congrArg Complex.im second,b₂,cur]
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_full_original_horizontal_projective_pair_and_Dirac_currents_on_the_two_actual_spatial_tangents_of_any_section_are_exactly_the_clock_free_original_Faraday_and_Komar_values_with_the_true_marked_quotients
