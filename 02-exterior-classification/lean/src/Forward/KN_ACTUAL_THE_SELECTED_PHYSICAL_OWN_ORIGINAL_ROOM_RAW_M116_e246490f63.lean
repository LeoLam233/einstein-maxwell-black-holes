import TOD2_FORWARD_KN_ACTUAL_ONE_REAL_ORIGINAL_ERNST_SOURCE_PAYS_THE_SAME_PAIRED_DIRAC_ELECTRIC_FIELD_ITS_CLOSED_CURVATURE_AND_THEIR_TWO_NATIVE_DIVE_H59F45D1140_M105
import TOD2_FORWARD_KN_ACTUAL_THE_REAL_RAISED_HORIZONTAL_CURVATURE_APPLIED_TO_THE_TRUE_SHIFT_IS_THE_SPIN_FRAME_IMAGE_OF_THE_VERY_SAME_DIRAC_CROSS_PRO_H634AFF7292_M104
import TOD2_FORWARD_KN_ACTUAL_ON_ANY_GENUINE_HORIZONTAL_SECTION_WITH_ITS_ORIGINAL_CONTACT_BOUND_ALL_ORIGINAL_MAXWELL_AND_CURVATURE_AND_SHAPE_SLOTS_OF_THE_DIRAC_BULK_ARE_CONSTRUCTED_BEFORE_RIGIDITY_M101
import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_SPACELIKE_HORIZONTAL_GRAPH_HAS_THE_FULL_NONSTATIC_LAPSE_GRADIENT_IN_ITS_GENUINE_PAIRED_DIRAC_BULK_SLOT_BEF_HD3C9950E42_M107
import TOD2_FORWARD_KN_ACTUAL_THE_TRUE_SECOND_MAXWELL_CONTRACTION_SUPPLIES_ALL_ORIGINAL_HORIZONTAL_DP_AND_DB_ROWS_IN_THE_PREFERRED_FUTURE_TRIAD_BEFOR_H5802B0A33F_M97
import TOD2_FORWARD_KN_ACTUAL_THE_SOURCE_SPACELIKE_HORIZONTAL_GRAPH_AND_ORIGINAL_CONTACT_GIVE_A_SINGLE_SAME_PAIR_SLOT_WITH_ALL_FOUR_PHYSICAL_MAXWELL__H72ECCE3EBE_M110
import TOD2_FORWARD_KN_ACTUAL_THE_TWIST_FREE_SECOND_PROJECTIVE_POTENTIAL_OF_THE_ONE_ORIGINAL_HORIZONTAL_SECTION_IS_A_SINGLE_ORBIT_FUNCTION_READ_IN_EV_H0E44174539_M114
import integration_tod3.RecoveryActualBothPhysicalMaxwellPairsAndTheTrueCurvatureMeasuredByTheSameDiracSlotSupplyAllRequiredNativeCosts
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd PairedGeometry SwitchedFlux StationaryRotation StationaryTransform StationaryRicci ChartCovariance KNConverse
open EMClassification.PairedFlux
open scoped Topology ContDiff BigOperators Manifold Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
local notation "E" => SpaceTimeModel

def KnActualAllPhysicalDiracRowsInTheSameTrueOriginalSource (S:ActualPairSlot) (D:M3) (e X db:V3) (b m₀:ℝ)
    (G F₁ F₂:Cov2) (C:E→M3) (φ:E→ℂ) (y:E):Prop:=
  let J:=knActualNativeHorizontalSpinTetrad G y
  let L:=actualRecoveryNativeSpatialFrameBlock J
  0<J.det ∧ ηLorentzFour=J.transpose*G y*J ∧ (∀i:Ix3,J 0 i.succ=0) ∧
    J *ᵥ frameUnit 0=(restMassTrueGraphNormal G y).ofLp ∧
    D=knActualOrthonormalCorrectedHorizontalShapeInTrueFrame G C J y ∧ matrixSq D=S.K₂ ∧
    e=actualPairElectricWritten F₂ y J ∧ X=L⁻¹ *ᵥ (actualRecoveryTrueProductShift G y).ofLp ∧
    b=(φ y).im ∧ S.E₁=actualPairElectricWritten F₁ y J ∧
    S.B₁=actualPairMagneticWritten G F₁ y J 1 ∧ S.magnetic=actualPairMagneticWritten G F₂ y J 1 ∧
    S.c=actualRecoveryNativeCurvatureInTrueFrame (C y) J ∧ S.m=m₀ ∧
    db=L.transpose *ᵥ actualNativeScalarAxisDifferential (fun v=>(φ (restTimeWrittenSlice 0 v)).im) (restActualGraphProjection y)

theorem kn_actual_all_genuine_registered_four_dimensional_rows_in_one_original_horizontal_source_pay_the_same_true_space_time_spin_recovery_measurement_without_a_new_tetrad_or_a_new_pair_of_Maxwell_fields
    (S:ActualPairSlot) (D:M3) (e X db:V3) (b m₀:ℝ) (G F₁ F₂:Cov2) (C:E→M3) (φ:E→ℂ) (y:E)
    (h:KnActualAllPhysicalDiracRowsInTheSameTrueOriginalSource S D e X db b m₀ G F₁ F₂ C φ y):
    ActualRecoveryTrueNativeNormalReadsOneAndTheSameGrowingSpinSlot S G F₁ F₂ C 1 y:=by
  obtain ⟨pos,eta,axes,n,_,dk,_,_,_,f₁,m₁,m₂,c,_,_⟩:=h
  exact ⟨knActualNativeHorizontalSpinTetrad G y,eta,(by simpa only [one_mul] using pos),n,axes,D,dk,f₁.symm,m₁.symm,m₂.symm,c.symm⟩

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace E M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def KnActualTheChosenDiracSlotHasItsGenuineOriginalSourceAt
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (θ:ℝ) (q:OrbitSpace H.flow H.outside) (S₀:ActualPairSlot) (K₀:M3) (Ef X db:V3) (β₀:ℝ):Prop:=
  letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  let e:=C.chart q
  let α:=D.a⁻¹
  let H':=knActualInputAtPositiveMarkedStationaryClock H α (inv_pos.mpr D.a0)
  let reg:H'.outside=H.outside:=kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α (inv_pos.mpr D.a0) H.R
  let pt:H'.outside:=⟨(σ q).val,reg.symm ▸ (σ q).property⟩
  let s:=fun z:E=>(restMassActualProductChartRead (actualRecoveryNativeSectionAdaptedProduct H D σ) e α z).val
  ∃N:ActualAffinePhysicalBox H' pt,
    let Er:=knActualRawPhysicalMarkedErnst H D ∘ s
    let U:=originalU Er
    let F₀:=actualRecoveryUnrotateTensor H.F (actualOrientedDual D.orientation H.g H.F) (Real.cos θ) (-Real.sin θ)
    let Φ:=fun z:E=>Complex.mk (Real.cos θ) (Real.sin θ)*N.originalPhi (fun v=>α*D.electric v) (fun v=>α*D.magnetic v) z
    let F:=actualRecoveryNativeOriginalComplexTensor s F₀ (actualOrientedDual D.orientation H.g F₀)
    let K:=N.originalCorrected (fun v=>α*D.electric v) (fun v=>α*D.magnetic v)
    let t:=Real.pi/2
    let w:=actualRecoveryNativeGaugeFromOldMetric N.metric (registeredAngleD U t)
    let G:=registeredAngleMetric N.metric U (fun _=>w) t
    let C₀:=actualRecoveryPrescribedNativeSpatialCurvature w U K
    let Rv:=registeredAngleSecond U K (fun _=>w) t
    let y:=restTimeWrittenSlice 0 (e q)
    N.q=e q ∧ (∀z,(N.read z).val=s z) ∧ y∈N.dom ∧
      ActualOriginalRotationChart N.dom N.metric Er Φ F K ∧ (∀z∈N.dom,0<1+N.metric z 0 0) ∧
      C.metric q (e q)=restMassPhysicalSpatialBlock G y ∧
      KnActualAllPhysicalDiracRowsInTheSameTrueOriginalSource S₀ K₀ Ef X db β₀ ((1+N.metric y 0 0)/(2*registeredAngleD U t y)) G
        (readRealTwo (registeredAngleFirst U Φ F K (fun _=>w) t)) (readRealTwo Rv) C₀
        (knActualOriginalReducedSecondPotential Er) y
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_all_genuine_registered_four_dimensional_rows_in_one_original_horizontal_source_pay_the_same_true_space_time_spin_recovery_measurement_without_a_new_tetrad_or_a_new_pair_of_Maxwell_fields
