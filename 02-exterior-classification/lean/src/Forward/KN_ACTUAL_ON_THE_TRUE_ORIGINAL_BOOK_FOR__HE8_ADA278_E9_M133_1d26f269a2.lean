import TOD2_FORWARD_KN_ACTUAL_ONE_ORIGINAL_ERNS_T_SECTION_PRODUCES_ITS_NATIVE_RICCI_SCALAR_AND_REAL_RAISED_CURVATURE_DIVERGENCE_AND_THE_TRUE_CORRECTE_H88FBEBD3AF_M123
import TOD2_FORWARD_KN_ACTUAL_THE_TRUE_HORIZONTAL_CORRECTED_SHAPE_HAS_IDENTICALLY_THE_PHYSICAL_MEAN_CURVATURE_OF_THE_ORIGINAL_SPACELIKE_SECTION_IN_IT_H242003BACC_M104
import TOD2_FORWARD_KN_ACTUAL_THE_SOURCE_SPACELIKE_HORIZONTAL_GRAPH_AND_ORIGINAL_CONTACT_GIVE_A_SINGLE_SAME_PAIR_SLOT_WITH_ALL_FOUR_PHYSICAL_MAXWELL__H72ECCE3EBE_M110
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 RestHarmonic StationaryRicci StationaryRotation StationaryTransform StationaryPrimitive SpatialChartCovariance ChartCovariance PairedGeometry SpinClifford SpinEnd SwitchedFlux KNConverse
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000
local notation "E" => SpaceTimeModel

theorem kn_actual_actual_maximality_of_the_original_spacelike_horizontal_section_turns_the_source_Gauss_equation_into_exactly_the_half_scalar_curvature_of_its_own_unrefflected_native_paired_slot_before_zero_cost
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F K:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F K)
    (safe:∀z∈Ω,0<1+g z 0 0) (x:E) (hx:x∈Ω):
    let U:=originalU Er
    let t:=Real.pi/2
    let D:=registeredAngleD U t
    let w:=actualRecoveryNativeGaugeFromOldMetric g D
    let G:=registeredAngleMetric g U (fun _=>w) t
    let SR:=actualRecoveryPrescribedNativeSpatialCurvature w U K
    let π:=restActualGraphProjection
    let ι:=restTimeWrittenSlice 0
    let h:=fun y=>restMassPhysicalSpatialBlock G (ι y)
    let X:=fun y=> (actualRecoveryTrueProductShift G (ι y)).ofLp
    let Q:=fun y=>SR (ι y)
    let Nw:=fun _:ℝ=>w
    let M:=knActualNativeHorizontalSpinTetrad G x
    let L:=actualRecoveryNativeSpatialFrameBlock M
    let K₀:=knActualOrthonormalCorrectedHorizontalShapeInTrueFrame G SR M x
    let v:=L⁻¹ *ᵥ (actualRecoveryTrueProductShift G x).ofLp
    let c₀:=actualRecoveryNativeCurvatureInTrueFrame (SR x) M
    let Z:=fun y=>(h y)⁻¹ *ᵥ (Q y *ᵥ X y)
    let Fnw:=readRealTwo (registeredAngleFirst U Φ F K Nw t)
    let Fsw:=readRealTwo (registeredAngleSecond U K Nw t)
    let e:=fun B:Cov2=>actualPairElectricWritten B x M
    let m:=fun B:Cov2=>actualPairMagneticWritten G B x M 1
    let _qa:=writtenAngleQFirst (U x) (Φ x) t
    let _za:=writtenAngleQSecond (U x) t
    let _Na:=restMassTrueGraphLapse G x
    let V₁:=fun y=>Φ y/U y
    let V₂:=knActualOriginalReducedSecondPotential Er
    let Kslice:=knActualNativeOriginalSliceCoordinateShape G x
    (∀y,ι y∈Ω → ∀u:Tangent,u≠0→0<spinPhysicalQuadratic (h y) u) →
    Matrix.trace ((restMassPhysicalSpatialBlock G x)⁻¹*Kslice)=0 →
    ∀S:ActualPairSlot,S.E₁=e Fnw → S.B₁=m Fnw → S.magnetic=m Fsw → S.c=c₀ → S.K₂=matrixSq K₀ →
      knActualPairedSlotReadsItsOriginalHorizontalShapeBeforeCurvatureVanishes S G Fnw Fsw SR 1 V₁ V₂ x →
      (∑ i:Ix3,K₀ i i)=0 ∧
      halfScalarCurvature S (e Fsw) v (V₂ x).im (actualHorizontalIntrinsicDivergence h Z (π x))=
        actualNativeFullScalarCurvature h (π x)/2:=by
  intro U t D w G SR π ι h X Q Nw M L K₀ v c₀ Z Fnw Fsw e m qa za Na V₁ V₂ Kslice hp max S se sb sb₂ sc sk slot
  obtain ⟨zz,_,hh,_,_⟩:=kn_actual_the_one_original_Ernst_chart_projects_every_event_into_its_own_zero_clock_section_and_has_exactly_the_same_projected_native_metric_shift_and_measured_curvature_there_including_the_true_gauge_first_derivatives Ω g Er Φ F K P safe x hx
  have sp:∀u:Tangent,u≠0→0<spinPhysicalQuadratic (restMassPhysicalSpatialBlock G x) u:=by rw [←hh];exact hp (π x) zz
  have reg:=actual_recovery_the_true_prescribed_native_gauge_has_its_entire_Levi_Civita_connection_from_the_original_physical_chart Ω g Er Φ F K P safe
  have sy:(G x).transpose=G x:=actual_registered_metric_symmetry g U Nw P.gSymm t x
  have zero:(∑ i:Ix3,K₀ i i)=0:=(kn_actual_the_corrected_horizontal_shape_in_the_actual_positive_source_spin_tetrad_has_exactly_the_true_inverse_metric_trace_of_the_original_section_shape_before_its_curvature_vanishes G SR x (reg.2.2 x hx) (reg.2.1 x hx) sy sp).trans max
  obtain ⟨sn,sa,sj,spr,_⟩:=slot
  have eq:=kn_actual_the_original_positive_horizontal_section_on_its_true_zero_clock_has_the_full_intrinsic_scalar_Gauss_identity_with_native_Ricci_its_native_raised_twist_shift_divergence_and_the_actual_corrected_original_shape_and_both_physical_fields_before_any_spinor Ω g Er Φ F K P safe x hx hp
  have un:=actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator Ω g Er Φ F K P x hx (safe x hx)
  have p₁:qa=V₁ x:=by simp [qa,t,V₁,writtenAngleQFirst,sinAngle,kn_sZero_actual_angle_uses_U]
  have p₂:za=V₂ x:=by
    change 1-(1+cosAngle t)/chiAngle (U x) t= -(sinAngle t)*(1-U x)/chiAngle (U x) t
    rw [show cosAngle t=0 by simp [t,cosAngle],show sinAngle t=1 by simp [t,sinAngle],kn_sZero_actual_angle_uses_U]
    have une : U x ≠ 0 := un
    field_simp [une]
    ring_nf
  change actualNativeFullScalarCurvature h (π x)/2=
        sq3 (e Fsw)+sq3 (m Fsw)+(sq3 (e Fnw)+sq3 (m Fnw))+
        (matrixSq K₀-(∑i:Ix3,K₀ i i)^2)/2-actualHorizontalIntrinsicDivergence h Z (π x)-
        (Na^2*sq3 c₀+(dot3 v c₀)^2)/4+dot3 c₀ (za.re • m Fsw+qRaw qa.re qa.im (e Fnw) (m Fnw)-za.im • e Fsw) at eq
  rw [zero,p₁,p₂] at eq
  refine ⟨zero,?_⟩
  rw [eq]
  unfold halfScalarCurvature
  rw [se,sb,sb₂,sc,sk,sn,sa,sj,spr,neg_neg]
  dsimp only [Na, dot3]
  ring
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_actual_maximality_of_the_original_spacelike_horizontal_section_turns_the_source_Gauss_equation_into_exactly_the_half_scalar_curvature_of_its_own_unrefflected_native_paired_slot_before_zero_cost
