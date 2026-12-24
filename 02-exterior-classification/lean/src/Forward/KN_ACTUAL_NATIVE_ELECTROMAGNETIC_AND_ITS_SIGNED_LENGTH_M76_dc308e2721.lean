import TOD2_FORWARD_KN_ACTUAL_A_GENUINE_NEGATIVE_INVERSE_NORM_OF_THE_FOUR_RADIAL_COVECTOR_ROWS_PRODUCES_THE_TRUE_TIMELIKE_DUAL_OF_THE_PHYSICAL_SCALAR_ITSELF_UNDER_A_REAL_CHART_M76
import TOD2_FORWARD_KN_ACTUAL_ALL_FOUR_DERIVATIVES_OF_THE_TRUE_REGISTERED_RADIAL_ERNST_POTENTIAL_HAVE_THE_OLD_INVERSE_NORM_D_TIMES_N_SQUARED_W_MINUS_K_SQUARED_IN_EVERY_ORIGINAL_GAUSS_ROOM_M75
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd StationaryRicci StationaryTransform ChartCovariance PairedGeometry StationaryRotation StationaryPrimitive SwitchedFlux KNConverse EMClassification.PairedFlux
open scoped Topology Matrix ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6100000
local notation "E" => SpaceTimeModel

theorem kn_actual_the_registered_original_Gauss_chart_and_its_genuine_metric_and_radial_potential_construct_an_actual_physical_gradient_with_the_computed_signed_square_on_the_original_tangent_space
    {M:Type*} [TopologicalSpace M] [ChartedSpace E M] (old:MetricField M) (pot:M→ℝ) (K:OpenPartialHomeomorph E M)
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F H:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F H)
    (safe:∀z∈Ω,0<1+g z 0 0) (s:ℝ) (sgn:s=1∨s= -1) (y:E) (hy:y∈Ω) (yk:y∈K.source)
    (kd:MDifferentiableAt STModel STModel K y) (idiff:MDifferentiableAt STModel STModel K.symm (K y)):
    let U:=originalU Er
    let D:=registeredAngleD U (Real.pi/2)
    let w:=actualRecoveryNativeGaugeFromOldMetric g D
    let W:=fun _:ℝ=>w
    let G:=registeredAngleMetric g U W (Real.pi/2)
    let A:=registeredAngleFirst U Φ F H W (Real.pi/2)
    let B:=registeredAngleSecond U H W (Real.pi/2)
    let Ω₀:=actualRecoveryPrescribedNativeSpatialCurvature w U H
    let V₁:=fun z=>Φ z/U z
    let V₂:=knActualOriginalReducedSecondPotential Er
    let p:=fun z=> -(V₂ z).re
    let N:=restMassTrueGraphLapse G
    let u:=fun z=>Real.log (p z+N z)
    (∀z∈Ω,knActualFullyMeasuredPhysicalGaussAt G (readRealTwo A) (readRealTwo B) Ω₀ s V₁ V₂ z) →
    (∀v:Tangent,v≠0→0<spinPhysicalQuadratic (restMassPhysicalSpatialBlock G y) v) →
    p y+N y≠0 →
    let h:=restMassPhysicalSpatialBlock G y
    let X:=(actualRecoveryTrueProductShift G y).ofLp
    let e:=fun i:Ix3=>chartPartial u y i.succ
    let k:=∑i:Ix3,e i*X i
    let Bsq:=∑i:Ix3,∑j:Ix3,h⁻¹ i j*(e i*e j)
    p=ᶠ[𝓝 y](pot∘K) →
    (∀i j,g y i j=old (K y) (mfderiv STModel STModel K y (eAxis i)) (mfderiv STModel STModel K y (eAxis j))) →
    MDifferentiableAt STModel RModel pot (K y) ∧ 0<D y ∧
      ∃w:TVec (K y),(∀v,mfderiv STModel RModel pot (K y) v=old (K y) w v) ∧ old (K y) w w=D y*((N y)^2*Bsq-k^2):=by
  intro U D w W G A B Ω₀ V₁ V₂ p N u cost pos nz h X e k Bsq reg tensor
  obtain ⟨pd,dp,square⟩:=kn_actual_the_genuine_original_spacetime_metric_raises_the_actual_four_derivatives_of_its_same_real_ernst_potential_to_the_signed_ADM_square_in_every_measured_Gauss_room Ω g Er Φ F H P safe s sgn y hy cost pos nz
  obtain ⟨diff,v,re,gram⟩:=kn_actual_the_four_inverse_metric_rows_of_a_genuine_chart_determine_a_physical_metric_dual_of_its_original_scalar_with_exactly_the_same_signed_squared_length old pot K y yk kd idiff p reg pd g (isUnit_iff_ne_zero.mpr (P.gNeg y hy).ne) (P.gSymm y) tensor
  exact ⟨diff,dp,v,re,gram.trans square⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_registered_original_Gauss_chart_and_its_genuine_metric_and_radial_potential_construct_an_actual_physical_gradient_with_the_computed_signed_square_on_the_original_tangent_space
