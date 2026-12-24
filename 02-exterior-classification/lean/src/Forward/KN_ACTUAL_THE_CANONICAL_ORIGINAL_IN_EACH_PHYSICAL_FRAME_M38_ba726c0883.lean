import TOD2_FORWARD_KN_ACTUAL_THE_SAME_ORIGINAL_GAUSS_SPIN_BUDGET_AND_COMPLEX_POTENTIAL_PRODUCE_BOTH_POLAR_MAXWELL_TENSORS_WITH_NO_ORTHONORMAL_REGISTRATION_INPUTS_M38
import integration_tod3.RecoveryActualTheSamePhysicalZeroSpinCostOnTheLocalNativeSectionForcesItsOriginalSpacetimePrimitive

/-! One original oriented frame at each source point pays both for the
integrable primitive and for the Maxwell identification. Even before
dw=Theta is known all the measured quantities below come from the original
local prescribed rank transform and its two registered real fields. The
physical shift, b and both phase components may be nonzero. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 StationaryTransform StationaryRicci StationaryRotation SpinClifford SpinEnd
  RestHarmonic PairedGeometry SwitchedFlux KNConverse ChartCovariance StationaryPrimitive EMClassification.PairedFlux
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5400000
local notation "E" => SpaceTimeModel

def knActualCanonicalRoundMeasuredGaussAt (G F₁ F₂:Cov2) (Ω₀:E→Matrix Ix3 Ix3 ℝ) (s b:ℝ) (x:E):Prop:=
  let N:=restMassTrueGraphLapse G x
  let n:=restMassTrueGraphNormal G x
  ∃(J:FourMatrix) (K:M3) (X:PairedGeometry.V3) (a j p m:ℝ),
    ηLorentzFour=J.transpose*G x*J ∧ 0<s*J.det ∧ J 0 0=N⁻¹ ∧ (∀i:Ix3,J 0 i.succ=0) ∧ J *ᵥ frameUnit 0=n.ofLp ∧
    let c:=actualRecoveryNativeCurvatureInTrueFrame (Ω₀ x) J
    let I:=actualPairElectricWritten F₁ x J
    let I':=actualPairMagneticWritten G F₁ x J s
    let B:=actualPairMagneticWritten G F₂ x J s
    ∃(np:0<N) (nm:N≤m) (mp:0<m) (mass:m=p+1-(a^2+j^2)/2)
      (iv:sq3 X+b^2=1+N^2-p^2-(a^2+j^2)) (cv:B+qRaw a j I I'=m • c),
    defectQuadratic (actualPairedSlotOfSameFields K X c I I' B a j p N m b np.le nm mp mass iv cv)=0

theorem kn_actual_one_native_rotating_Gauss_frame_per_point_produces_its_own_primitive_and_all_signed_round_Maxwell_rows
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F H:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F H)
    (b:E→ℝ) (safe:∀x∈Ω,0<1+g x 0 0) (s:ℝ) (sgn:s=1∨s= -1):
    let U:=originalU Er
    let D:=registeredAngleD U (Real.pi/2)
    let w:=actualRecoveryNativeGaugeFromOldMetric g D
    let W:=fun _:ℝ=>w
    let G:=registeredAngleMetric g U W (Real.pi/2)
    let A:=registeredAngleFirst U Φ F H W (Real.pi/2)
    let B:=registeredAngleSecond U H W (Real.pi/2)
    let Ω₀:=actualRecoveryPrescribedNativeSpatialCurvature w U H
    (∀x∈Ω,knActualCanonicalRoundMeasuredGaussAt G (readRealTwo A) (readRealTwo B) Ω₀ s (b x) x) →
      (∀i,ContDiffOn ℝ ∞ (fun v=>w v i) Ω) ∧ (∀v,w v 0=1-D v) ∧
      (∀v∈Ω,dOne (dChartOne (fun z=>realToComplexSlot (w z)) v)=registeredPrimitiveTheta U H 0 v) ∧
      ∀x∈Ω,0<axisRead 1 x→(∀ᶠ z in 𝓝 x,U z=(Complex.mk (axisRead 1 z) (-(b z)))⁻¹)→
        A x=0 ∧ readRealTwo A x=0 ∧ readRealTwo B x=actualKNSeedElectricTwo ∧ IsWrittenSelfDual G A x ∧
          IsWrittenSelfDual G B x ∧ (∀i j,ricci G x i j=2*emStress G (readRealTwo B) x i j) := by
  intro U D w W G A B Ω₀ measured
  have raw (v:E) (hv:v∈Ω):∃L:Matrix Ix3 Ix3 ℝ,IsUnit L.det ∧
      horizontalCurvatureDensityRead 1 (L.transpose*Ω₀ v*L)=0:=by
    obtain ⟨J,K,X,a,j,p,m,_,jo,_,horiz,_,np,nm,mp,mass,iv,cv,zero⟩:=measured v hv
    refine ⟨actualRecoveryNativeSpatialFrameBlock J,actual_recovery_a_genuine_adapted_frame_restricts_to_an_invertible_spatial_coframe J s jo horiz,?_⟩
    exact (actual_same_paired_defect_zero_erases_original_fields _ zero).2.2.2.1
  obtain ⟨ws,wt,wc⟩:=actual_recovery_all_native_curl_rows_follow_from_the_genuine_curvature_vector_in_any_moving_spatial_frame Ω g Er Φ F H P safe raw
  refine ⟨ws,wt,wc,?_⟩
  intro x hx rp scalar
  obtain ⟨J,K,X,a,j,p,m,gj,jo,j0,hor,jn,np,nm,mp,mass,iv,cv,zero⟩:=measured x hx
  exact kn_actual_the_same_original_physical_Gauss_cost_and_the_actual_complex_potential_suffice_for_all_round_Maxwell_and_Einstein_rows Ω g Er Φ F H P w ws (fun y _=>wt y) wc x hx b rp scalar s sgn J K X
    (actualRecoveryNativeCurvatureInTrueFrame (Ω₀ x) J) a j p m gj jo j0 hor jn np nm mp mass iv cv zero

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_one_native_rotating_Gauss_frame_per_point_produces_its_own_primitive_and_all_signed_round_Maxwell_rows
