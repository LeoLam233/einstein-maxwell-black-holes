import TOD2_FORWARD_KN_ACTUAL_THE_GENUINE_SECOND_FUNDAMENTAL_FORM_OF_THE_NATIVE_SECTION_IS_ITS_MEASURED_LAPSE_TIMES_THE_TIME_CHRISTOFFEL_ROW_WITH_ITS_ORIGINAL_UNIT_NORMAL_M42
import TOD2_FORWARD_KN_ACTUAL_THE_PHYSICAL_GAUSS_EQUALITY_ON_ANY_ORIGINAL_ROTATING_SECTION_FORCES_THE_TRUE_CLOSED_NEGATIVE_ELECTRIC_WEDGE_BEFORE_CHOOSING_A_RADIAL_COORDINATE_M40

/-! The cost is computed, not supplied with an arbitrary K/X/p.
K is the genuine section shape in the same adapted tetrad, X its true
shift in that basis, and both potentials are the actual Ernst ratios.
An invertible spatial change of basis transfers zero frame shape back
to the untransformed native fundamental tensor. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd StationaryRicci StationaryTransform ChartCovariance PairedGeometry StationaryRotation StationaryPrimitive SwitchedFlux KNConverse EMClassification.PairedFlux
open scoped Topology Matrix ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
local notation "E" => SpaceTimeModel

def knActualNativeOriginalSliceCoordinateShape (G:Cov2) (y:E):SpinRealMatrix:=
  fun i j=>restMassTrueGraphLapse G y*christoffel G y 0 i.succ j.succ

def knActualFullyMeasuredPhysicalGaussAt (G F₁ F₂:Cov2) (Ω₀:E→SpinRealMatrix) (s:ℝ) (V₁ V₂:E→ℂ) (y:E):Prop:=
  let N:=restMassTrueGraphLapse G y
  let n:=restMassTrueGraphNormal G y
  let a:=(V₁ y).re
  let j:=(V₁ y).im
  let p:= -(V₂ y).re
  let b:=(V₂ y).im
  let m:=p+1-(a^2+j^2)/2
  ∃J:FourMatrix,ηLorentzFour=J.transpose*G y*J ∧ 0<s*J.det ∧ J 0 0=N⁻¹ ∧
    (∀i:Ix3,J 0 i.succ=0) ∧ J *ᵥ frameUnit 0=n.ofLp ∧
    let L:=actualRecoveryNativeSpatialFrameBlock J
    let K:=L.transpose*knActualNativeOriginalSliceCoordinateShape G y*L
    let X:=L⁻¹ *ᵥ (actualRecoveryTrueProductShift G y).ofLp
    let c:=actualRecoveryNativeCurvatureInTrueFrame (Ω₀ y) J
    let I:=actualPairElectricWritten F₁ y J
    let I':=actualPairMagneticWritten G F₁ y J s
    let B:=actualPairMagneticWritten G F₂ y J s
    ∃(np:0<N) (nm:N≤m) (mp:0<m)
      (iv:sq3 X+b^2=1+N^2-p^2-(a^2+j^2)) (cv:B+qRaw a j I I'=m • c),
    defectQuadratic (actualPairedSlotOfSameFields K X c I I' B a j p N m b np.le nm mp rfl iv cv)=0

theorem kn_actual_the_original_zero_Gauss_frame_forces_its_native_shape_to_vanish_and_pays_all_the_canonical_source_fields
    (G F₁ F₂:Cov2) (Ω₀:E→SpinRealMatrix) (s:ℝ) (V₁ V₂:E→ℂ) (y:E)
    (measured:knActualFullyMeasuredPhysicalGaussAt G F₁ F₂ Ω₀ s V₁ V₂ y):
    knActualCanonicalRoundMeasuredGaussAt G F₁ F₂ Ω₀ s (V₂ y).im y ∧ knActualNativeOriginalSliceCoordinateShape G y=0 := by
  let a:=(V₁ y).re
  let j:=(V₁ y).im
  let p:= -(V₂ y).re
  let m:=p+1-(a^2+j^2)/2
  obtain ⟨J,gj,jor,j0,jS,jn,np,nm,mp,iv,cv,zero⟩:=measured
  let L:=actualRecoveryNativeSpatialFrameBlock J
  let K:=knActualNativeOriginalSliceCoordinateShape G y
  let X:=L⁻¹ *ᵥ (actualRecoveryTrueProductShift G y).ofLp
  have cs:matrixSq (L.transpose*K*L)=0:=(actual_same_paired_defect_zero_erases_original_fields _ zero).1
  have erase:L.transpose*K*L=0:=(actual_same_shape_square_zero_iff _).mp cs
  have hl:IsUnit L.det:=actual_recovery_a_genuine_adapted_frame_restricts_to_an_invertible_spatial_coframe J s jor jS
  have ht:IsUnit L.transpose.det:=by rw [Matrix.det_transpose];exact hl
  refine ⟨⟨J,L.transpose*K*L,X,a,j,p,m,gj,jor,j0,jS,jn,np,nm,mp,rfl,iv,cv,zero⟩,?_⟩
  calc
    K=(1*K)*1:=by simp
    _=((L.transpose)⁻¹*L.transpose)*K*(L*L⁻¹):=by rw [Matrix.nonsing_inv_mul _ ht,Matrix.mul_nonsing_inv _ hl]
    _=(L.transpose)⁻¹*(L.transpose*K*L)*L⁻¹:=by simp only [Matrix.mul_assoc]
    _=0:=by rw [erase,Matrix.mul_zero,Matrix.zero_mul]

theorem kn_actual_one_genuine_spin_measurement_on_the_original_section_pays_its_entire_actual_second_fundamental_form
    (G F₁ F₂:Cov2) (Ω₀:E→SpinRealMatrix) (s:ℝ) (V₁ V₂:E→ℂ) (t:ℝ) (x:SpaceModel):
    let σ:=restTimeWrittenSlice t
    let y:=σ x
    knActualFullyMeasuredPhysicalGaussAt G F₁ F₂ Ω₀ s V₁ V₂ y → MetricConnectionAt G y →
    (G y).det<0 → 0<(restMassPhysicalSpatialBlock G y).det →
    secondCoord G σ ((restMassTrueGraphNormal G)∘σ) x=0 := by
  intro σ y cost c lor hd
  have K:knActualNativeOriginalSliceCoordinateShape G y=0:=(kn_actual_the_original_zero_Gauss_frame_forces_its_native_shape_to_vanish_and_pays_all_the_canonical_source_fields G F₁ F₂ Ω₀ s V₁ V₂ y cost).2
  ext i j
  exact (kn_actual_the_second_form_of_the_actual_original_section_and_its_true_unit_normal_is_lapse_times_the_time_Christoffel_slot G t x c lor hd i j).trans (congrFun (congrFun K i) j)

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_one_genuine_spin_measurement_on_the_original_section_pays_its_entire_actual_second_fundamental_form
