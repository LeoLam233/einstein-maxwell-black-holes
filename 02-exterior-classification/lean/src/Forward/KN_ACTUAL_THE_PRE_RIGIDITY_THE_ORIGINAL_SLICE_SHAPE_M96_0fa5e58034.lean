import TOD2_FORWARD_KN_ACTUAL_A_SINGLE_GENUINE_DIRAC_SLOT_MEASURES_THE_ORIGINAL_TRANSFORMED_SHAPE_BOTH_MAXWELL_FIELDS_AND_SECTION_CURVATURE_WITHOUT_A_HCC23154665_M90
import integration_tod3.ActualPeriodElimination
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford PairedGeometry StationaryRotation StationaryTransform StationaryRicci ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5850000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

open EMClassification.PairedFlux SpinEnd SwitchedFlux KNConverse

def knActualHalfSymmetricShiftCrossCurvaturePrice (N:ℝ) (X c:V3):Matrix Ix3 Ix3 ℝ:=
  let Z:=cross3 X c
  fun i j=>(X i*Z j+X j*Z i)/(2*N)

theorem kn_actual_the_half_symmetrized_shift_cross_curvature_shape_correction_has_zero_trace_and_exact_physical_square_on_the_strictly_positive_lapse_region
    (N:ℝ) (np:0<N) (X c:V3):
    let V:=knActualHalfSymmetricShiftCrossCurvaturePrice N X c
    (∀i j,V i j=V j i) ∧ (∑i,V i i)=0 ∧ matrixSq V=sq3 X*sq3 (cross3 X c)/(2*N^2):=by
  intro V
  have orth:dot3 X (cross3 X c)=0:=by simp [dot3,cross3];ring
  let Z:=cross3 X c
  have sumdiag:(∑i:Ix3,X i*Z i)=0:=by simpa [Fin.sum_univ_succ,dot3,add_assoc] using orth
  constructor
  · intro i j
    change (X i*Z j+X j*Z i)/(2*N)=(X j*Z i+X i*Z j)/(2*N)
    rw [add_comm]
  refine ⟨?_,?_⟩
  · change (∑i:Ix3,(X i*Z i+X i*Z i)/(2*N))=0
    rw [←Finset.sum_div,Finset.sum_add_distrib,sumdiag];simp
  · change matrixSq (fun i j=>(X i*Z j+X j*Z i)/(2*N))=sq3 X*sq3 Z/(2*N^2)
    have dims:(∑i:Ix3,∑j:Ix3,(X i*Z j+X j*Z i)^2)=2*(sq3 X*sq3 Z+(dot3 X Z)^2):=by
      simp [sq3,dot3,Fin.sum_univ_succ];ring
    have clean:(∑i:Ix3,∑j:Ix3,(X i*Z j+X j*Z i)^2)=2*(sq3 X*sq3 Z):=by
      rw [dims,show dot3 X Z=0 from orth];ring
    unfold matrixSq matrixDot
    simp_rw [←sq,div_pow]
    simp only [←Finset.sum_div,clean]
    field_simp [np.ne']

def knActualOrthonormalCorrectedHorizontalShapeInTrueFrame (G:Cov2) (C:E→M3) (J:FourMatrix) (y:E):Matrix Ix3 Ix3 ℝ:=
  let L:=actualRecoveryNativeSpatialFrameBlock J
  let X:=actualRecoveryTrueProductShift G y
  let c:=actualRecoveryNativeCurvatureInTrueFrame (C y) J
  L.transpose*knActualNativeOriginalSliceCoordinateShape G y*L-
    knActualHalfSymmetricShiftCrossCurvaturePrice (restMassTrueGraphLapse G y) (L⁻¹ *ᵥ X.ofLp) c

def knActualPairedSlotReadsItsOriginalHorizontalShapeBeforeCurvatureVanishes
    (S:ActualPairSlot) (G F₁ F₂:Cov2) (Ω₀:E→M3) (sg:ℝ) (V₁ V₂:E→ℂ) (y:E):Prop:=
  let N:=restMassTrueGraphLapse G y
  let n:=restMassTrueGraphNormal G y
  S.n=N ∧ S.a=(V₁ y).re ∧ S.j=(V₁ y).im ∧ S.p= -(V₂ y).re ∧
  ∃J:FourMatrix,ηLorentzFour=J.transpose*G y*J ∧ 0<sg*J.det ∧ (∀i:Ix3,J 0 i.succ=0) ∧ J *ᵥ frameUnit 0=n.ofLp ∧
    matrixSq (knActualOrthonormalCorrectedHorizontalShapeInTrueFrame G Ω₀ J y)=S.K₂ ∧
    actualPairElectricWritten F₁ y J=S.E₁ ∧ actualPairMagneticWritten G F₁ y J sg=S.B₁ ∧
    actualPairMagneticWritten G F₂ y J sg=S.magnetic ∧ actualRecoveryNativeCurvatureInTrueFrame (Ω₀ y) J=S.c

theorem kn_actual_the_one_true_spin_cost_first_forces_the_same_curvature_to_vanish_then_the_measured_horizontal_shape_is_the_true_ordinary_slice_shape_in_the_identical_frame
    (S:ActualPairSlot) (G F₁ F₂:Cov2) (Ω₀:E→M3) (sg:ℝ) (V₁ V₂:E→ℂ) (y:E)
    (read:knActualPairedSlotReadsItsOriginalHorizontalShapeBeforeCurvatureVanishes S G F₁ F₂ Ω₀ sg V₁ V₂ y) (zero:defectQuadratic S=0):
    knActualOneDiracSlotReadsActualShapeBothPairsAndCurvature S G F₁ F₂ Ω₀ sg V₁ V₂ y:=by
  obtain ⟨lapseRead,a,j,p,J,gram,ori,sp,n,k,e,b,b₂,c⟩:=read
  refine ⟨lapseRead,a,j,p,J,gram,ori,sp,n,?_,e,b,b₂,c⟩
  have vanish:=c.trans (actual_zero_defect_fields S zero).2.2.2.1
  have free:knActualOrthonormalCorrectedHorizontalShapeInTrueFrame G Ω₀ J y=
    (actualRecoveryNativeSpatialFrameBlock J).transpose*knActualNativeOriginalSliceCoordinateShape G y*actualRecoveryNativeSpatialFrameBlock J:=by
    have cv(v:V3):cross3 v 0=0:=by funext ℓ;fin_cases ℓ <;> simp [cross3]
    ext a b
    change _-knActualHalfSymmetricShiftCrossCurvaturePrice _ _ _ a b=_
    simp [vanish,knActualHalfSymmetricShiftCrossCurvaturePrice,cv]
  exact (congrArg matrixSq free).symm.trans k

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_one_true_spin_cost_first_forces_the_same_curvature_to_vanish_then_the_measured_horizontal_shape_is_the_true_ordinary_slice_shape_in_the_identical_frame
