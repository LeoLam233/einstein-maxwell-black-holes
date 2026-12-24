import TOD2_REALIZATION_KN_ORIGINAL_ORIENTED_COFRAME_R4
import TOD2_REALIZATION_KN_ACTUAL_POSITIVE_ORIENTATION_BOX_R4
import TOD2_REALIZATION_KN_OFFSHELL_ACTUAL_WRITTEN_COMPLEX_U_R3
import integration_tod3.StationaryActualReverseElectrovac
import integration_tod3.StationaryActualMovedKillingRead

/-! One actual off-axis field package for the C30R converse.
The original metric, both complex fields and Ernst scalars all use
the same physical (tau,r,q,phi) chart and q=-cos(theta). -/
namespace EMClassification.KNConverse
open Set Filter Function Tod4
open EMClassification.Tod3.StationaryTransform EMClassification.Tod3.StationaryRicci
open EMClassification.Tod3.StationaryPrimitive
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "X" => SpaceTimeModel

def actualKNWrittenS (y:X) : ℝ := 1-(axisRead 2 y)^2

def actualKNWrittenMetric (P:Parameters) (y:X) : FourMatrix :=
  let r := axisRead 1 y
  let s := actualKNWrittenS y
  knSamePhysicalMetric (radialA P r) P.spin s (radialDelta P r) (sigma P r s)

def actualKNWrittenErnst (P:Parameters) (y:X) : ℂ := 1-2*knWrittenComplexU P.spin y
def actualKNWrittenPhi (P:Parameters) (y:X) : ℂ := (P.charge:ℂ)*knWrittenComplexU P.spin y

theorem kn_actual_written_Ernst_originalU (P:Parameters) (y:X) :
    originalU (actualKNWrittenErnst P) y=knWrittenComplexU P.spin y := by
  unfold originalU actualKNWrittenErnst
  ring

theorem kn_actual_written_stationary_norm_is_original_Ernst
    (P:Parameters) (massOne:P.M=1) (y:X) (hy:y∈actualKNPositiveOrientationBox (outer P)) :
    stationaryNorm (actualKNWrittenMetric P y) stationTime=
      1-2*(originalU (actualKNWrittenErnst P) y).re+Complex.normSq (actualKNWrittenPhi P y) := by
  let r := axisRead 1 y
  let q := axisRead 2 y
  let s := actualKNWrittenS y
  have hr : outer P<r := hy.1
  have hu : q∈Ioo (-1:ℝ) 1 := hy.2
  have S0 : 0≤s := by
    change 0≤1-q^2
    have q₂ : q^2≤1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hu.2.le) (by linarith only [hu.1] : 0≤1+q)]
    linarith only [q₂]
  have S1 : s≤1 := by unfold s actualKNWrittenS; linarith only [sq_nonneg q]
  obtain ⟨r0,d0,Sr,_,_⟩ := kn_original_bl_exterior_positivity_and_radial_cap P r s hr S0 S1
  have Spos := (sq_pos_of_pos r0).trans_le Sr
  have A : actualKNWrittenMetric P y 0 0=
      (-radialDelta P r+P.spin^2*s)/sigma P r s := by
    unfold actualKNWrittenMetric knSamePhysicalMetric knOrientedPhaseCoframe
    simp [Matrix.mul_apply,Matrix.transpose_apply,Matrix.diagonal_apply,Fin.sum_univ_four]
    change -(radialDelta P r/sigma P r s)+P.spin*(s/sigma P r s)*P.spin=_
    field_simp [Spos.ne']
  have norm : stationaryNorm (actualKNWrittenMetric P y) stationTime= -(actualKNWrittenMetric P y 0 0) :=
    actual_norm_stationTime_is_coordinate _
  have E := kn_offshell_original_norm_from_ernst_data r P.spin (-q) P.charge r0
  change (1-2*knNormalizedComplexInv r P.spin (-q)).re+
    Complex.normSq ((P.charge:ℂ)*knNormalizedComplexInv r P.spin (-q))=
    1-(2*r-P.charge^2)*knNormalizedDensity r P.spin (-q) at E
  rw [norm,A,kn_actual_written_Ernst_originalU]
  unfold actualKNWrittenPhi
  rw [kn_actual_written_positive_oriented_U_read]
  have Den : knNormalizedDensity r P.spin (-q)=(sigma P r s)⁻¹ := by
    unfold knNormalizedDensity sigma radialA s actualKNWrittenS
    congr 1
    change r^2+P.spin^2*(-q)^2=r^2+P.spin^2-P.spin^2*(1-q^2)
    ring
  have Re : (1-2*knNormalizedComplexInv r P.spin (-q)).re=
      1-2*(knNormalizedComplexInv r P.spin (-q)).re := by
    simp [Complex.sub_re,Complex.mul_re]
  rw [Re,Den] at E
  change _=(1-2*(knNormalizedComplexInv r P.spin (-q)).re)+
    Complex.normSq ((P.charge:ℂ)*knNormalizedComplexInv r P.spin (-q))
  rw [E]
  field_simp [Spos.ne']
  unfold radialDelta sigma radialA
  rw [massOne]
  ring

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_written_Ernst_originalU
#print axioms EMClassification.KNConverse.kn_actual_written_stationary_norm_is_original_Ernst
