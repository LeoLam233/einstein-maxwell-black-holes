import TOD2_FORWARD_KN_ACTUAL_TRUE_ORIGINAL_ROUND_INVERSE_METRIC_AND_COMPLEX_FIELD_CLOSE_EVERY_NATIVE_END_AND_THE_WHOLE_PUBLISHED_CLASSIFICATION_M31
import integration_tod3.RecoveryActualRoundFieldRecognition

/-! Register every original spacetime tensor, without an abstract
comparison frame, on the actual mass/latitude leg of the genuine
four-dimensional chart. The pulled complex form records the real and
physical Hodge terms of the same chosen electromagnetic rotation. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Inverse KNConverse KNParameters ConverseGlue RestHarmonic ChartCovariance Tod4 StationaryTransform
open scoped Topology Manifold ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
local notation "E" => SpaceTimeModel
variable {M:Type*} [TopologicalSpace M] [ChartedSpace E M]

def knActualRegisteredUnitRoundBasis (i:Ix4):Inverse.V4:=Pi.single i 1

def knActualOriginalUnitRoundPhysicalMetricMatrix (K:Inverse.V4→E) (m:ℝ) (P:E→L[ℝ]E→L[ℝ]ℝ):FourMatrix:=
  Matrix.of fun i j=>(m⁻¹)^2*P (K (knActualRegisteredUnitRoundBasis i)) (K (knActualRegisteredUnitRoundBasis j))

def knActualOriginalUnitRoundPhysicalTwoMatrix (K:Inverse.V4→E) (m:ℝ) (P Q:E→L[ℝ]E→L[ℝ]ℝ):Two:=
  fun i j=>Complex.mk (m⁻¹*P (K (knActualRegisteredUnitRoundBasis i)) (K (knActualRegisteredUnitRoundBasis j)))
    (m⁻¹*Q (K (knActualRegisteredUnitRoundBasis i)) (K (knActualRegisteredUnitRoundBasis j)))

theorem kn_actual_native_true_mass_scaled_latitude_velocity_is_the_linear_combination_of_its_own_physical_axes
    (m s:ℝ) (v:Inverse.V4):knActualNativeLatitudeVelocityFromUnitPolar m s v=
      ∑i:Ix4,v i • knActualNativeLatitudeVelocityFromUnitPolar m s (knActualRegisteredUnitRoundBasis i) := by
  apply PiLp.ext
  intro a
  fin_cases a <;> simp [knActualNativeLatitudeVelocityFromUnitPolar,knActualRegisteredUnitRoundBasis,
    Fin.sum_univ_four,Pi.single_apply,mul_comm]

theorem kn_actual_same_real_physical_tensors_register_in_all_original_round_vectors
    (m s:ℝ) (L:E→L[ℝ]E) (P E₀ G₀:E→L[ℝ]E→L[ℝ]ℝ) (v w:Inverse.V4) :
    let K:=fun z:Inverse.V4=>L (knActualNativeLatitudeVelocityFromUnitPolar m s z)
    frameTwoEval (knActualOriginalUnitRoundPhysicalMetricMatrix K m P) v w=(m⁻¹)^2*P (K v) (K w) ∧
      actualWrittenComplexEval (knActualOriginalUnitRoundPhysicalTwoMatrix K m E₀ G₀) v w=
        Complex.mk (m⁻¹*E₀ (K v) (K w)) (m⁻¹*G₀ (K v) (K w)) := by
  intro K
  let D:=fun i=>K (knActualRegisteredUnitRoundBasis i)
  have exp (u:Inverse.V4):K u=∑i:Ix4,u i • D i:=by
    change L (knActualNativeLatitudeVelocityFromUnitPolar m s u)=_
    rw [kn_actual_native_true_mass_scaled_latitude_velocity_is_the_linear_combination_of_its_own_physical_axes m s u,map_sum]
    exact Finset.sum_congr rfl (fun i _=>L.map_smul (u i) _)
  have reg (c:ℝ) (B:E→L[ℝ]E→L[ℝ]ℝ):
      frameTwoEval (Matrix.of (fun i j=>c*B (D i) (D j))) v w=c*B (K v) (K w):=by
    rw [frameTwoEval_read,exp v,exp w]
    simp only [Matrix.of_apply,map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Finset.mul_sum]
    conv_rhs=>rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>by ring))
  refine ⟨reg ((m⁻¹)^2) P,?_⟩
  let F:=knActualOriginalUnitRoundPhysicalTwoMatrix K m E₀ G₀
  have re:complexReMatrix F=Matrix.of (fun i j=>m⁻¹*E₀ (D i) (D j)):=rfl
  have im:complexImMatrix F=Matrix.of (fun i j=>m⁻¹*G₀ (D i) (D j)):=rfl
  change actualWrittenComplexEval F v w=_
  rw [actualWrittenComplexEval,re,im,reg,reg]
  apply Complex.ext <;> simp

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_same_real_physical_tensors_register_in_all_original_round_vectors
