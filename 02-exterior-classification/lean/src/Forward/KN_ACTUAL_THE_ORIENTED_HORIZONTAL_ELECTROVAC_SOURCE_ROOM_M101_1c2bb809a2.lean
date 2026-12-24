import TOD2_FORWARD_KN_ACTUAL_EVERY_GENUINE_ORIGINAL_ELECTROVAC_SOURCE_ROOM_PAYS_THE_COMPLETE_SPATIAL_B_PLUS_Q_EQUALS_M_C_CURVATURE_IDENTITY_OF_THE_P_H2A2FFBC69F_M98
import TOD2_FORWARD_KN_ACTUAL_EVERY_PRESCRIBED_CANONICAL_HORIZONTAL_EVENT_HAS_BOTH_EXACT_WRITTEN_HODGES_AND_ALTERNATING_FIELDS_FROM_ITS_POINT_MATCHED_ELECTROVAC_REPRESENTATIVE_WITHOUT_A_GLOBAL_PRIMITIVE_M92
import TOD4_HORIZONTAL_SAME_FIELD_CURVATURE_OUT
import TOD4_HORIZONTAL_SAME_DENSITY_CURVATURE_RECONSTRUCTION_R2
import integration_tod3.RecoveryActualTheGenuineStaticGaugeMeasuresItsThreePhysicalCurvatureRowsBeforeAnyPrimitiveExists
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford PairedGeometry StationaryRotation StationaryTransform StationaryRicci ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5850000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

open KNConverse

theorem kn_actual_the_true_spatial_block_of_an_arbitrary_four_tensor_in_any_adapted_frame_is_the_spatial_congruence_even_for_nonsymmetric_and_nonstationary_input_tensors
    (J F:FourMatrix) (time:∀a:Ix3,J 0 a.succ=0) (i j:Ix3):
    let L:SpinRealMatrix:=fun a b=>J a.succ b.succ
    let B:SpinRealMatrix:=fun a b=>F a.succ b.succ
    (J.transpose*F*J) i.succ j.succ=(L.transpose*B*L) i j:=by
  intro L B
  simp only [Matrix.mul_apply,Matrix.transpose_apply]
  rw [Fin.sum_univ_succ]
  simp only [time j,mul_zero,zero_add]
  apply Finset.sum_congr rfl
  intro b _
  rw [Fin.sum_univ_succ]
  simp only [time i,zero_mul,zero_add];rfl

theorem kn_actual_an_original_Hodge_positive_source_room_pays_B2_plus_Q_equals_m_times_c_on_every_true_orthonormal_horizontal_frame_for_its_own_square_metric_both_original_projective_fields_and_all_curl_components
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F H:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F H) (x:E) (hx:x∈Ω) (safe:0<1+g x 0 0):
    let U:=originalU Er
    let t:=Real.pi/2
    let d:=registeredAngleD U t
    let w:=actualRecoveryNativeGaugeFromOldMetric g d
    let G:=registeredAngleMetric g U (fun _=>w) t
    let A:=registeredAngleFirst U Φ F H (fun _=>w) t
    let B:=registeredAngleSecond U H (fun _=>w) t
    let m:=(1+g x 0 0)/(2*d x)
    let q:=writtenAngleQFirst (U x) (Φ x) t
    ∀J:FourMatrix,0<J.det → ηLorentzFour=J.transpose*G x*J → (∀i:Ix3,J 0 i.succ=0) →
    let L:SpinRealMatrix:=fun i j=>J i.succ j.succ
    let c:=horizontalCurvatureDensityRead 1 (L.transpose*actualRecoveryPrescribedNativeSpatialCurvature w U H x*L)
    let E₁:=sameNormalElectric (J.transpose*readRealTwo A x*J)
    let B₁:=sameNormalElectric (J.transpose*physicalPointDual (G x) (readRealTwo A x) 1*J)
    let B₂:=sameNormalElectric (J.transpose*physicalPointDual (G x) (readRealTwo B x) 1*J)
    B₂+qRaw q.re q.im E₁ B₁=m • c:=by
  intro U t d w G A B m q J js gram time L c E₁ B₁ B₂
  have un:=actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator Ω g Er Φ F H P x hx safe
  obtain ⟨hg,sA,sB,hA,_⟩:=kn_actual_a_genuine_electrovac_room_gives_the_physical_spacetime_Hodge_and_all_alternating_rows_of_both_prescribed_horizontal_fields_before_commutator_rigidity_on_one_native_chart Ω g Er Φ F H P x hx un
  let R:=readRealTwo A x
  let D:=readImagTwo A x
  let T:=readRealTwo B x
  let D₁:=physicalPointDual (G x) R 1
  let Ω₀:=actualRecoveryPrescribedNativeSpatialCurvature w U H x
  let Ω₁:=L.transpose*Ω₀*L
  have dual:D₁=D:=actual_writtenHodge_as_physicalPoint G A x hA.1
  have skewed (Z:E→Two) (alt:skew (Z x)) (i j:Ix4):readRealTwo Z x i j= -readRealTwo Z x j i:=by
    simpa only [readRealTwo,Complex.neg_re] using congrArg Complex.re (alt i j)
  have fa:=actualNormalFrame_reads_spatial_Maxwell (G x) R J 1 (Or.inl rfl) hg (by simpa only [one_mul] using js) gram (skewed A sA)
  have fb:=actualNormalFrame_reads_spatial_Maxwell (G x) T J 1 (Or.inl rfl) hg (by simpa only [one_mul] using js) gram (skewed B sB)
  have hσ:=actual_recovery_the_native_prescribed_spatial_curvature_is_skew Ω g Er Φ F H P w x hx
  have skewΩ:Ω₀.transpose= -Ω₀:=by ext i j;exact hσ j i
  have sk1:Ω₁.transpose= -Ω₁:=by
    change (L.transpose*Ω₀*L).transpose= -(L.transpose*Ω₀*L)
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,skewΩ]
    noncomm_ring
  let V:=T+q.re • R+q.im • D₁
  have rows:(fun i j:Ix3=>V i.succ j.succ)=(-m) • Ω₀:=by
    funext i j
    have r:=kn_actual_one_genuine_Ernst_Maxwell_room_produces_the_horizontal_curvature_field_identity_for_its_own_two_complex_fields_and_native_prescribed_gauge_with_no_external_Killing_curl_or_mass_or_spin_registration Ω g Er Φ F H P x hx un safe.ne' i j
    change (B x i.succ j.succ+star q*A x i.succ j.succ).re= -((1- -(g x 0 0))/(2*d x))*Ω₀ i j at r
    rw [sub_neg_eq_add,Complex.add_re,Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im] at r
    change T i.succ j.succ+q.re*R i.succ j.succ+q.im*D₁ i.succ j.succ= -m*Ω₀ i j
    rw [dual]
    change (B x i.succ j.succ).re+q.re*(A x i.succ j.succ).re+q.im*(A x i.succ j.succ).im=_
    linarith only [r]
  have source(i j:Ix3):(J.transpose*T*J) i.succ j.succ+q.re*(J.transpose*R*J) i.succ j.succ+q.im*(J.transpose*D₁*J) i.succ j.succ= -m*Ω₁ i j:=by
    have rr:=kn_actual_the_true_spatial_block_of_an_arbitrary_four_tensor_in_any_adapted_frame_is_the_spatial_congruence_even_for_nonsymmetric_and_nonstationary_input_tensors J V time i j
    let B₀:SpinRealMatrix:=Matrix.of (fun a b:Ix3=>V a.succ b.succ)
    have same:B₀=(-m) • Ω₀:=rows
    change (J.transpose*V*J) i.succ j.succ=(L.transpose*B₀*L) i j at rr
    rw [same] at rr
    simpa only [V,Ω₁,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul] using rr
  apply actualHorizontal_density_curvature_reconstruction 1 m q.re q.im one_ne_zero E₁ B₁ B₂ Ω₁ (fun i j:Ix3=>(J.transpose*T*J) i.succ j.succ) (fun i j:Ix3=>(J.transpose*R*J) i.succ j.succ) (fun i j:Ix3=>(J.transpose*D₁*J) i.succ j.succ)
  · intro i j;exact congrArg (fun K:M3=>K j i) sk1
  · intro i j;simpa only [one_mul,neg_one_mul] using (fb i j).1
  · intro i j;simpa only [one_mul,neg_one_mul] using (fa i j).1
  · intro i j;simpa only [one_mul] using (fa i j).2
  · exact source

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_an_original_Hodge_positive_source_room_pays_B2_plus_Q_equals_m_times_c_on_every_true_orthonormal_horizontal_frame_for_its_own_square_metric_both_original_projective_fields_and_all_curl_components
