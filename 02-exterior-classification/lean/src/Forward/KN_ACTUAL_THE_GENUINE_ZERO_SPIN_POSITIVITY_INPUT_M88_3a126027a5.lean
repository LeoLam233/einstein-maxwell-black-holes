import TOD2_FORWARD_KN_ACTUAL_A_SINGLE_FULLY_MEASURED_PAIRED_FRAME_TIES_BOTH_ERNST_SCALARS_THE_GENUINE_SHIFT_AND_THE_ENTIRE_NATIVE_SECOND_FUNDAMENTAL_FORM_TO_ITS_ZERO_COST_M42
import integration_tod3.SpinActualOuterGraphShiftFrame
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford PairedGeometry StationaryRotation StationaryTransform StationaryRicci ChartCovariance
open scoped Topology Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
local notation "E" => SpaceTimeModel

theorem kn_actual_the_genuine_horizontal_four_frame_already_makes_the_true_spatial_metric_positive_in_every_direction_with_no_extra_normalization_hypothesis
    (G:Cov2) (y:E) (J:FourMatrix) (s:ℝ) (gram:ηLorentzFour=J.transpose*G y*J) (sgn:0<s*J.det) (horizontal:∀i:Ix3,J 0 i.succ=0):
    let L:=actualRecoveryNativeSpatialFrameBlock J
    let h:=restMassPhysicalSpatialBlock G y
    L.transpose*h*L=1 ∧ ∀v:Tangent,v≠0→0<spinPhysicalQuadratic h v:=by
  intro L h
  have lu:=actual_recovery_a_genuine_adapted_frame_restricts_to_an_invertible_spatial_coframe J s sgn horizontal
  have g:L.transpose*h*L=1:=by
    ext i j
    have t:=congrArg (fun A:FourMatrix=>A i.succ j.succ) gram.symm
    have ent:ηLorentzFour i.succ j.succ=(1:SpinRealMatrix) i j:=by
      fin_cases i <;> fin_cases j <;> norm_num [ηLorentzFour,mpChartDiagonal,Matrix.diagonal_apply]
    rw [ent] at t
    change ((J.transpose*G y*J) i.succ j.succ)=(1:SpinRealMatrix) i j at t
    change ((L.transpose*h*L) i j)=(1:SpinRealMatrix) i j
    exact (show ((L.transpose*h*L) i j)=((J.transpose*G y*J) i.succ j.succ) from by
      simp only [Matrix.mul_apply,Matrix.transpose_apply]
      rw [Fin.sum_univ_succ (fun k:Ix4=>(∑a:Ix4,J a i.succ*G y a k)*J k j.succ),horizontal j,mul_zero,zero_add]
      apply Finset.sum_congr rfl
      intro k _
      change (∑a:Ix3,J a.succ i.succ*G y a.succ k.succ)*J k.succ j.succ=(∑a:Ix4,J a i.succ*G y a k.succ)*J k.succ j.succ
      rw [Fin.sum_univ_succ (fun a:Ix4=>J a i.succ*G y a k.succ),horizontal i,zero_mul,zero_add]).trans t
  refine ⟨g,?_⟩
  intro v nv
  let z:=L⁻¹ *ᵥ v
  have read:L *ᵥ z=v:=by change L *ᵥ (L⁻¹ *ᵥ v)=v;rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ lu,Matrix.one_mulVec]
  have nz:z≠0:=by intro zero;apply nv;rw [←read,zero,Matrix.mulVec_zero]
  have reg:L.transpose *ᵥ (h *ᵥ (L *ᵥ z))=z:=by rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,g,Matrix.one_mulVec]
  have comm(a b:Tangent):dot3 a b=dot3 b a:=by simp only [dot3];ring
  have price:spinPhysicalQuadratic h v=sq3 z:=by
    rw [SpinEnd.actual_spin_physical_quadratic_reads_dot_mulVec,←read,comm,←SpinEnd.actual_spin_transpose_pairing_mulVec,reg]
    rfl
  rw [price]
  exact lt_of_le_of_ne (norm_sq3_nonneg z) (Ne.symm (fun hz=>nz ((norm_sq3_zero z).mp hz)))

theorem kn_actual_the_source_zero_spin_measurement_itself_supplies_strict_three_metric_positivity_on_this_exact_original_horizontal_section
    (G F₁ F₂:Cov2) (C:E→SpinRealMatrix) (s:ℝ) (V₁ V₂:E→ℂ) (y:E)
    (trueGauss:knActualFullyMeasuredPhysicalGaussAt G F₁ F₂ C s V₁ V₂ y):
    ∀v:Tangent,v≠0→0<spinPhysicalQuadratic (restMassPhysicalSpatialBlock G y) v:=by
  obtain ⟨J,gram,sign,_,horizontal,_,_⟩:=trueGauss
  exact (kn_actual_the_genuine_horizontal_four_frame_already_makes_the_true_spatial_metric_positive_in_every_direction_with_no_extra_normalization_hypothesis G y J s gram sign horizontal).2

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_source_zero_spin_measurement_itself_supplies_strict_three_metric_positivity_on_this_exact_original_horizontal_section
