import integration_tod3.RecoveryActualTrueProductNormalFields
import integration_tod3.RestActualWrittenFoliationProducer
import TOD4_ACTUAL_AF_DUAL_FRAME_BOUND_R2

/-! The frame for (trueproduct) exists on the original positive horizontal
section. Its first column is the metric-produced future normal. Reflect a
spatial column if necessary to implement the original Hodge orientation. -/
namespace EMClassification.Tod3.Recovery
open Tod4 StationaryTransform StationaryRicci RestHarmonic SpinClifford
open scoped BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2900000

def actualRecoveryAdaptedReflection : FourMatrix := Matrix.diagonal ![1,-1,1,1]

theorem actual_recovery_reflection_preserves_normal_Minkowski_gram :
    actualRecoveryAdaptedReflection.det= -1 ∧
    actualRecoveryAdaptedReflection.transpose*ηLorentzFour*actualRecoveryAdaptedReflection=
      ηLorentzFour := by
  constructor
  · unfold actualRecoveryAdaptedReflection
    rw [Matrix.det_diagonal,Fin.prod_univ_four]
    norm_num
  · unfold actualRecoveryAdaptedReflection ηLorentzFour mpChartDiagonal
    rw [Matrix.diagonal_transpose,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext i
    fin_cases i <;> norm_num

theorem actual_recovery_same_spacelike_section_has_original_oriented_normal_frame
    (G : Cov2) (z : SpaceTimeModel) (M : MetricConnectionAt G z)
    (lor : (G z).det<0) (sym : (G z).transpose=G z)
    (pos : ∀ v : Ix3→ℝ,v≠0→0<spinPhysicalQuadratic (restMassPhysicalSpatialBlock G z) v)
    (s : ℝ) (hs : s=1 ∨ s= -1) :
    let N := restMassTrueGraphLapse G z
    let n := restMassTrueGraphNormal G z
    0<N ∧ ∃ J : FourMatrix, 0<s*J.det ∧ ηLorentzFour=J.transpose*G z*J ∧
      J 0 0=N⁻¹ ∧ (∀ i : Ix3,J 0 i.succ=0) ∧
      J *ᵥ frameUnit 0=n.ofLp := by
  intro N n
  obtain ⟨hd,e,en,sp,ortho⟩ := rest_mass_actual_spacelike_written_block_has_adapted_frame
    G z M lor sym pos
  obtain ⟨Np,_,unit,lower⟩ := rest_mass_true_graph_normal_really_future_and_unit G z M lor hd
  have n0 : n 0=N⁻¹ := by
    have q := rest_mass_foliation_normal_covector_reads_time G _ _ z n lower
    change chartB G z n n= -N*n 0 at q
    rw [unit] at q
    apply (mul_right_inj' (show N≠0 from Np.ne')).mp
    rw [mul_inv_cancel₀ (show N≠0 from Np.ne')]
    linarith only [q]
  let J := (normFrameRows e).transpose
  have met : ηLorentzFour=J.transpose*(G z)*J := by
    have f := (norm_frame_gram_from_actual_ortho G z e ortho).symm
    simpa only [J,normDFrame_is_etaLorentz,Matrix.transpose_transpose,normFramePullMat] using f
  have t (i : Ix4) : J i 0=n i := by
    change e 0 i=n i
    rw [en]
  have a (i : Ix3) : J 0 i.succ=0 := sp i
  have col (B : FourMatrix) : B *ᵥ frameUnit 0=fun i=>B i 0 := by
    funext i
    simp [Matrix.mulVec,dotProduct,frameUnit,Pi.single_apply,mul_ite]
  have non : J.det≠0 := by
    intro hz
    have f := congrArg Matrix.det met
    rw [ηLorentzFour_det,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,hz,zero_mul,mul_zero] at f
    norm_num at f
  refine ⟨Np,?_⟩
  by_cases plus : 0<s*J.det
  · exact ⟨J,plus,met,(t 0).trans n0,a,(col J).trans (funext t)⟩
  · let R := actualRecoveryAdaptedReflection
    obtain ⟨rd,rg⟩ := actual_recovery_reflection_preserves_normal_Minkowski_gram
    have signed : s*J.det<0 := lt_of_le_of_ne (le_of_not_gt plus)
      (mul_ne_zero (by rcases hs with h|h <;> rw [h] <;> norm_num) non)
    refine ⟨J*R,?_,?_,?_,?_,?_⟩
    · rw [Matrix.det_mul,show R.det= -1 from rd]
      linarith only [signed]
    · rw [←rg]
      calc
        R.transpose*ηLorentzFour*R=R.transpose*(J.transpose*G z*J)*R := by rw [←met]
        _=(J*R).transpose*G z*(J*R) := by rw [Matrix.transpose_mul]; noncomm_ring
    · change ((J*actualRecoveryAdaptedReflection):FourMatrix) 0 0=N⁻¹
      rw [actualRecoveryAdaptedReflection,Matrix.mul_diagonal]
      change J 0 0*1=N⁻¹
      rw [mul_one,t,n0]
    · intro i
      change ((J*actualRecoveryAdaptedReflection):FourMatrix) 0 i.succ=0
      rw [actualRecoveryAdaptedReflection,Matrix.mul_diagonal,a,zero_mul]
    · rw [col]
      funext i
      change ((J*actualRecoveryAdaptedReflection):FourMatrix) i 0=n i
      rw [actualRecoveryAdaptedReflection,Matrix.mul_diagonal]
      change J i 0*1=n i
      rw [mul_one,t]

#print axioms actual_recovery_reflection_preserves_normal_Minkowski_gram
#print axioms actual_recovery_same_spacelike_section_has_original_oriented_normal_frame
end
end EMClassification.Tod3.Recovery
