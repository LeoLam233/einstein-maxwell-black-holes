import TOD2_REALIZATION_KN_OFFSHELL_ACTUAL_WRITTEN_METRIC_NORM_FOUNDATION_R3

/-! Smoothness, stationarity and Lorentz signature are supplied for
the exact C30R off-axis metric in its original positive q chart,
as inputs to the genuine inverse stationary transformation. -/
namespace EMClassification.KNConverse
open Set Filter Function Tod4
open EMClassification.Tod3.StationaryTransform EMClassification.Tod3.StationaryPrimitive
open EMClassification.Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

theorem kn_offshell_actual_stationary_axis_unchanged
    (x:SpaceTimeModel) (t:ℝ) (i:Ix4) (hi:i≠0) :
    axisRead i (x+t • eAxis 0)=axisRead i x := by
  rw [map_add,map_smul,smul_eq_mul]
  have z : axisRead i (eAxis 0)=0 := by simp [axisRead,eAxis,hi]
  rw [z,mul_zero,add_zero]

theorem kn_offshell_actual_written_exterior_positivity
    (P:Parameters) (y:SpaceTimeModel) (hy:y∈actualKNPositiveOrientationBox (outer P)) :
    let r := axisRead 1 y
    let s := actualKNWrittenS y
    0<r ∧ 0<s ∧ s≤1 ∧ 0<radialDelta P r ∧ 0<sigma P r s := by
  let r := axisRead 1 y
  let q := axisRead 2 y
  let s := actualKNWrittenS y
  have Q : (-1:ℝ)<q ∧ q<1 := hy.2
  have s0 : 0<s := by
    change 0<1-q^2
    nlinarith only [mul_pos (sub_pos.mpr Q.2) (by linarith only [Q.1] : 0<1+q)]
  have s1 : s≤1 := by change 1-q^2≤1; linarith only [sq_nonneg q]
  obtain ⟨r0,d0,g0,_,_⟩ := kn_original_bl_exterior_positivity_and_radial_cap P r s hy.1 s0.le s1
  exact ⟨r0,s0,s1,d0,(sq_pos_of_pos r0).trans_le g0⟩

theorem kn_offshell_actual_written_metric_frame
    (P:Parameters) (y:SpaceTimeModel) (hy:y∈actualKNPositiveOrientationBox (outer P)) :
    let s := actualKNWrittenS y
    let r := axisRead 1 y
    let J := knOrientedPhysicalCoframe (radialA P r) P.spin s (radialDelta P r) (sigma P r s)
    0<J.det ∧ actualKNWrittenMetric P y=J.transpose*ηLorentzFour*J := by
  obtain ⟨_,S,_,D,G⟩ := kn_offshell_actual_written_exterior_positivity P y hy
  exact kn_actual_oriented_coframe_is_positive_and_reads_metric _ _ _ _ _ rfl D S G

theorem kn_offshell_actual_written_metric_lorentz
    (P:Parameters) (y:SpaceTimeModel) (hy:y∈actualKNPositiveOrientationBox (outer P)) :
    (actualKNWrittenMetric P y).det<0 ∧
      ∃ J : R4, IsUnit J.det ∧ actualKNWrittenMetric P y=J.transpose*ηLorentzFour*J := by
  let r := axisRead 1 y
  let s := actualKNWrittenS y
  let J := knOrientedPhysicalCoframe (radialA P r) P.spin s (radialDelta P r) (sigma P r s)
  obtain ⟨j,e⟩ := kn_offshell_actual_written_metric_frame P y hy
  have N : ηLorentzFour.det<0 := by rw [ηLorentzFour_det]; norm_num
  have h : IsUnit J.det := isUnit_iff_ne_zero.mpr j.ne'
  refine ⟨?_,J,h,e⟩
  rw [e]
  exact lorentzMetric_det_negative _ _ N h.ne_zero

theorem kn_offshell_actual_written_metric_symm (P:Parameters) (y:SpaceTimeModel) :
    (actualKNWrittenMetric P y).transpose=actualKNWrittenMetric P y := by
  unfold actualKNWrittenMetric knSamePhysicalMetric
  simp only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.diagonal_transpose,mul_assoc]

theorem kn_offshell_actual_written_metric_stationary (P:Parameters) (i j:Ix4) :
    translationInvariantOn (eAxis 0) (fun y=>actualKNWrittenMetric P y i j)
      (actualKNPositiveOrientationBox (outer P)) := by
  intro t y _ _
  simp only [actualKNWrittenMetric, actualKNWrittenS]
  rw [kn_offshell_actual_stationary_axis_unchanged y t 1 (by decide),
    kn_offshell_actual_stationary_axis_unchanged y t 2 (by decide)]

theorem kn_offshell_actual_written_metric_smooth (P:Parameters) (i j:Ix4) :
    ContDiffOn ℝ ∞ (fun y=>actualKNWrittenMetric P y i j) (actualKNPositiveOrientationBox (outer P)) := by
  intro y hy
  obtain ⟨_,S,_,D,G⟩ := kn_offshell_actual_written_exterior_positivity P y hy
  have d₀ : radialDelta P (axisRead 1 y)≠0 := D.ne'
  have σ₀ : sigma P (axisRead 1 y) (actualKNWrittenS y)≠0 := G.ne'
  have s₀ : actualKNWrittenS y≠0 := S.ne'
  apply ContDiffAt.contDiffWithinAt
  unfold actualKNWrittenMetric knSamePhysicalMetric
  simp only [actualKNWrittenS,radialA,radialDelta,sigma] at d₀ σ₀ s₀
  fin_cases i <;> fin_cases j <;>
    simp [knOrientedPhaseCoframe,Matrix.mul_apply,Matrix.transpose_apply,Matrix.diagonal_apply,
      Fin.sum_univ_four,div_eq_mul_inv,actualKNWrittenS,radialA,radialDelta,sigma] <;>
    fun_prop (disch:=assumption)

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_offshell_actual_written_exterior_positivity
#print axioms EMClassification.KNConverse.kn_offshell_actual_written_metric_lorentz
#print axioms EMClassification.KNConverse.kn_offshell_actual_written_metric_symm
#print axioms EMClassification.KNConverse.kn_offshell_actual_written_metric_stationary
#print axioms EMClassification.KNConverse.kn_offshell_actual_written_metric_smooth
