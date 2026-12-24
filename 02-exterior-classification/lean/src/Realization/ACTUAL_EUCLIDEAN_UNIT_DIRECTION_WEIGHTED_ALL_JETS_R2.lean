import TOD2_REALIZATION_ACTUAL_EUCLIDEAN_INVERSE_RADIUS_WEIGHTED_ALL_JETS_R4

/-! Every genuine Euclidean derivative of the *same* nominal
direction x/|x| has homogeneous degree minus its order. -/
namespace EMClassification.ConverseGlue
open Set Filter Function
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000

def originalActualEuclideanDirection (x:SpaceModel) : SpaceModel:=‖x‖⁻¹ • x

theorem actual_euclidean_unit_direction_smooth_on_punctured_space :
    ContDiffOn ℝ ∞ originalActualEuclideanDirection ({0}ᶜ:Set SpaceModel) := by
  intro x X
  have X₀:x≠0:=X
  have h : ContDiffAt ℝ ∞ (fun y:SpaceModel=>‖y‖⁻¹) x:=
    (contDiffAt_norm ℝ X₀).inv (norm_pos_iff.mpr X₀).ne'
  exact (h.smul contDiffAt_id).contDiffWithinAt

theorem actual_euclidean_unit_direction_iterated_Frechet_homogeneous
    (a:ℝ) (A:0<a) (n:ℕ) (x:SpaceModel) :
    (a^n) • iteratedFDeriv ℝ n originalActualEuclideanDirection (a • x)=
      iteratedFDeriv ℝ n originalActualEuclideanDirection x := by
  have Q : (fun z:SpaceModel=>originalActualEuclideanDirection (a • z))=originalActualEuclideanDirection := by
    funext y
    change ‖a • y‖⁻¹ • (a • y)=‖y‖⁻¹ • y
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos A,mul_inv_rev,smul_smul,mul_assoc,
      inv_mul_cancel₀ A.ne',mul_one]
  exact (actual_iterated_native_frechet_dilation originalActualEuclideanDirection a A.ne' n x).symm.trans
    (congrArg (fun d=>iteratedFDeriv ℝ n d x) Q)

theorem actual_euclidean_unit_direction_all_weighted_jets (n:ℕ) :
    ∃C>0,∀x:SpaceModel,x≠0→
      ‖iteratedFDeriv ℝ n originalActualEuclideanDirection x‖≤C/‖x‖^n := by
  let U:Set SpaceModel:={0}ᶜ
  let K:=Metric.sphere (0:SpaceModel) 1
  have O:IsOpen U:=isClosed_singleton.isOpen_compl
  have KU:K⊆U:=by
    intro x X
    have Y:‖x‖=1:=by
      change x∈Metric.sphere (0:SpaceModel) 1 at X
      simpa only [Metric.mem_sphere,dist_zero_right] using X
    intro X₀
    have z:x=0:=X₀
    rw [z,norm_zero] at Y
    exact zero_ne_one Y
  have Kc := (ContinuousOn.continuousOn_iteratedFDeriv actual_euclidean_unit_direction_smooth_on_punctured_space O
    (show (n:ℕ∞ω)≤∞ by simp)).norm.mono KU
  obtain ⟨C,B⟩:=(isCompact_sphere (0:SpaceModel) 1).bddAbove_image Kc
  refine ⟨max C 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro x X
  let a:=‖x‖
  let y:=originalActualEuclideanDirection x
  have A:0<a:=norm_pos_iff.mpr X
  have Y:y∈K:=by
    change dist (a⁻¹ • x) 0=1
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr A)]
    exact inv_mul_cancel₀ A.ne'
  have Q:a • y=x:=by
    change a • (a⁻¹ • x)=x
    rw [smul_smul,mul_inv_cancel₀ A.ne',one_smul]
  have D:=congrArg norm (actual_euclidean_unit_direction_iterated_Frechet_homogeneous a A n y)
  rw [Q,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg A.le _)] at D
  apply (le_div_iff₀ (pow_pos A _)).2
  rw [mul_comm,D]
  exact (B (mem_image_of_mem _ Y)).trans (le_max_left _ _)

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.actual_euclidean_unit_direction_smooth_on_punctured_space
#print axioms EMClassification.ConverseGlue.actual_euclidean_unit_direction_iterated_Frechet_homogeneous
#print axioms EMClassification.ConverseGlue.actual_euclidean_unit_direction_all_weighted_jets
