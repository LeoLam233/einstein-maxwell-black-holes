
import TOD2_REALIZATION_ACTUAL_COMPACT_PROFILE_TIMES_TRUE_RADIUS_POWER_ALL_JETS_R4

/-! One exact differentiation of the same compact variable (1/r,n).
The real q and n derivatives in the profile are evaluated at the
actual unit vector, not at an independently selected direction. -/
namespace EMClassification.ConverseGlue
open Set Filter Function Metric
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1950000

def actualReciprocalRadius (x:SpaceModel) : ℝ := ‖x‖⁻¹

def actualCompactDifferentiatedProfile
    (F:(ℝ×SpaceModel)→ℝ) (m:ℕ) (v:SpaceModel) (p:ℝ×SpaceModel) : ℝ :=
  m*fderiv ℝ actualReciprocalRadius p.2 v * F p+
  fderiv ℝ F p (p.1*fderiv ℝ actualReciprocalRadius p.2 v,
    fderiv ℝ originalActualEuclideanDirection p.2 v)

theorem actual_compact_same_radius_and_direction_first_derivatives
    (x v:SpaceModel) (X:x≠0) :
    let q:=actualReciprocalRadius x
    let n:=originalActualEuclideanDirection x
    fderiv ℝ actualReciprocalRadius x v=q^2*fderiv ℝ actualReciprocalRadius n v ∧
    fderiv ℝ originalActualEuclideanDirection x v=q • fderiv ℝ originalActualEuclideanDirection n v := by
  intro q n
  let R:=‖x‖
  have R₀:0<R:=norm_pos_iff.mpr X
  have qR:q=R⁻¹:=rfl
  have nR:R • n=x:=by
    change R • (R⁻¹ • x)=x
    rw [smul_smul,mul_inv_cancel₀ R₀.ne',one_smul]
  have N:n≠0:=fun h=>X (by rw [←nR,h,smul_zero])
  have A (u:SpaceModel) (U:u≠0) : DifferentiableAt ℝ actualReciprocalRadius u:=by
    have S:ContDiffAt ℝ 1 actualReciprocalRadius u:=(contDiffAt_norm ℝ U).inv (norm_pos_iff.mpr U).ne'
    exact S.differentiableAt one_ne_zero
  have B (u:SpaceModel) (U:u≠0) : DifferentiableAt ℝ originalActualEuclideanDirection u:=
    ((actual_euclidean_unit_direction_smooth_on_punctured_space u U).contDiffAt
      (isClosed_singleton.isOpen_compl.mem_nhds U)).differentiableAt (by simp)
  have W : (fun y:SpaceModel=>actualReciprocalRadius (R • y))=
      (fun y=>R⁻¹*actualReciprocalRadius y):=by
    funext y
    simp only [actualReciprocalRadius,norm_smul,Real.norm_eq_abs,abs_of_pos R₀,mul_inv_rev]
    ring
  have Y : (fun y:SpaceModel=>originalActualEuclideanDirection (R • y))=originalActualEuclideanDirection:=by
    funext y
    change ‖R • y‖⁻¹ • (R • y)=‖y‖⁻¹ • y
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos R₀,mul_inv_rev,smul_smul,mul_assoc,
      inv_mul_cancel₀ R₀.ne',mul_one]
  have C : HasFDerivAt (fun y:SpaceModel=>R • y) (R • ContinuousLinearMap.id ℝ SpaceModel) n:=
    (hasFDerivAt_id n).const_smul R
  have data₁ := ((nR.symm ▸ (A x X).hasFDerivAt).comp n C).fderiv
  have data₂ := ((nR.symm ▸ (B x X).hasFDerivAt).comp n C).fderiv
  have m₁ := congrArg (fun L:SpaceModel→L[ℝ]ℝ=>L v) data₁
  have m₂ := congrArg (fun L:SpaceModel→L[ℝ]SpaceModel=>L v) data₂
  have E₁ : (fderiv ℝ (fun y=>actualReciprocalRadius (R • y)) n) v=
    fderiv ℝ actualReciprocalRadius x (R • v):=by
      simpa only [Function.comp_def,ContinuousLinearMap.comp_apply,_root_.smul_apply,
        ContinuousLinearMap.id_apply,nR] using m₁
  have E₂ : (fderiv ℝ (fun y=>originalActualEuclideanDirection (R • y)) n) v=
    fderiv ℝ originalActualEuclideanDirection x (R • v):=by
      simpa only [Function.comp_def,ContinuousLinearMap.comp_apply,_root_.smul_apply,
        ContinuousLinearMap.id_apply,nR] using m₂
  rw [W,((A n N).hasFDerivAt.const_mul R⁻¹).fderiv,map_smul] at E₁
  rw [Y,map_smul] at E₂
  constructor
  · change R⁻¹*fderiv ℝ actualReciprocalRadius n v=R*fderiv ℝ actualReciprocalRadius x v at E₁
    rw [qR]
    field_simp [R₀.ne'] at E₁ ⊢
    nlinarith only [E₁]
  · rw [qR,E₂,smul_smul,inv_mul_cancel₀ R₀.ne',one_smul]

theorem actual_compact_weight_spatial_derivative_exact_next_profile
    (F:(ℝ×SpaceModel)→ℝ) (m:ℕ) (x v:SpaceModel) (X:x≠0)
    (H:DifferentiableAt ℝ F (originalActualRadiusDirection x)) :
    fderiv ℝ (fun y:SpaceModel=>(actualReciprocalRadius y)^m*F (originalActualRadiusDirection y)) x v=
      (actualReciprocalRadius x)^(m+1)*actualCompactDifferentiatedProfile F m v (originalActualRadiusDirection x) := by
  let q:=actualReciprocalRadius x
  let n:=originalActualEuclideanDirection x
  let p:=originalActualRadiusDirection x
  have A : DifferentiableAt ℝ actualReciprocalRadius x:=by
    have S:ContDiffAt ℝ 1 actualReciprocalRadius x:=(contDiffAt_norm ℝ X).inv (norm_pos_iff.mpr X).ne'
    exact S.differentiableAt one_ne_zero
  have B : DifferentiableAt ℝ originalActualEuclideanDirection x:=
    ((actual_euclidean_unit_direction_smooth_on_punctured_space x X).contDiffAt
      (isClosed_singleton.isOpen_compl.mem_nhds X)).differentiableAt (by simp)
  have P : HasFDerivAt originalActualRadiusDirection
      ((fderiv ℝ actualReciprocalRadius x).prod (fderiv ℝ originalActualEuclideanDirection x)) x:=
    A.hasFDerivAt.prodMk B.hasFDerivAt
  have L := H.hasFDerivAt.comp x P
  have D := ((A.hasFDerivAt.pow m).mul L).fderiv
  change fderiv ℝ ((fun y:SpaceModel=>actualReciprocalRadius y^m)*(F∘originalActualRadiusDirection)) x v=_
  rw [D]
  simp only [_root_.add_apply,_root_.smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply,Function.comp_apply,smul_eq_mul,nsmul_eq_mul]
  obtain ⟨Q,N⟩:=actual_compact_same_radius_and_direction_first_derivatives x v X
  change (q^m)*fderiv ℝ F p (fderiv ℝ actualReciprocalRadius x v,
        fderiv ℝ originalActualEuclideanDirection x v)+
      F p*((m*q^(m-1))*fderiv ℝ actualReciprocalRadius x v)=_
  rw [Q,N]
  change q^m*fderiv ℝ F p (q^2*fderiv ℝ actualReciprocalRadius n v,
    q • fderiv ℝ originalActualEuclideanDirection n v)+
    F p*((m*q^(m-1))*(q^2*fderiv ℝ actualReciprocalRadius n v))=_
  have I : (q^2*fderiv ℝ actualReciprocalRadius n v,q • fderiv ℝ originalActualEuclideanDirection n v)=
      q • (q*fderiv ℝ actualReciprocalRadius n v,fderiv ℝ originalActualEuclideanDirection n v):=by
    apply Prod.ext
    · change q^2*fderiv ℝ actualReciprocalRadius n v=q*(q*fderiv ℝ actualReciprocalRadius n v)
      ring
    · rfl
  rw [I,map_smul]
  change q^m*(q*fderiv ℝ F p _)+F p*((m*q^(m-1))*(q^2*fderiv ℝ actualReciprocalRadius n v))=
    q^(m+1)*(m*fderiv ℝ actualReciprocalRadius n v*F p+
      fderiv ℝ F p (q*fderiv ℝ actualReciprocalRadius n v,fderiv ℝ originalActualEuclideanDirection n v))
  cases m with
  | zero => simp
  | succ m => simp only [Nat.succ_sub_one,pow_succ]; ring

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.actual_compact_same_radius_and_direction_first_derivatives
#print axioms EMClassification.ConverseGlue.actual_compact_weight_spatial_derivative_exact_next_profile
