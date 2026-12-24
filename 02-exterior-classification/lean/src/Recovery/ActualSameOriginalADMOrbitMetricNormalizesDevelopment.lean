import integration_tod3.RestActualOriginalPhysicalEndReceipt
import integration_tod3.RestActualOriginalOrbitGammaTail
import integration_tod3.RecoveryActualUnmarkedOuterDevelopmentFromSameGram
import integration_tod3.RecoveryActualChosenOuterOrthogonalNormalization

/-! In the static equality case the conformal spatial Gram is the
original harmonic orbit metric gamma. Its quantitative far-end jet,
invertibility, asymptotic orthogonal matrix and affine price come from
the single original electrovac receipt, not auxiliary AF assumptions. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Metric SpinClifford PairedGeometry RestHarmonic Tod4
open scoped Topology ContDiff Manifold BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000

theorem actual_recovery_original_log_orbit_error_two_powers (r : ℝ) (hr : 0<r) :
    (1+Real.log r)/r^2≤2*r^(-(3/2):ℝ) ∧ (1+Real.log r)/r^3≤2*r^(-(5/2):ℝ) := by
  let a := Real.sqrt r
  have a0 : 0<a := Real.sqrt_pos.mpr hr
  have a2 : a^2=r := Real.sq_sqrt hr.le
  have log : 1+Real.log r≤2*a := by
    have L := Real.log_le_sub_one_of_pos a0
    have eq : Real.log r=2*Real.log a := by rw [←a2,Real.log_pow];norm_num
    linarith only [L,eq]
  have e₃ : r^((3/2):ℝ)=r*a := by
    rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add hr,Real.rpow_one,←Real.sqrt_eq_rpow]
  have e₅ : r^((5/2):ℝ)=r^2*a := by
    rw [show (5/2:ℝ)=(2:ℕ)+1/2 by norm_num,Real.rpow_add hr,Real.rpow_natCast,←Real.sqrt_eq_rpow]
  constructor
  · refine (div_le_div_of_nonneg_right log (sq_nonneg r)).trans_eq ?_
    rw [Real.rpow_neg hr.le,e₃]
    field_simp
    nlinarith only [a2]
  · refine (div_le_div_of_nonneg_right log (pow_nonneg hr.le 3)).trans_eq ?_
    rw [Real.rpow_neg hr.le,e₅]
    field_simp
    nlinarith only [a2]

theorem actual_recovery_positive_metric_matrix_room_at_identity :
    ∃ δ>0,∃ K≥0,∀ T:SpinRealMatrix,‖T-1‖≤δ→IsUnit T.det ∧ ∀ i j,|(T⁻¹) i j|≤K := by
  let U : Set SpinRealMatrix := {T|T.det≠0}
  have e (a b : Ix3) : ContDiff ℝ ∞ (fun T:SpinRealMatrix=>T a b) := by fun_prop
  have d : ContDiff ℝ ∞ (fun T:SpinRealMatrix=>T.det) :=
    contDiffOn_univ.mp (actualMatrix_det_contDiffOn univ id (fun i j=>(e i j).contDiffOn))
  have o : IsOpen U := isOpen_ne_fun d.continuous continuous_const
  have s (t : Ix3×Ix3) : ContDiffOn ℝ ∞ (fun T:SpinRealMatrix=>(T⁻¹) t.1 t.2) U :=
    actualMatrix_inverse_coefficient_contDiffOn U id (fun i j=>(e i j).contDiffOn) (fun _ h=>h) _ _
  obtain ⟨δ,δ0,K,K0,sub,bound,_⟩ := rest_actual_finite_smooth_coefficients_uniform U o _ s 1 (by simp [U])
  refine ⟨δ,δ0,K,K0,?_⟩
  intro T ht
  have inB : T∈closedBall (1:SpinRealMatrix) δ := mem_closedBall.mpr (by rwa [dist_eq_norm])
  exact ⟨isUnit_iff_ne_zero.mpr (sub inB),fun i j=>bound (i,j) T inB⟩

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def actualRecoveryOriginalOrbitGamma {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
    (D : RestActualOriginalPhysicalEndReceipt H τ) (x : SpaceModel) : SpinRealMatrix :=
  restActualPhysicalOrbitMetric D.A.toPhysicalChart.metric (restTimeWrittenSlice τ x)

theorem actual_recovery_original_ADM_orbit_Gram_normalizes_same_development
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    (Y : SpaceModel→SpaceModel) (R₀ : ℝ) (Ys : ContDiffOn ℝ 2 Y {y|R₀<‖y‖})
    (gram : ∀ y,R₀<‖y‖→(actualNativeSpatialJacobian Y y).transpose*actualNativeSpatialJacobian Y y=actualRecoveryOriginalOrbitGamma D y) :
    ∃ (A : SpaceModel≃ₗᵢ[ℝ]SpaceModel) (S B M₀ : ℝ),0≤B ∧ 0≤M₀ ∧
      ∀ x,S≤‖x‖→
        0<(actualNativeSpatialJacobian (fun y=>A.symm (Y y)) x).det ∧
        ‖fderiv ℝ (fun y=>A.symm (Y y)) x-ContinuousLinearMap.id ℝ SpaceModel‖≤B*‖x‖^(-(3/2):ℝ) ∧
        ‖A.symm (Y x)-x‖≤M₀ := by
  let g := actualRecoveryOriginalOrbitGamma D
  obtain ⟨U,C,C0,rate⟩ := rest_actual_same_physical_orbit_gamma_log_first_jet D.critical D.cutDomain
  obtain ⟨δ,δ0,K,K0,room⟩ := actual_recovery_positive_metric_matrix_room_at_identity
  have van : Tendsto (fun s:ℝ=>(2*C)*s^(-(3/2):ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (_root_.tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/2)).const_mul (2*C)
  obtain ⟨h,small⟩ := eventually_atTop.mp (van.eventually (Iio_mem_nhds δ0))
  let R := max 1 (max R₀ (max h U))
  have R1 : 1≤R := le_max_left _ _
  have Rbase : R₀≤R := (le_max_left _ _).trans (le_max_right _ _)
  have Rh : h≤R := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have RU : U≤R := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have priced (y : SpaceModel) (hy : R<‖y‖) (i j : Ix3) :
      |g y i j-(1:SpinRealMatrix) i j|≤(2*C)*‖y‖^(-(3/2):ℝ) ∧
      ∀ d : Ix3,|normCutSpatialPartial (fun z=>g z i j) y d|≤(2*C)*‖y‖^(-(5/2):ℝ) := by
    have p := actual_recovery_original_log_orbit_error_two_powers ‖y‖ (zero_lt_one.trans_le (R1.trans hy.le))
    obtain ⟨q,w⟩ := rate y (RU.trans_lt hy) i j
    change |g y i j-restActualOrbitDelta i j|≤_ at q
    have de : restActualOrbitDelta i j=(1:SpinRealMatrix) i j := by simp [restActualOrbitDelta,Matrix.one_apply]
    rw [de] at q
    constructor
    · exact q.trans ((mul_le_mul_of_nonneg_left p.1 C0).trans_eq (by ring))
    · intro d
      exact (w d).trans ((mul_le_mul_of_nonneg_left p.2 C0).trans_eq (by ring))
  have near (y : SpaceModel) (hy : R<‖y‖) : ‖g y-1‖≤δ := by
    refine ((Matrix.norm_le_iff (by positivity : 0≤(2*C)*‖y‖^(-(3/2):ℝ))).mpr ?_).trans (small _ (Rh.trans hy.le)).le
    intro i j
    rw [Matrix.sub_apply,Real.norm_eq_abs]
    exact (priced y hy i j).1
  have ray (i j : Ix3) : Tendsto (fun s:ℝ=>g (s • endUnitAxis 0) i j) atTop (𝓝 ((1:SpinRealMatrix) i j)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) ?_ van
    filter_upwards [eventually_gt_atTop R] with s hs
    have sn : 0≤s := (zero_le_one.trans R1).trans hs.le
    have rad : ‖s • endUnitAxis (0:Ix3)‖=s := by rw [norm_smul,Real.norm_of_nonneg sn,actual_recovery_end_axis_norm,mul_one]
    have q := (priced (s • endUnitAxis 0) (rad.symm ▸ hs) i j).1
    rwa [rad] at q
  have smooth : ContDiffOn ℝ 2 Y {y|R<‖y‖} := Ys.mono fun y hy=>Rbase.trans_lt hy
  have lift := actual_recovery_unmarked_outer_development_from_same_original_metric R (δ+2) K (2*C)
    (zero_lt_one.trans_le R1) (by positivity) K0 (by positivity) g Y smooth
    (fun y hy=>gram _ (Rbase.trans_lt hy)) (fun y hy=>(room _ (near y hy)).1)
    (fun y hy j=>by
      have sl := (Matrix.norm_le_iff δ0.le).mp (near y hy) j j
      rw [Matrix.sub_apply,Matrix.one_apply_eq,Real.norm_eq_abs] at sl
      have e := (abs_le.mp sl).2
      nlinarith only [e,δ0.le,sq_nonneg δ])
    (fun y hy=>(room _ (near y hy)).2) (fun y hy i j k=>(priced y hy i j).2 k) ray
  obtain ⟨A,B,M₀,B0,M0,eq⟩ := lift
  obtain ⟨S,_,all⟩ := actual_recovery_selected_end_normalized_cartesian_jacobian_positive A Y (4*R+2) B M₀
    (fun x hx=>(Ys.contDiffAt ((isOpen_lt continuous_const continuous_norm).mem_nhds
      (show R₀<‖x‖ by linarith only [Rbase,R1,hx]))).differentiableAt (by norm_num)) eq
  exact ⟨A,S,B,M₀,B0,M0,all⟩

#print axioms actual_recovery_original_log_orbit_error_two_powers
#print axioms actual_recovery_positive_metric_matrix_room_at_identity
#print axioms actual_recovery_original_ADM_orbit_Gram_normalizes_same_development
end
end EMClassification.Tod3.Recovery
