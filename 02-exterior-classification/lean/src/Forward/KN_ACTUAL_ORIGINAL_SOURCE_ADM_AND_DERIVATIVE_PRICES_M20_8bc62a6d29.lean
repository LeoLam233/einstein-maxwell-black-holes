import integration_tod3.RecoveryActualSameOriginalADMOrbitMetricNormalizesDevelopment

/-! Reuse the actual ADM orbit data before knowing whether the target
development is flat. These are consequences of the single original
electrovac end, so the KN curvature error is not folded into a fake
Euclidean pullback premise. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Metric SpinClifford PairedGeometry RestHarmonic Tod4
open scoped Topology ContDiff Manifold BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_raw_source_ADM_optical_metric_and_its_connection_have_uniform_far_prices
    (H:ClassificationInput (M:=M) (S:=S)) (τ:ℝ) (D:RestActualOriginalPhysicalEndReceipt H τ) (R₀:ℝ) :
    let g:=actualRecoveryOriginalOrbitGamma D
    ∃R≥R₀,1≤R ∧ ∃L≥0,∃K≥0,∃B≥0,
    (∀i j,Tendsto (fun t:ℝ=>g (t • endUnitAxis 0) i j) atTop (𝓝 ((1:SpinRealMatrix) i j))) ∧
      ∀x,R<‖x‖→IsUnit (g x).det ∧
        (∀i,g x i i≤L^2) ∧ (∀i j,|((g x)⁻¹) i j|≤K) ∧
        ∀i j k,|normCutSpatialPartial (fun z=>g z i j) x k|≤B*‖x‖^(-(5/2):ℝ) := by
  intro G
  let g := actualRecoveryOriginalOrbitGamma D
  obtain ⟨U,C,C0,rate⟩ := rest_actual_same_physical_orbit_gamma_log_first_jet D.critical D.cutDomain
  obtain ⟨δ,δ0,K,K0,room⟩ := actual_recovery_positive_metric_matrix_room_at_identity
  have van : Tendsto (fun s:ℝ=>(2*C)*s^(-(3/2):ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (_root_.tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/2)).const_mul (2*C)
  obtain ⟨h,small⟩ := eventually_atTop.mp (van.eventually (Iio_mem_nhds δ0))
  let R := max 1 (max R₀ (max h U))
  have R1 : 1≤R := le_max_left _ _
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
  refine ⟨R,(le_max_left _ _).trans (le_max_right _ _),R1,δ+2,by positivity,K,K0,2*C,by positivity,ray,?_⟩
  intro y hy
  refine ⟨(room _ (near y hy)).1,?_,(room _ (near y hy)).2,fun i j k=>(priced y hy i j).2 k⟩
  intro j
  have sl := (Matrix.norm_le_iff δ0.le).mp (near y hy) j j
  rw [Matrix.sub_apply,Matrix.one_apply_eq,Real.norm_eq_abs] at sl
  have e := (abs_le.mp sl).2
  change g y j j≤(δ+2)^2
  nlinarith only [e,δ0.le,sq_nonneg δ]
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_raw_source_ADM_optical_metric_and_its_connection_have_uniform_far_prices
