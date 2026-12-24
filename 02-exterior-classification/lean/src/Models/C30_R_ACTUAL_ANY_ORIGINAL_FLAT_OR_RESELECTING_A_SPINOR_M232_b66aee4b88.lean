import integration_tod3.RecoveryActualRotationNormLocallyConstant
import integration_tod3.RecoveryActualConformalCurvaturePhysicalRechart
import integration_tod3.RecoveryActualSameManifoldDevelopsFromLocalImprovedSpin
import integration_tod3.SpinActualNativeOpenParallelFlatness

/-! A local spin limit at a physical point can have a different atlas
index from its electrovac chart. Its single Euclidean development is
intrinsic: only its true Jacobian Gram, not a spin basis, is used to
read rotation and the full curvature in the requested chart. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function SpinClifford PairedGeometry SpatialChartCovariance Tod4 RestHarmonic
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 14000000

private theorem kn_true_Euclidean_flat_chart_from_its_own_jacobian_Gram
    (Ω:Set SpaceModel) (O:IsOpen Ω) (h:SpatialCov2) (Y:SpaceModel→SpaceModel)
    (S:∀y∈Ω,∀i j,h y i j=h y j i) (P:∀y∈Ω,∀v:Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (Ys:ContDiffOn ℝ ∞ Y Ω) (gramRead:∀y∈Ω,(actualNativeSpatialJacobian Y y).transpose*actualNativeSpatialJacobian Y y=h y)
    (x:SpaceModel)(hx:x∈Ω):
    ∃ K : OpenPartialHomeomorph SpaceModel SpaceModel,∃ U : Set SpaceModel,
      IsOpen U ∧ x∈K.source ∧ K x∈U ∧ U⊆K.target ∧ MapsTo K.symm U Ω ∧
      ContDiffOn ℝ ∞ K.symm U ∧ ∀y∈U,actualCoordinatePull K.symm h y=1:=by
  let C:=actualNativeSpatialJacobian Y
  have Udet(z:SpaceModel)(hz:z∈Ω):IsUnit (C z).det:=by
    apply isUnit_iff_ne_zero.mpr
    intro bad
    have d:=congrArg Matrix.det (gramRead z hz)
    change ((C z).transpose*C z).det=(h z).det at d
    rw [Matrix.det_mul,Matrix.det_transpose,bad,zero_mul] at d
    exact (isUnit_iff_ne_zero.mp (actual_native_spin_h_det_unit _ (S z hz) (P z hz))) d.symm
  have D(z:SpaceModel)(hz:z∈Ω):HasFDerivAt Y (actualNativeCoframeVector (C z)) z:=by
    have L:fderiv ℝ Y z=actualNativeCoframeVector (C z):=by
      apply ContinuousLinearMap.ext
      intro v
      apply PiLp.ext
      intro i
      have p:=congrFun (actual_spatial_transfer_vector (fderiv ℝ Y z) v) i
      have q:=congrFun (actual_spatial_transfer_vector (actualNativeCoframeVector (C z)) v) i
      rw [actual_native_coframe_vector_writes_matrix] at q
      exact p.symm.trans q
    exact L ▸ ((Ys.contDiffAt (O.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨K,Kx,_,Ke,_⟩:=actual_native_developing_local_inverse Y x (C x) (D x hx)
    (Ys.contDiffAt (O.mem_nhds hx)) (Udet x hx)
  let W := K.target∩K.symm ⁻¹' Ω
  have Wo : IsOpen W := K.symm.continuousOn.isOpen_inter_preimage K.open_target O
  have Xw : K x∈W := by
    refine ⟨K.map_source Kx,?_⟩
    change K.symm (K x)∈Ω
    rw [K.left_inv Kx]
    exact hx
  have wT : W⊆K.target := fun _ hy=>hy.1
  have ws (y : SpaceModel) (hy : y∈W) : ContDiffAt ℝ ∞ K.symm y := by
    let z := K.symm y
    let L : SpaceModel≃L[ℝ]SpaceModel :=
      (LinearEquiv.ofBijective (actualNativeCoframeVector (C z)).toLinearMap
        (actual_native_developing_coframe_bijective (C z)
          (Udet z hy.2))).toContinuousLinearEquiv
    have eq : Y ∘ K.symm=ᶠ[𝓝 y]id := (K.open_target.eventually_mem hy.1).mono fun w hw=>by
      change Y (K.symm w)=w
      rw [←Ke,K.right_inv hw]
    exact rest_mass_actual_continuous_true_local_inverse_germ Y K.symm id y L
      (Ys.contDiffAt (O.mem_nhds hy.2)) (D z hy.2)
      (K.symm.continuousOn.continuousAt (K.open_target.mem_nhds hy.1)) contDiffAt_id eq
  refine ⟨K,W,Wo,Kx,Xw,wT,fun _ hy=>hy.2,fun y hy=>(ws y hy).contDiffWithinAt,?_⟩
  intro y hy
  let z := K.symm y
  let J := fderiv ℝ K.symm y
  have eq : Y ∘ K.symm=ᶠ[𝓝 y]id := (K.open_target.eventually_mem hy.1).mono fun w hw=>by
    change Y (K.symm w)=w
    rw [←Ke,K.right_inv hw]
  have sr := ((D z hy.2).comp y ((ws y hy).differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq eq.symm
  have cj : (actualNativeCoframeVector (C z)).comp J=ContinuousLinearMap.id ℝ SpaceModel :=
    sr.fderiv.symm.trans (fderiv_id (𝕜:=ℝ) (x:=y))
  have cjv (v : SpaceModel) : actualNativeCoframeVector (C z) (J v)=v :=
    congrArg (fun L : SpaceModel→L[ℝ]SpaceModel=>L v) cj
  let A := actualChartJacobian K.symm y
  have ax (a b : Ix3) : A a b=(J (endUnitAxis b)) a :=
    actual_axis_jacobian K.symm y ((ws y hy).differentiableAt (by simp)) a b
  have p : C z*A=1 := by
    ext a b
    have E := congrArg (fun v : SpaceModel=>v a) (cjv (endUnitAxis b))
    change actualNativeCoframeVector (C z) (J (endUnitAxis b)) a=(endUnitAxis b) a at E
    rw [actual_native_coframe_vector_component] at E
    rw [Matrix.mul_apply]
    simp_rw [ax]
    have R : actualNativeSpatialRow (C z) a (J (endUnitAxis b))=
        ∑ i : Ix3,C z a i*(J (endUnitAxis b)) i := by
      simp only [actualNativeSpatialRow,_root_.sum_apply,_root_.smul_apply,smul_eq_mul]
      rfl
    rw [←R,E]
    rw [Matrix.one_apply]
    change (if b=a then (1:ℝ) else 0)=(if a=b then (1:ℝ) else 0)
    by_cases E : a=b
    · simp [E]
    · simp [E,Ne.symm E]
  change A.transpose*h z*A=1
  rw [←gramRead z hy.2]
  calc
    _=(C z*A).transpose*(C z*A) := by simp only [Matrix.transpose_mul]; noncomm_ring
    _=1 := by rw [p,Matrix.transpose_one,one_mul]


private theorem kn_true_flat_Riemann_in_the_actual_identity_coordinates (x:SpaceModel)(i j:Ix3):
    actualNativeOriginalRiemannMatrix (fun _=>(1:SpinRealMatrix)) i j x=0:=by
  let g:SpatialCov2:=fun _=>1
  have sy(z:SpaceModel)(a b:Ix3):g z a b=g z b a:=
    congrArg (fun Z:SpinRealMatrix=>Z b a) (show (g z).transpose=g z by simp [g])
  have gg:actualNativeSpinGamma g=(fun _ _=>0):=by
    funext k z
    exact actual_native_h_connection_at_normal_jet_zero g z (fun d a b=>by simp [g,normCutSpatialPartial]) k
  ext l k
  have row:=actual_native_spin_Gamma_Riemann_matrix_read univ isOpen_univ g x (mem_univ x)
    (fun _ _=>contDiffOn_const) (fun z _=>sy z) (fun _ _=>actual_spin_identity_quadratic_pos) i j k l
  change normCutIntrinsicR (normCutIntrinsicGamma g) x (endUnitAxis i) (endUnitAxis j) (endUnitAxis k) l=0
  rw [←row,gg];simp [actualNativeSpinMatrixCurvature,actualNativeSpinPartialMatrix,normCutSpatialPartial]

theorem kn_actual_any_genuine_smooth_Euclidean_development_of_the_same_native_metric_supplies_its_full_flat_curvature_and_the_locally_constant_norm_of_the_rotation_of_each_actual_Killing_covector_in_the_given_chart
    (Ω:Set SpaceModel) (O:IsOpen Ω) (g:SpatialCov2) (Y:SpaceModel→SpaceModel)
    (p:SpaceModel→Tangent) (G:∀i j,ContDiffOn ℝ ∞ (fun z=>g z i j) Ω)
    (S:∀z∈Ω,∀i j,g z i j=g z j i) (P:∀z∈Ω,∀v:Tangent,v≠0→0<spinPhysicalQuadratic (g z) v)
    (Ys:ContDiffOn ℝ ∞ Y Ω) (gram:∀z∈Ω,(actualNativeSpatialJacobian Y z).transpose*actualNativeSpatialJacobian Y z=g z)
    (ps:∀i,ContDiffOn ℝ ∞ (fun z=>p z i) Ω)
    (kill:∀z∈Ω,actualRecoveryCovectorJet g p z+(actualRecoveryCovectorJet g p z).transpose=0)
    (x:SpaceModel)(hx:x∈Ω):
    (∀i j,actualNativeOriginalRiemannMatrix g i j x=0) ∧
      ∃c:ℝ,(fun z=>actualRecoveryTwoFormNormSquared (g z) (actualRecoveryRotationHalfExterior p z))=ᶠ[𝓝 x](fun _=>c):=by
  constructor
  · have rows(z:SpaceModel)(hz:z∈Ω):actualChartJacobian Y z=actualNativeSpatialJacobian Y z:=by
      ext a b
      change actualChartJacobian Y z a b=actualSpatialTransferMatrix (fderiv ℝ Y z) a b
      rw [actual_axis_jacobian Y z ((Ys.contDiffAt (O.mem_nhds hz)).differentiableAt (by simp)),actual_spatial_transfer_axis]
    have eq(z:SpaceModel)(hz:z∈Ω):g z=actualCoordinatePull Y (fun _=>1) z:=by
      change g z=(actualChartJacobian Y z).transpose*1*actualChartJacobian Y z
      rw [rows z hz,Matrix.mul_one]
      exact (gram z hz).symm
    have ju(z:SpaceModel)(hz:z∈Ω):IsUnit (actualChartJacobian Y z).det:=by
      apply isUnit_iff_ne_zero.mpr
      intro bad
      have e:=congrArg Matrix.det (eq z hz)
      change (g z).det=((actualChartJacobian Y z).transpose*1*actualChartJacobian Y z).det at e
      rw [Matrix.mul_one,Matrix.det_mul,Matrix.det_transpose,bad,zero_mul] at e
      exact (isUnit_iff_ne_zero.mp (actual_native_spin_h_det_unit _ (S z hz) (P z hz))) e
    intro i j
    rw [actual_native_riemann_matrix_same_metric_germ ((O.eventually_mem hx).mono eq) i j]
    exact actual_native_written_full_curvature_zero_pulls_through_genuine_rechart (fun _=>1) Y Ω univ O isOpen_univ Ys (fun _ _=>mem_univ _) ju (fun _ _=>contDiffOn_const) (fun _ _=>Matrix.transpose_one) (fun _ _=>actual_spin_identity_quadratic_pos) x hx (kn_true_flat_Riemann_in_the_actual_identity_coordinates (Y x)) i j
  obtain ⟨K,W,Wo,xS,Kx,WT,wΩ,Fs,eq⟩:=kn_true_Euclidean_flat_chart_from_its_own_jacobian_Gram Ω O g Y S P Ys gram x hx
  let f : SpaceModel→SpaceModel := K.symm
  let q := actualCoordinatePull f g
  let r := actualRecoveryCovectorPull f p
  obtain ⟨ρ,ρ0,ρW⟩ := Metric.isOpen_iff.mp Wo (K x) Kx
  let V := Metric.ball (K x) ρ
  have Vo : IsOpen V := Metric.isOpen_ball
  have Vc : IsPreconnected V := (convex_ball _ _).isPreconnected
  have Vy : K x∈V := Metric.mem_ball_self ρ0
  have vΩ : MapsTo f V Ω := fun y hy=>wΩ (ρW hy)
  have F : ContDiffOn ℝ ∞ f V := Fs.mono ρW
  have q1 (y : SpaceModel) (hy : y∈V) : q y=1 := eq y (ρW hy)
  have rS (a : Ix3) : ContDiffOn ℝ ∞ (fun y=>r y a) V := by
    change ContDiffOn ℝ ∞ (fun y=>∑ b : Ix3,actualChartJacobian f y b a*p (f y) b) V
    exact ContDiffOn.sum fun b _=>(actual_chartJacobian_smoothOn f V Vo F b a).mul
      ((ps b).comp F vΩ)
  have jU (y : SpaceModel) (hy : y∈V) : IsUnit (actualChartJacobian f y).det := by
    have A := congrArg Matrix.det (q1 y hy)
    change ((actualChartJacobian f y).transpose*g (f y)*actualChartJacobian f y).det=
      (1:SpinRealMatrix).det at A
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at A
    apply isUnit_iff_ne_zero.mpr
    intro h
    rw [h,zero_mul,mul_zero] at A
    exact zero_ne_one A
  have gU (y : SpaceModel) (hy : y∈V) : IsUnit (g (f y)).det :=
    actual_native_spin_h_det_unit _ (S _ (vΩ hy)) (P _ (vΩ hy))
  have gS (y : SpaceModel) (hy : y∈V) : ∀ᶠ w in 𝓝 (f y),(g w).transpose=g w :=
    (O.eventually_mem (vΩ hy)).mono fun w hw=>Matrix.ext (fun a b=>S w hw b a)
  have gd (y : SpaceModel) (hy : y∈V) (a b : Ix3) : DifferentiableAt ℝ (fun w=>g w a b) (f y) :=
    ((G a b).contDiffAt (O.mem_nhds (vΩ hy))).differentiableAt (by simp)
  have pd (y : SpaceModel) (hy : y∈V) (a : Ix3) : DifferentiableAt ℝ (fun w=>p w a) (f y) :=
    ((ps a).contDiffAt (O.mem_nhds (vΩ hy))).differentiableAt (by simp)
  have f₂ (y : SpaceModel) (hy : y∈V) : ContDiffAt ℝ 2 f y :=
    (F.contDiffAt (Vo.mem_nhds hy)).of_le (by simp)
  have newK (y : SpaceModel) (hy : y∈V) :
      actualRecoveryCovectorJet q r y+(actualRecoveryCovectorJet q r y).transpose=0 := by
    let J := actualChartJacobian f y
    let Q := actualRecoveryCovectorJet g p (f y)
    have e : actualRecoveryCovectorJet q r y=J.transpose*Q*J :=
      actual_recovery_covariant_real_one_form_jet_pulls g f p y (f₂ y hy) (jU y hy)
        (gS y hy) (gU y hy) (gd y hy) (pd y hy)
    rw [e]
    calc
      _=J.transpose*(Q+Q.transpose)*J := by
        simp only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_add,Matrix.add_mul,mul_assoc]
      _=0 := by rw [kill (f y) (vΩ hy),mul_zero,zero_mul]
  have Γ (y : SpaceModel) (hy : y∈V) (i : Ix3) : actualNativeSpinGamma q i y=0 := by
    have E : q=ᶠ[𝓝 y](fun _=>1) := (Vo.eventually_mem hy).mono fun y hy=>q1 y hy
    rw [actual_native_spin_Gamma_metric_germ E i]
    exact actual_native_h_connection_at_normal_jet_zero (fun _=>1) y
      (fun d a b=>by simp [normCutSpatialPartial]) i
  have D (y : SpaceModel) (hy : y∈V) (i j : Ix3) :
      normCutSpatialPartial (fun w=>r w j) y i+normCutSpatialPartial (fun w=>r w i) y j=0 := by
    have R := congrFun (congrFun (newK y hy) i) j
    change actualNativeCovectorDerivative q r y i j+actualNativeCovectorDerivative q r y j i=0 at R
    simpa only [actualNativeCovectorDerivative,Γ y hy,Matrix.zero_apply,zero_mul,Finset.sum_const_zero,sub_zero]
      using R
  obtain ⟨A,FA⟩ := actual_recovery_same_flat_Killing_rotation_form_is_constant V Vo Vc r rS (K x) Vy D
  let C := actualRecoveryTwoFormNormSquared (1:SpinRealMatrix) A
  have c (y : SpaceModel) (hy : y∈V) :
      actualRecoveryTwoFormNormSquared (g (f y)) (actualRecoveryRotationHalfExterior p (f y))=C := by
    have R := actual_recovery_rotation_half_exterior_pulls_through_true_chart g f p y
      (f₂ y hy) (jU y hy) (gS y hy) (gU y hy) (gd y hy) (pd y hy)
    have E := actual_recovery_TwoForm_norm_is_same_under_metric_and_form_pull (g (f y))
      (actualRecoveryRotationHalfExterior p (f y)) _ (jU y hy) (gU y hy)
    change actualRecoveryTwoFormNormSquared (q y)
      ((actualChartJacobian f y).transpose*actualRecoveryRotationHalfExterior p (f y)*
        actualChartJacobian f y)=_ at E
    rw [←R,q1 y hy,FA hy] at E
    exact E.symm
  refine ⟨C,?_⟩
  have near : ∀ᶠ y in 𝓝 x,K y∈V :=
    (K.continuousOn.continuousAt (K.open_source.mem_nhds xS)).eventually (Vo.eventually_mem Vy)
  filter_upwards [near,K.open_source.eventually_mem xS] with y hy ys
  have F := c (K y) hy
  change actualRecoveryTwoFormNormSquared (g (K.symm (K y)))
    (actualRecoveryRotationHalfExterior p (K.symm (K y)))=C at F
  rwa [K.left_inv ys] at F

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_any_genuine_smooth_Euclidean_development_of_the_same_native_metric_supplies_its_full_flat_curvature_and_the_locally_constant_norm_of_the_rotation_of_each_actual_Killing_covector_in_the_given_chart
