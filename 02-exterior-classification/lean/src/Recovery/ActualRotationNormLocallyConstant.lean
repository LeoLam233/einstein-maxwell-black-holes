import integration_tod3.RecoveryActualRotationFlatKillingGerm
import integration_tod3.RecoveryActualFlatChartWithCenter

/-! Same conformal geometry, same Killing covector: the
parallel-spin coordinates transport its rotation two-form
to one actual Cartesian ball and back to the original point.
The true rotation norm is therefore locally constant. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function SpinClifford PairedGeometry SpatialChartCovariance Tod4
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000

theorem actual_recovery_same_Killing_rotation_norm_locally_constant
    (Ω : Set SpaceModel) (O : IsOpen Ω) (g : SpatialCov2)
    (z : SpaceModel→Spin) (p : SpaceModel→Tangent)
    (G : ∀ a b,ContDiffOn ℝ ∞ (fun y=>g y a b) Ω)
    (S : ∀ y∈Ω,∀ a b,g y a b=g y b a)
    (P : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (g y) v)
    (Z : ∀ a,ContDiffOn ℝ ∞ (fun y=>z y a) Ω)
    (sn : ∀ y∈Ω,sqSpin (z y)=1)
    (sp : ∀ y∈Ω,∀ i,actualNativeSpinCov g i z y=0)
    (ps : ∀ a,ContDiffOn ℝ ∞ (fun y=>p y a) Ω)
    (kill : ∀ y∈Ω,actualRecoveryCovectorJet g p y+(actualRecoveryCovectorJet g p y).transpose=0)
    (x : SpaceModel) (hx : x∈Ω) :
    ∃ c : ℝ,(fun y=>actualRecoveryTwoFormNormSquared (g y) (actualRecoveryRotationHalfExterior p y))
      =ᶠ[𝓝 x](fun _=>c) := by
  obtain ⟨K,W,Wo,xS,Kx,WT,wΩ,Fs,eq⟩ :=
    actual_recovery_local_flat_chart_from_same_unit_parallel_spin_with_center Ω O g z G S P Z sn sp x hx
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

#print axioms actual_recovery_same_Killing_rotation_norm_locally_constant
end
end EMClassification.Tod3.Recovery