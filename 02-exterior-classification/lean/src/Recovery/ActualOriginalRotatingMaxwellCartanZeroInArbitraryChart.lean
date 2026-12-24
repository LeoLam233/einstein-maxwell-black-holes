import integration_tod3.RecoveryActualNormalRaisedOriginalKillingAndBackTransport
import integration_tod3.RecoveryActualAxialElectricZeroAtSameInnerEnd

/-! The scalar X(u) of the actual rotating equality data has zero
differential in its ORIGINAL arbitrary spatial chart. Rechart the true
axial one-form, its Killing jet, signed db, Maxwell harmonicity and both
raised fields through one and the same normal chart and descend. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function SpinClifford PairedGeometry SpatialChartCovariance Tod4
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 15500000

theorem actual_recovery_rotating_same_physical_axial_electric_has_zero_original_derivative
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2) (p : SpaceModel→Tangent)
    (u b : SpaceModel→ℝ) (σ : ℝ) (σ0 : σ≠0)
    (H : ∀ a c,ContDiffOn ℝ ∞ (fun y=>h y a c) Ω) (U : ContDiffOn ℝ ∞ u Ω) (B : ContDiffOn ℝ ∞ b Ω)
    (ps : ∀a,ContDiffOn ℝ ∞ (fun y=>p y a) Ω)
    (S : ∀ y∈Ω,∀ a c,h y a c=h y c a)
    (P : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (x : SpaceModel) (hx : x∈Ω)
    (kill : actualRecoveryCovectorJet h p x+(actualRecoveryCovectorJet h p x).transpose=0)
    (harm : actualRecoveryDensityLaplace h u x=0)
    (row : actualRecoveryLogDifferentialAxis b=ᶠ[𝓝 x](fun y=>
      (σ*actualHorizontalChartDensity h y) • cross3 (actualRecoveryGradient h u y) (actualNativeRaiseCovector h p y))) :
    HasFDerivAt (actualRecoveryAxialElectricRead u (actualNativeRaiseCovector h p)) (0 : SpaceModel→L[ℝ]ℝ) x := by
  have hS (y : SpaceModel) (hy : y∈Ω) : (h y).transpose=h y :=
    Matrix.ext (fun i j=>S y hy j i)
  have around (y : SpaceModel) (hy : y∈Ω) : ∀ᶠ z in 𝓝 y,(h z).transpose=h z :=
    (O.eventually_mem hy).mono hS
  have hd (y : SpaceModel) (hy : y∈Ω) (a b : Ix3) :=
    ((H a b).contDiffAt (O.mem_nhds hy)).differentiableAt (by simp)
  obtain ⟨f,F,f0,Ju,q0,qz⟩ := actual_recovery_native_normal_chart_from_original_spatial_metric h x
    (around x hx) (P x hx) (hd x hx)
  let J := actualChartJacobian f
  let q := actualCoordinatePull f h
  have jf : ∀ a b,ContDiffOn ℝ ∞ (fun y=>J y a b) univ :=
    actual_chartJacobian_smoothOn f univ isOpen_univ F.contDiffOn
  have JE : J=actualSpatialJacobian f := by
    funext y
    ext i j
    change actualChartJacobian f y i j=actualSpatialTransferMatrix (fderiv ℝ f y) i j
    rw [actual_axis_jacobian f y (F.differentiable (by simp) y),actual_spatial_transfer_axis]
  have JC : ContinuousAt (fun y=>(J y).det) (0:SpaceModel) := by
    rw [JE]
    exact actual_spatial_jacobian_det_continuousAt f 0 (F.contDiffAt.of_le (by simp))
  have JN : ∀ᶠ y in 𝓝 (0:SpaceModel),IsUnit (J y).det :=
    (JC.eventually (isClosed_singleton.isOpen_compl.mem_nhds
      (show (J 0).det∉({0}:Set ℝ) from isUnit_iff_ne_zero.mp Ju))).mono fun _ v=>isUnit_iff_ne_zero.mpr v
  have fΩ : ∀ᶠ y in 𝓝 (0:SpaceModel),f y∈Ω :=
    F.continuous.continuousAt.eventually (O.eventually_mem (f0.symm ▸ hx))
  obtain ⟨V,sub,Vo,zV⟩ := mem_nhds_iff.mp (show {y : SpaceModel|f y∈Ω ∧ IsUnit (J y).det}∈𝓝 0 from fΩ.and JN)
  have vΩ : MapsTo f V Ω := fun _ hy=>(sub hy).1
  have vJ (y : SpaceModel) (hy : y∈V) : IsUnit (J y).det := (sub hy).2
  have hj (a b : Ix3) : ContDiffOn ℝ ∞ (fun y=>J y a b) V := (jf a b).mono (Set.subset_univ V)
  have Hf (a b : Ix3) : ContDiffOn ℝ ∞ (fun y=>h (f y) a b) V := (H a b).comp F.contDiffOn vΩ
  have qs (a b : Ix3) : ContDiffOn ℝ ∞ (fun y=>q y a b) V :=
    actual_spatial_matrix_mul_smoothOn _ J V
      (actual_spatial_matrix_mul_smoothOn (fun y=>(J y).transpose) (h∘f) V
        (fun a b=>hj b a) Hf) hj a b
  have qS (y : SpaceModel) (hy : y∈V) : (q y).transpose=q y := by
    change ((J y).transpose*h (f y)*J y).transpose=(J y).transpose*h (f y)*J y
    simp only [Matrix.transpose_mul,Matrix.transpose_transpose,hS (f y) (vΩ hy),mul_assoc]
  have s (y : SpaceModel) (hy : y∈V) (i j : Ix3) : q y i j=q y j i :=
    congrFun (congrFun (qS y hy) j) i
  have qp (y : SpaceModel) (hy : y∈V) : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (q y) v :=
    actual_spatial_metric_pull_positive (h (f y)) (J y) (vJ y hy) (P (f y) (vΩ hy))
  have D (y : SpaceModel) (hy : y∈V) : IsUnit (h (f y)).det :=
    actual_native_spin_h_det_unit _ (S _ (vΩ hy)) (P _ (vΩ hy))
  let r := actualRecoveryCovectorPull f p
  have rs (i : Ix3) : ContDiffOn ℝ ∞ (fun y=>r y i) V := by
    change ContDiffOn ℝ ∞ (fun y=>∑ j : Ix3,J y j i*p (f y) j) V
    exact ContDiffOn.sum fun j _=>(hj j i).mul ((ps j).comp F.contDiffOn vΩ)
  have rd (i : Ix3) := ((rs i).contDiffAt (Vo.mem_nhds zV)).differentiableAt (by simp)
  have pd (y : SpaceModel) (hy : y∈Ω) (a : Ix3) := ((ps a).contDiffAt (O.mem_nhds hy)).differentiableAt (by simp)
  have jf0 (a b : Ix3) : DifferentiableAt ℝ (fun z=>h z a b) (f 0) := hd _ (vΩ zV) a b
  have pull := actual_recovery_covariant_real_one_form_jet_pulls h f p 0
    (F.contDiffAt.of_le (by simp)) Ju (around _ (vΩ zV)) (D _ zV) jf0 (pd _ (vΩ zV))
  have k0 : actualRecoveryCovectorJet h p (f 0)+(actualRecoveryCovectorJet h p (f 0)).transpose=0 := f0.symm ▸ kill
  have ks : actualRecoveryCovectorJet q r 0+(actualRecoveryCovectorJet q r 0).transpose=0 := by
    let k := actualRecoveryCovectorJet h p (f 0)
    change k+k.transpose=0 at k0
    change actualRecoveryCovectorJet q r 0=(J 0).transpose*k*J 0 at pull
    rw [pull]
    calc
       _=(J 0).transpose*(k+k.transpose)*J 0 := by simp only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_add,Matrix.add_mul,mul_assoc]
       _=0 := by rw [k0,mul_zero,zero_mul]
  have xk (i j : Ix3) : normCutSpatialPartial (fun y=>actualNativeRaiseCovector q r y j) 0 i+
      normCutSpatialPartial (fun y=>actualNativeRaiseCovector q r y i) 0 j=0 := by
    rw [actual_recovery_raised_original_covector_jet_in_true_normal_chart V Vo q r qs s qp 0 zV q0 qz rd i j,
      actual_recovery_raised_original_covector_jet_in_true_normal_chart V Vo q r qs s qp 0 zV q0 qz rd j i]
    exact congrFun (congrFun ks i) j
  have qharm := (actual_recovery_original_harmonic_pulls_into_same_real_chart Ω V O Vo h f u H U S P
    F.contDiffOn vΩ vJ 0 zV).2 (f0.symm ▸ harm)
  have nz : (actualSpatialJacobian f 0).det≠0 := by rw [←JE]; exact isUnit_iff_ne_zero.mp Ju
  obtain ⟨a,sign,sg⟩ := actual_spatial_jacobian_local_constant_sign f 0 (F.contDiffAt.of_le (by simp)) nz
  have a0 : a≠0 := by rcases sign with h|h <;> rw [h] <;> norm_num
  have sg' : ∀ᶠ y in 𝓝 (0:SpaceModel),(J y).det=a*|(J y).det| := by
    filter_upwards [sg] with y hy
    rw [JE]
    rcases sign with h|h
    · simpa only [h,one_mul] using hy.2.symm
    · rw [hy.2,h,neg_one_mul,neg_one_mul,neg_neg]
  have ro : ∀ᶠ y in 𝓝 (0:SpaceModel),actualRecoveryLogDifferentialAxis b (f y)=
      (σ*actualHorizontalChartDensity h (f y)) • cross3 (actualRecoveryGradient h u (f y)) (actualNativeRaiseCovector h p (f y)) := by
    have germ : actualRecoveryLogDifferentialAxis b=ᶠ[𝓝 (f 0)](fun y=>
        (σ*actualHorizontalChartDensity h y) • cross3 (actualRecoveryGradient h u y) (actualNativeRaiseCovector h p y)) := by rwa [f0]
    exact F.continuous.continuousAt.eventually germ
  have rr : actualRecoveryLogDifferentialAxis (b∘f)=ᶠ[𝓝 (0:SpaceModel)](fun y=>
      ((σ*a)*actualHorizontalChartDensity q y) • cross3 (actualRecoveryGradient q (u∘f) y) (actualNativeRaiseCovector q r y)) := by
    filter_upwards [Vo.eventually_mem zV,sg',ro] with y hy gy by'
    exact actual_recovery_axial_Maxwell_signed_covector_pulls_at_point h f u b p y σ a (F.differentiable (by simp) y)
      ((U.contDiffAt (O.mem_nhds (vΩ hy))).differentiableAt (by simp))
      ((B.contDiffAt (O.mem_nhds (vΩ hy))).differentiableAt (by simp)) (vJ _ hy) gy (D _ hy) by'
  let old := actualRecoveryAxialElectricRead u (actualNativeRaiseCovector h p)
  let new := actualRecoveryAxialElectricRead (u∘f) (actualNativeRaiseCovector q r)
  have read : new=ᶠ[𝓝 (0:SpaceModel)](old∘f) := by
    filter_upwards [Vo.eventually_mem zV] with y hy
    exact actual_recovery_axial_scalar_reads_identically_after_rechart h f u p y (F.differentiable (by simp) y)
      ((U.contDiffAt (O.mem_nhds (vΩ hy))).differentiableAt (by simp)) (vJ _ hy) (D _ hy)
  have z (i : Ix3) : normCutSpatialPartial new 0 i=0 :=
    actual_recovery_Maxwell_Cartan_true_normal_axial_electric_constant_first_jet V Vo q (u∘f) (b∘f) (actualNativeRaiseCovector q r)
      (σ*a) (mul_ne_zero σ0 a0) qs (U.comp F.contDiffOn vΩ) s qp 0 zV q0 qz
      (((B.comp F.contDiffOn vΩ).contDiffAt (Vo.mem_nhds zV)).of_le (by simp))
      (actual_recovery_same_raised_axial_field_is_differentiable_in_chart V Vo q r qs s qp 0 zV rd) xk qharm rr i
  have o0 : actualRecoveryLogDifferentialAxis (old∘f) 0=0 := by
    funext i
    change fderiv ℝ (old∘f) 0 (endUnitAxis i)=0
    rw [←read.fderiv_eq]
    exact z i
  have od : DifferentiableAt ℝ old (f 0) := actual_recovery_same_axial_electric_read_differentiable_in_chart
    h p u _ ((U.contDiffAt (O.mem_nhds (vΩ zV))).of_le (by simp))
    (actual_recovery_same_raised_axial_field_is_differentiable_in_chart Ω O h p H S P _ (vΩ zV) (pd _ (vΩ zV)))
  have back := actual_recovery_zero_scalar_differential_descends_through_genuine_chart f old 0 (F.differentiable (by simp) 0) od Ju o0
  rwa [f0] at back

#print axioms actual_recovery_rotating_same_physical_axial_electric_has_zero_original_derivative
end
end EMClassification.Tod3.Recovery