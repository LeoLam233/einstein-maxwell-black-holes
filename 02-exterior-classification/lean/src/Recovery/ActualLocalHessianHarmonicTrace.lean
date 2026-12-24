import integration_tod3.RecoveryActualLapseHessianInNormalCoordinates
import integration_tod3.SpinActualNativeMetricGradientDivergence

/-! The density Maxwell equation annihilates the trace of the
same physical covariant Hessian not only at one normal point:
the identity holds on an open written chart and may be
differentiated. No smooth extension across any seam is used. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 SpinClifford PairedGeometry SpatialChartCovariance
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 15500000

theorem actual_native_local_inverse_metric_compatibility
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2)
    (H : ∀ a b,ContDiffOn ℝ ∞ (fun y=>h y a b) Ω)
    (sy : ∀ y∈Ω,∀ a b,h y a b=h y b a)
    (po : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (x : SpaceModel) (hx : x∈Ω) (i : Ix3) :
    actualNativeSpinPartialMatrix (fun y=>(h y)⁻¹) i x=
      -(actualNativeSpinGamma h i x*(h x)⁻¹)-(h x)⁻¹*(actualNativeSpinGamma h i x).transpose := by
  let K := fun y=>(h y)⁻¹
  let Γ := actualNativeSpinGamma h i x
  have hd (a b : Ix3) := ((H a b).contDiffAt (O.mem_nhds hx)).differentiableAt (by simp)
  have kd (a b : Ix3) : DifferentiableAt ℝ (fun y=>K y a b) x :=
    ((actual_native_spin_inverse_h_smooth Ω h H sy po a b).contDiffAt
      (O.mem_nhds hx)).differentiableAt (by simp)
  have u (y : SpaceModel) (hy : y∈Ω) := actual_native_spin_h_det_unit (h y) (sy y hy) (po y hy)
  have P := actual_matrixChartPartial_inv h x i hd kd ((O.eventually_mem hx).mono u)
  have M : matrixChartPartial h x i=Γ.transpose*h x+h x*Γ :=
    actual_native_spin_metric_compatible h i x (u x hx)
      ((O.eventually_mem hx).mono fun y hy=>Matrix.ext (fun a b=>sy y hy b a))
  change actualNativeSpinPartialMatrix K i x= -(K x*matrixChartPartial h x i*K x) at P
  rw [P,M,Matrix.mul_add,Matrix.add_mul,←mul_assoc (K x) (h x) Γ,
    Matrix.nonsing_inv_mul _ (u x hx),one_mul]
  have E : K x*(Γ.transpose*h x)*K x=K x*Γ.transpose := by
    calc
      _=(K x*Γ.transpose)*(h x*K x) := by simp only [mul_assoc]
      _=_ := by rw [Matrix.mul_nonsing_inv _ (u x hx),mul_one]
  rw [E]
  abel

theorem actual_native_local_raise_gradient_divergence_trace
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2)
    (H : ∀ a b,ContDiffOn ℝ ∞ (fun y=>h y a b) Ω)
    (sy : ∀ y∈Ω,∀ a b,h y a b=h y b a)
    (po : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (p : SpaceModel→Tangent) (x : SpaceModel) (hx : x∈Ω)
    (pd : ∀ j,DifferentiableAt ℝ (fun y=>p y j) x) :
    actualHorizontalIntrinsicDivergence h (actualNativeRaiseCovector h p) x=
      ∑ i : Ix3,∑ j : Ix3,((h x)⁻¹) i j*actualNativeCovectorDerivative h p x i j := by
  let K := fun y=>(h y)⁻¹
  let Γ := fun i=>actualNativeSpinGamma h i x
  let W := actualNativeRaiseCovector h p
  let q := fun i j=>normCutSpatialPartial (fun y=>p y j) x i
  have kd (a b : Ix3) : DifferentiableAt ℝ (fun y=>K y a b) x :=
    ((actual_native_spin_inverse_h_smooth Ω h H sy po a b).contDiffAt
      (O.mem_nhds hx)).differentiableAt (by simp)
  have w (y : SpaceModel) (i : Ix3) : W y i=∑ j : Ix3,K y i j*p y j := rfl
  have J (i j : Ix3) : normCutSpatialPartial (fun y=>K y i j) x i=
      -(Γ i*K x) i j-(K x*(Γ i).transpose) i j :=
    congrArg (fun M : SpinRealMatrix=>M i j)
      (actual_native_local_inverse_metric_compatibility Ω O h H sy po x hx i)
  have d (i : Ix3) : normCutSpatialPartial (fun y=>W y i) x i=
      ∑ j : Ix3, ((-(Γ i*K x) i j-(K x*(Γ i).transpose) i j)*p x j+K x i j*q i j) := by
    let b (j : Ix3) (y : SpaceModel) := K y i j*p y j
    rw [show (fun y=>W y i)=(fun y=>∑ j : Ix3,b j y) from funext (fun y=>w y i)]
    have bd (j : Ix3) : DifferentiableAt ℝ (b j) x := (kd i j).mul (pd j)
    rw [actual_partial_fun_sum b x i bd]
    apply Finset.sum_congr rfl
    intro j _
    change normCutSpatialPartial (fun y=>K y i j*p y j) x i=_
    rw [actual_written_partial_mul _ _ x i (kd i j) (pd j),J]
  unfold actualHorizontalIntrinsicDivergence actualNativeCovectorDerivative
  change (∑ i : Ix3,(normCutSpatialPartial (fun y=>W y i) x i+
      ∑ k : Ix3,Γ i i k*W x k))=
    ∑ i : Ix3,∑ j : Ix3,K x i j*(q i j-∑ k : Ix3,Γ i k j*p x k)
  apply Finset.sum_congr rfl
  intro i _
  rw [d]
  simp_rw [w,Matrix.mul_apply,Matrix.transpose_apply]
  have f1 : Fin.succ (0:Fin 2)=(1:Fin 3) := rfl
  have f2 : (Fin.succ (0:Fin 1)).succ=(2:Fin 3) := rfl
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,f1,f2,add_zero]
  ring

def actualRecoveryHessianTrace (h : SpatialCov2) (u : SpaceModel→ℝ) (x : SpaceModel) : ℝ :=
  ∑ i : Ix3,∑ j : Ix3,((h x)⁻¹) i j*actualRecoveryCovariantHessian h u x i j

theorem actual_harmonic_density_true_covariant_trace_same_open_chart
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2) (u : SpaceModel→ℝ)
    (H : ∀ a b,ContDiffOn ℝ ∞ (fun y=>h y a b) Ω) (us : ContDiffOn ℝ ∞ u Ω)
    (sy : ∀ y∈Ω,∀ a b,h y a b=h y b a)
    (po : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (x : SpaceModel) (hx : x∈Ω) :
    actualRecoveryDensityLaplace h u x=actualHorizontalChartDensity h x*actualRecoveryHessianTrace h u x := by
  let p := actualRecoveryLogDifferentialAxis u
  let V := actualNativeRaiseCovector h p
  have pd (i : Ix3) : DifferentiableAt ℝ (fun y=>p y i) x :=
    ((actual_normCutSpatialPartial_smoothCoefficients u Ω O us i).contDiffAt
      (O.mem_nhds hx)).differentiableAt (by simp)
  have vd (i : Ix3) : DifferentiableAt ℝ (fun y=>V y i) x := by
    change DifferentiableAt ℝ (fun y=>∑ j,((h y)⁻¹) i j*p y j) x
    exact (HasFDerivAt.fun_sum (u:=(Finset.univ : Finset Ix3)) (fun j _=>
      (((actual_native_spin_inverse_h_smooth Ω h H sy po i j).contDiffAt
        (O.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.mul (pd j).hasFDerivAt)).differentiableAt
  have D : 0<(h x).det := by
    obtain ⟨E,B⟩ := actual_spin_coframe_gram_positive (h x) (sy x hx) (po x hx)
    rw [←E,Matrix.det_mul,Matrix.det_transpose]
    exact mul_pos B B
  change (∑ i : Ix3,fderiv ℝ (fun y=>actualHorizontalChartDensity h y*V y i) x (horizontalSpatialAxis i))=_
  rw [actualHorizontal_density_divergence_true h V x D
    (fun a b=>((H a b).contDiffAt (O.mem_nhds hx)).differentiableAt (by simp))
    ((O.eventually_mem hx).mono fun y hy=>Matrix.ext (fun a b=>sy y hy b a)) vd,
    actual_native_local_raise_gradient_divergence_trace Ω O h H sy po p x hx pd]
  rfl

#print axioms actual_native_local_inverse_metric_compatibility
#print axioms actual_native_local_raise_gradient_divergence_trace
#print axioms actual_harmonic_density_true_covariant_trace_same_open_chart
end
end EMClassification.Tod3.Recovery