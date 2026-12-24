import integration_tod3.SpinActualNativeMetricGradientDivergence
import integration_tod3.SpinActualNativeArbitraryLichnerowicz

/-! The exact unweighted C30R spin current at any point in any
actual h-chart. No chosen h=I chart is presumed over the domain.
The Laplacian, curvature and Dirac current use the same spinor
and actual intrinsic metric throughout. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Tod4
open scoped Topology ContDiff BigOperators
noncomputable section

def actualNativeRealSpinPairLeft (z : Spin) : Spin→ₗ[ℝ]ℝ where
  toFun := fun w=>hRe w z
  map_add' := fun _ _=>actual_spin_pair_add_left _ _ _
  map_smul' := fun r w=>by change hRe (r • w) z=r*hRe w z; spin_components

theorem actual_native_covariant_hRe_product
    (h : SpatialCov2) (v w : SpaceModel→Spin) (x : SpaceModel) (i : Ix3)
    (vd : ∀ a,DifferentiableAt ℝ (fun y=>v y a) x)
    (wd : ∀ a,DifferentiableAt ℝ (fun y=>w y a) x) :
    normCutSpatialPartial (fun y=>hRe (v y) (w y)) x i=
      hRe (actualNativeSpinCov h i v x) (w x)+hRe (v x) (actualNativeSpinCov h i w x) := by
  rw [actual_native_spin_hRe_partial v w x i vd wd]
  unfold actualNativeSpinCov
  rw [actual_spin_pair_add_left,hRe_add_right,
    actual_written_spin_connection_skew (actualNativeSpinFrameGamma h x i) (v x) (w x)]
  ring

set_option maxHeartbeats 2000000 in
theorem actual_native_spin_Laplace_frame_trace
    (F : SpinRealMatrix) (W : Ix3→Spin) (N : SecondSpinJet) (z : Spin) :
    (∑ i : Ix3,∑ j : Ix3,(F*F.transpose) i j*(2*hRe (N i j) z+2*hRe (W j) (W i)))=
      lapNormAt z (fun a=>∑ i : Ix3,F i a • W i)
        (fun a b=>∑ i : Ix3,∑ j : Ix3,(F i a*F j b) • N i j) := by
  have f1 : Fin.succ (0:Fin 2)=(1:Fin 3) := rfl
  have f2 : (Fin.succ (0:Fin 1)).succ=(2:Fin 3) := rfl
  simp only [lapNormAt,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_succ,
    Fin.sum_univ_zero,f1,f2,add_zero]
  spin_components

theorem actual_native_spin_gradU_divergence_arbitrary
    (h : SpatialCov2) (H : ∀ a b,ContDiff ℝ ∞ (fun y=>h y a b))
    (sy : ∀ y a b,h y a b=h y b a)
    (po : ∀ y (v : Tangent),v≠0→0<spinPhysicalQuadratic (h y) v)
    (z : SpaceModel→Spin) (Z : ∀ a,ContDiff ℝ ∞ (fun y=>z y a)) (x : SpaceModel) :
    actualHorizontalIntrinsicDivergence h (actualNativeSpinGradU h z) x=
      lapNormAt (z x) (actualNativeOrthoSpinFirst h z x) (actualNativeOrthoSpinSecond h z x) := by
  let p : SpaceModel→Tangent := fun y j=>normCutSpatialPartial (fun t=>sqSpin (z t)) y j
  let w := actualNativeSpinCov h
  let Γ := fun i=>actualNativeSpinGamma h i x
  have Q (j : Ix3) : (fun y=>p y j)=(fun y=>2*hRe (w j z y) (z y)) :=
    funext (fun y=>actual_native_spin_cov_norm_trace h z y (fun a=>(Z a).differentiable (by simp) y) j)
  have pd (j : Ix3) : DifferentiableAt ℝ (fun y=>p y j) x := by
    have S := actual_native_spin_hRe_differentiable (w j z) z x
      (fun a=>(actual_native_spin_cov_smooth h H sy po z Z j a).differentiable (by simp) x)
      (fun a=>(Z a).differentiable (by simp) x)
    rw [Q j]
    exact (differentiableAt_const _).mul S
  have E (i j : Ix3) : actualNativeCovectorDerivative h p x i j=
      2*hRe (actualNativeSpinTensorHessian h z x i j) (z x)+2*hRe (w j z x) (w i z x) := by
    let v := w j z
    have vd (a : Fin 2) := (actual_native_spin_cov_smooth h H sy po z Z j a).differentiable (by simp) x
    have zd (a : Fin 2) := (Z a).differentiable (by simp) x
    unfold actualNativeCovectorDerivative
    rw [Q j,actual_native_spin_scalar_axis_mul _ _ x i
      ((hasFDerivAt_const (𝕜:=ℝ) (2:ℝ) x).differentiableAt)
      (actual_native_spin_hRe_differentiable v z x vd zd)]
    have c : normCutSpatialPartial (fun _ : SpaceModel=>(2:ℝ)) x i=0 := by
      rw [normCutSpatialPartial,(hasFDerivAt_const (𝕜:=ℝ) (2:ℝ) x).fderiv]
      rfl
    rw [c,zero_mul,zero_add,actual_native_covariant_hRe_product h v z x i vd zd]
    let L := actualNativeRealSpinPairLeft (z x)
    have M : hRe (actualNativeSpinTensorHessian h z x i j) (z x)=
        hRe (w i v x) (z x)-∑ k : Ix3,Γ i k j*hRe (w k z x) (z x) := by
      change L (w i v x-∑ k : Ix3,Γ i k j • w k z x)=L (w i v x)-∑ k : Ix3,Γ i k j*L (w k z x)
      rw [map_sub,map_sum]
      simp only [map_smul,smul_eq_mul]
    have P (k : Ix3) : p x k=2*hRe (w k z x) (z x) := congrFun (Q k) x
    simp only [P,M,←Finset.mul_sum,show ∀ (a b : ℝ),a*(2*b)=2*(a*b) from fun _ _=>by ring]
    change 2*(hRe (w i v x) (z x)+hRe (v x) (w i z x))-
      2*(∑ k : Ix3,Γ i k j*hRe (w k z x) (z x))=
      2*(hRe (w i v x) (z x)-∑ k : Ix3,Γ i k j*hRe (w k z x) (z x))+
        2*hRe (v x) (w i z x)
    ring
  change actualHorizontalIntrinsicDivergence h (actualNativeRaiseCovector h p) x=_
  rw [actual_native_raise_covector_divergence_trace h H sy po p x pd]
  simp_rw [E]
  rw [actual_native_spin_h_inverse_same_frame (h x) (sy x) (po x)]
  exact actual_native_spin_Laplace_frame_trace (actualSpinFrame (h x)) (fun i=>w i z x)
    (actualNativeSpinTensorHessian h z x) (z x)

theorem actual_native_arbitrary_unweighted_spin_energy
    (h : SpatialCov2) (H : ∀ a b,ContDiff ℝ ∞ (fun y=>h y a b))
    (sy : ∀ y a b,h y a b=h y b a)
    (po : ∀ y (v : Tangent),v≠0→0<spinPhysicalQuadratic (h y) v)
    (z : SpaceModel→Spin) (Z : ∀ a,ContDiff ℝ ∞ (fun y=>z y a)) (x : SpaceModel) :
    actualNativeFullScalarCurvature h x/2*sqSpin (z x)=
      2*(sqSpin (actualNativeCovariantDirac h z x)-gradSquaredAt (actualNativeOrthoSpinFirst h z x))+
      actualHorizontalIntrinsicDivergence h (actualNativeSpinGradU h z) x+
      2*actualHorizontalIntrinsicDivergence h (actualNativeSpinB h z) x := by
  rw [actual_native_spin_gradU_divergence_arbitrary h H sy po z Z x,
    actual_native_spin_B_divergence h H sy po z Z x,
    actual_native_arbitrary_chart_Lichnerowicz_real_pair h H sy po z Z x,actual_lapNorm_split]
  ring

#print axioms actual_native_covariant_hRe_product
#print axioms actual_native_spin_gradU_divergence_arbitrary
#print axioms actual_native_arbitrary_unweighted_spin_energy
end
end EMClassification.Tod3.SpinClifford
