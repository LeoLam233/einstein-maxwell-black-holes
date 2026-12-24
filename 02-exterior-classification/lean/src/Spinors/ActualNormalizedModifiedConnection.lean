import integration_tod3.SpinActualNativeArbitraryPairedSubtraction
import integration_tod3.SpinConnectionResidual

/-! The actual normalized spinor's connection jet is the jet in
C30R L4985–4995, not a formal choice of an error. The same h
and same fourth-root regularizer control its genuine norm. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Tod4 PairedGeometry SpinRegularization
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9500000

theorem actual_native_spin_cov_real_scalar_product
    (h : SpatialCov2) (c : SpaceModel→ℝ) (z : SpaceModel→Spin) (x : SpaceModel)
    (cd : DifferentiableAt ℝ c x) (zd : ∀ a,DifferentiableAt ℝ (fun y=>z y a) x) (i : Ix3) :
    actualNativeSpinCov h i (fun y=>c y • z y) x=
      (normCutSpatialPartial c x i) • z x+c x • actualNativeSpinCov h i z x := by
  have S : actualNativeSpinPartial i (fun y=>c y • z y) x=
      (normCutSpatialPartial c x i) • z x+c x • actualNativeSpinPartial i z x := by
    funext a
    change fderiv ℝ (fun y=>c y • z y a) x (endUnitAxis i)=
      fderiv ℝ c x (endUnitAxis i) • z x a+c x • fderiv ℝ (fun y=>z y a) x (endUnitAxis i)
    have D : HasFDerivAt (fun y=>c y • z y a) _ x := cd.hasFDerivAt.smul (zd a).hasFDerivAt
    rw [D.fderiv]
    simp [add_comm]
  have C : writtenSpinConnection (actualNativeSpinFrameGamma h x i) (c x • z x)=
      c x • writtenSpinConnection (actualNativeSpinFrameGamma h x i) (z x) := by
    have H := map_smul (actualNativeSpinLiftLinear (actualNativeSpinFrameGamma h x i))
      (c x) (z x)
    exact H
  unfold actualNativeSpinCov
  rw [S,C,smul_add,add_assoc]

theorem actual_native_orthonormal_spin_jet_real_scalar_product
    (h : SpatialCov2) (c : SpaceModel→ℝ) (z : SpaceModel→Spin) (x : SpaceModel)
    (cd : DifferentiableAt ℝ c x) (zd : ∀ a,DifferentiableAt ℝ (fun y=>z y a) x) (i : Ix3) :
    actualNativeOrthoSpinFirst h (fun y=>c y • z y) x i=
      (actualNativeFrameD h c x i) • z x+c x • actualNativeOrthoSpinFirst h z x i := by
  let W := fun j : Ix3=>actualSpinFrame (h x) j i
  let D := fun j : Ix3=>normCutSpatialPartial c x j
  let V := fun j : Ix3=>actualNativeSpinCov h j z x
  change (∑ j : Ix3,W j • actualNativeSpinCov h j (fun y=>c y • z y) x)=
    (∑ j : Ix3,W j*D j) • z x+c x • (∑ j : Ix3,W j • V j)
  calc
    _=(∑ j : Ix3,((W j*D j) • z x+c x • (W j • V j))) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [actual_native_spin_cov_real_scalar_product h c z x cd zd j,smul_add]
      change W j • (D j • z x)+W j • (c x • V j)=(W j*D j) • z x+c x • (W j • V j)
      rw [←smul_smul,smul_comm (W j) (c x)]
    _=_ := by rw [Finset.sum_add_distrib,Finset.sum_smul,Finset.smul_sum]


theorem actual_native_frame_gradient_inv
    (h : SpatialCov2) (f : SpaceModel→ℝ) (x : SpaceModel)
    (fd : DifferentiableAt ℝ f x) (f₀ : f x≠0) :
    actualNativeFrameD h (fun y=>(f y)⁻¹) x=(-((f x)^2)⁻¹) • actualNativeFrameD h f x := by
  have H := (hasDerivAt_inv f₀).comp_hasFDerivAt x fd.hasFDerivAt
  change HasFDerivAt (fun y=>(f y)⁻¹) _ x at H
  funext i
  change (∑ j : Ix3,actualSpinFrame (h x) j i*normCutSpatialPartial (fun y=>(f y)⁻¹) x j)=
    (-((f x)^2)⁻¹)*(∑ j : Ix3,actualSpinFrame (h x) j i*normCutSpatialPartial f x j)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold normCutSpatialPartial
  rw [H.fderiv]
  simp only [_root_.smul_apply,smul_eq_mul]
  ring

theorem actual_native_normalized_modified_spin_connection_reads_same_jet
    (h : SpatialCov2) (z : SpaceModel→Spin) (τ : SpaceModel→ℝ)
    (x : SpaceModel) (E : Tangent)
    (zd : ∀ a,DifferentiableAt ℝ (fun y=>z y a) x) (td : DifferentiableAt ℝ τ x)
    (tp : 0<τ x) (i : Ix3) :
    let F := actualNativeRegSpinF z τ
    let q := fun y=>normalizedSpin (F y) (z y)
    actualNativeOrthoSpinFirst h q x i+(1/2:ℂ) • clV E (cl i (q x))=
      improvedJet (F x) (actualNativeFrameTheta h z τ x) E (z x) (actualNativeOrthoSpinFirst h z x) i := by
  intro F q
  have p : 0<F x := source_f_positive (actual_sqSpin_nonneg _) tp
  have fd : DifferentiableAt ℝ F x := (actual_native_regularizer_differentiable z τ x zd td tp).1
  let c := fun y=>(F y)⁻¹
  have cd : DifferentiableAt ℝ c x := fd.inv p.ne'
  have qE : q=(fun y=>c y • z y) := by
    funext y a
    simp only [q,c,normalizedSpin,one_div,Pi.smul_apply,smul_eq_mul,Complex.real_smul]
  have G : actualNativeFrameD h F x=F x • actualNativeFrameTheta h z τ x :=
    (actual_native_frame_regularizer_gradient h z τ x zd td tp).2
  have J : actualNativeFrameD h c x i= -(F x)⁻¹*(actualNativeFrameTheta h z τ x) i := by
    rw [actual_native_frame_gradient_inv h F x fd p.ne',G]
    simp only [Pi.smul_apply,smul_eq_mul]
    field_simp [p.ne']
  unfold improvedJet
  rw [qE,actual_native_orthonormal_spin_jet_real_scalar_product h c z x cd zd,J]
  have Q : (fun y=>c y • z y) x=normalizedSpin (F x) (z x) := (congrFun qE x).symm
  rw [Q]
  congr 1
  funext a
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,normalizedSpin,one_div,smul_eq_mul,
    Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_neg,c]
  ring

#print axioms actual_native_spin_cov_real_scalar_product
#print axioms actual_native_frame_gradient_inv
#print axioms actual_native_normalized_modified_spin_connection_reads_same_jet
end
end EMClassification.Tod3.SpinClifford