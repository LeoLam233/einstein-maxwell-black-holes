import integration_tod3.SpinActualNativeConformalClifford
import integration_tod3.SpinActualNativeConformalConnection

/-! Original C30R eq:spin-conformal for the actual native Dirac of h
and the actual native Dirac of positive λ²h, identifying the two
oriented coframes by the same multiplier. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter
open scoped Topology ContDiff BigOperators
noncomputable section

def actualNativeConformalSpinRescale (ℓ : SpaceModel→ℝ) (z : SpaceModel→Spin)
    (x : SpaceModel) : Spin := (((ℓ x)⁻¹:ℝ):ℂ) • z x

theorem actual_native_spin_inverse_multiplier_axis
    (ℓ : SpaceModel→ℝ) (lp : ∀ y,0<ℓ y) (x : SpaceModel)
    (ld : DifferentiableAt ℝ ℓ x) (i : Ix3) :
    normCutSpatialPartial (fun y=>(ℓ y)⁻¹) x i=
      -(ℓ x)⁻¹*nativeSpinConformalLogDifferential ℓ x i := by
  have I : DifferentiableAt ℝ (fun y=>(ℓ y)⁻¹) x := ld.inv (lp x).ne'
  have E : (fun y=>ℓ y*(ℓ y)⁻¹)=(fun _ : SpaceModel=>(1:ℝ)) :=
    funext (fun y=>mul_inv_cancel₀ (lp y).ne')
  have Z : normCutSpatialPartial (fun _ : SpaceModel=>(1:ℝ)) x i=0 := by
    rw [normCutSpatialPartial,(hasFDerivAt_const (𝕜:=ℝ) (1:ℝ) x).fderiv]
    rfl
  have T := actual_native_spin_scalar_axis_mul ℓ (fun y=>(ℓ y)⁻¹) x i ld I
  rw [E,Z] at T
  unfold nativeSpinConformalLogDifferential
  field_simp [(lp x).ne'] at T ⊢
  linarith only [T]

theorem actual_native_spin_conformal_rescale_derivative
    (ℓ : SpaceModel→ℝ) (lp : ∀ y,0<ℓ y) (x : SpaceModel)
    (ld : DifferentiableAt ℝ ℓ x) (i : Ix3)
    (z : SpaceModel→Spin) (hz : ∀ a,DifferentiableAt ℝ (fun y=>z y a) x) :
    let e := nativeSpinConformalLogDifferential ℓ x i
    actualNativeSpinPartial i (actualNativeConformalSpinRescale ℓ z) x=
      (((ℓ x)⁻¹:ℝ):ℂ) • (actualNativeSpinPartial i z x-(e:ℂ) • z x) := by
  dsimp only
  let m := fun y=>(ℓ y)⁻¹
  let e := nativeSpinConformalLogDifferential ℓ x i
  have I : DifferentiableAt ℝ m x := ld.inv (lp x).ne'
  funext a
  have Q := (Complex.ofRealCLM.hasFDerivAt.comp x I.hasFDerivAt).mul (hz a).hasFDerivAt
  change HasFDerivAt (fun y=>(m y:ℂ)*z y a) _ x at Q
  change fderiv ℝ (fun y=>(m y:ℂ)*z y a) x (endUnitAxis i)=_
  rw [Q.fderiv]
  simp only [add_apply,smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply]
  change (m x:ℂ)*actualNativeSpinPartial i z x a+z x a*(normCutSpatialPartial m x i:ℂ)=_
  have K : normCutSpatialPartial m x i= -(m x)*e :=
    actual_native_spin_inverse_multiplier_axis ℓ lp x ld i
  rw [K]
  change (m x:ℂ)*actualNativeSpinPartial i z x a+z x a*((-(m x)*e:ℝ):ℂ)=
    (m x:ℂ)*(actualNativeSpinPartial i z x a-(e:ℂ)*z x a)
  push_cast
  ring

theorem actual_native_spin_conformal_single_Dirac_term
    (m e : ℝ) (V A B : Tangent) (z dz : Spin) :
    clV (m • V) ((m:ℂ) • (dz-(e:ℂ) • z)+
      writtenSpinConnection (A+B) ((m:ℂ) • z))=
    ((m^2:ℝ):ℂ) • (clV V (dz+writtenSpinConnection A z)+
      clV V (writtenSpinConnection B z)-(e:ℂ) • clV V z) := by
  funext k
  fin_cases k <;> apply Complex.ext <;> simp only [writtenSpinConnection,pow_two] <;> spin_components

theorem actual_native_Dirac_conformal_same_frame
    (h : SpatialCov2) (ℓ : SpaceModel→ℝ) (H : ∀ a b,ContDiff ℝ ∞ (fun y=>h y a b))
    (sy : ∀ y a b,h y a b=h y b a)
    (po : ∀ y (v : Tangent),v≠0→0<spinPhysicalQuadratic (h y) v)
    (lp : ∀ y,0<ℓ y) (x : SpaceModel) (ld : DifferentiableAt ℝ ℓ x)
    (z : SpaceModel→Spin) (hz : ∀ a,DifferentiableAt ℝ (fun y=>z y a) x) :
    actualNativeCovariantDirac (nativeSpinConformalMetric h ℓ)
      (actualNativeConformalSpinRescale ℓ z) x=
      (((ℓ x)⁻¹)^2:ℝ) • actualNativeCovariantDirac h z x := by
  let B := nativeSpinConformalMetric h ℓ
  let m := (ℓ x)⁻¹
  let P := actualSpinCoframe (h x)
  let F := actualSpinFrame (h x)
  let e := nativeSpinConformalLogDifferential ℓ x
  let E := F.transpose.mulVec e
  let a := fun i=>actualNativeSpinFrameGamma h x i
  let v := fun i j=>F i j
  let d := fun i=>actualNativeSpinPartial i z x
  let δ := fun i=>nativeSpinConformalRotationDelta (fun j=>P j i) E
  have row (i : Ix3) : actualNativeSpinFrameRow B x i=m • v i := by
    unfold actualNativeSpinFrameRow
    rw [show actualSpinFrame (B x)=m • F from
      actual_native_spin_dual_frame_conformal (h x) (ℓ x) (lp x) (sy x) (po x)]
    rfl
  have gam (i : Ix3) : actualNativeSpinFrameGamma B x i=a i+δ i := by
    unfold actualNativeSpinFrameGamma
    rw [actual_native_spin_conformal_connection_matrix h ℓ H sy po lp x ld i]
    funext k
    fin_cases k
    · change a i 0+P 1 i*E 0-E 1*P 0 i=a i 0+(E 0*P 1 i-P 0 i*E 1)
      ring
    · change a i 1+P 2 i*E 0-E 2*P 0 i=a i 1+(E 0*P 2 i-P 0 i*E 2)
      ring
    · change a i 2+P 2 i*E 1-E 2*P 1 i=a i 2+(E 1*P 2 i-P 1 i*E 2)
      ring
  have p (i : Ix3) : actualNativeSpinPartial i (actualNativeConformalSpinRescale ℓ z) x=
      (m:ℂ) • (d i-(e i:ℂ) • z x) :=
    actual_native_spin_conformal_rescale_derivative ℓ lp x ld i z hz
  have J : P*F=1 := (actual_spin_coframe_dual_exact (h x) (sy x) (po x)).1
  have K : (∑ i,clV (v i) (writtenSpinConnection (δ i) (z x)))=clV E (z x) :=
    actual_native_spin_conformal_lift_contract_dual P F E (z x) J
  have L : (∑ i,(e i:ℂ) • clV (v i) (z x))=clV E (z x) :=
    actual_native_spin_conformal_scalar_contract F e (z x)
  have C (i : Ix3) : clV (actualNativeSpinFrameRow B x i)
      (actualNativeSpinPartial i (actualNativeConformalSpinRescale ℓ z) x+
        writtenSpinConnection (actualNativeSpinFrameGamma B x i) (actualNativeConformalSpinRescale ℓ z x))=
      ((m^2:ℝ):ℂ) • (clV (v i) (d i+writtenSpinConnection (a i) (z x))+
        clV (v i) (writtenSpinConnection (δ i) (z x))-(e i:ℂ) • clV (v i) (z x)) := by
    rw [row,gam,p]
    exact actual_native_spin_conformal_single_Dirac_term m (e i) (v i) (a i) (δ i) (z x) (d i)
  change (∑ i,clV (actualNativeSpinFrameRow B x i)
      (actualNativeSpinPartial i (actualNativeConformalSpinRescale ℓ z) x+
        writtenSpinConnection (actualNativeSpinFrameGamma B x i) (actualNativeConformalSpinRescale ℓ z x)))=
      (m^2:ℝ) • (∑ i,clV (v i) (d i+writtenSpinConnection (a i) (z x)))
  simp only [C,←Finset.smul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib,K,L,add_sub_cancel_right]
  rfl

#print axioms actual_native_spin_conformal_rescale_derivative
#print axioms actual_native_Dirac_conformal_same_frame
end
end EMClassification.Tod3.SpinClifford
