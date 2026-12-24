import integration_tod3.SpinActualNativeSpinGradU
import integration_tod3.SpinActualNativeNormalLichnerowicz

/-! C30R eq:spin-energy's multiplier times the genuine norm
gradient and Dirac current, in one and the same physical chart. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Tod4
open scoped Topology ContDiff BigOperators
noncomputable section

def actualNativeSpinEnergyW (h : SpatialCov2) (z : SpaceModel→Spin) (y : SpaceModel) : Tangent :=
  actualNativeSpinGradU h z y+(2:ℝ) • actualNativeSpinB h z y

def actualNativeSpinEnergyCurrent (h : SpatialCov2) (z : SpaceModel→Spin) (τ : SpaceModel→ℝ)
    (y : SpaceModel) : Tangent :=
  actualNativeRegSpinA z τ y • actualNativeSpinEnergyW h z y

theorem actual_native_spin_axis_add_twice (p q : SpaceModel→ℝ) (x : SpaceModel) (i : Ix3)
    (hp : DifferentiableAt ℝ p x) (hq : DifferentiableAt ℝ q x) :
    normCutSpatialPartial (fun y=>p y+2*q y) x i=
      normCutSpatialPartial p x i+2*normCutSpatialPartial q x i := by
  have C : DifferentiableAt ℝ (fun y=>(2:ℝ)) x := differentiableAt_const _
  have DC : normCutSpatialPartial (fun y : SpaceModel=>(2:ℝ)) x i=0 := by
    rw [normCutSpatialPartial,(hasFDerivAt_const (𝕜:=ℝ) (2:ℝ) x).fderiv]
    rfl
  have E := (actual_native_scalar_hasAxisDeriv p x i hp).add
    (actual_native_scalar_hasAxisDeriv (fun y=>2*q y) x i (C.mul hq))
  rw [actual_native_spin_scalar_axis_mul _ _ x i C hq,DC,zero_mul,zero_add] at E
  exact (actual_native_scalar_hasAxisDeriv (fun y=>p y+2*q y) x i (hp.add (C.mul hq))).unique E

theorem actual_native_spin_energy_current_normal
    (h : SpatialCov2) (H : ∀ a b,ContDiff ℝ ∞ (fun y=>h y a b))
    (sym : ∀ y a b,h y a b=h y b a)
    (pos : ∀ y (v : Tangent),v≠0→0<spinPhysicalQuadratic (h y) v)
    (x : SpaceModel) (value : h x=1)
    (normal : ∀ i a b,normCutSpatialPartial (fun y=>h y a b) x i=0)
    (z : SpaceModel→Spin) (hz : ∀ a,ContDiff ℝ ∞ (fun y=>z y a))
    (τ : SpaceModel→ℝ) (τd : DifferentiableAt ℝ τ x) (τp : 0<τ x) :
    let a := actualNativeRegSpinA z τ x
    let θ := actualNativeRegSpinTheta z τ x
    let dz := fun i=>actualNativeSpinPartial i z x
    let N := actualNativeSpinHessianAt h z x
    let W := normJet (z x) dz+(2:ℝ) • diracCurrent (z x) dz
    actualHorizontalIntrinsicDivergence h (actualNativeSpinEnergyCurrent h z τ) x=
      a*(lapNormAt (z x) dz N+2*divCurrentAt (z x) dz N-2*dot θ W) := by
  dsimp only
  let a := actualNativeRegSpinA z τ
  let θ := actualNativeRegSpinTheta z τ x
  let dz := fun i=>actualNativeSpinPartial i z x
  let N := actualNativeSpinHessianAt h z x
  let W := actualNativeSpinEnergyW h z
  let B := actualNativeSpinB h z
  let U := actualNativeSpinGradU h z
  have Z (r : Fin 2) := (hz r).differentiable (by simp) x
  have ad := (actual_native_regularizer_differentiable z τ x Z τd τp).2.2
  have a' (i : Ix3) : normCutSpatialPartial a x i= -2*a x*θ i :=
    (actual_native_regularizer_axis_chain z τ x Z τd τp i).2.2
  have Ud (i : Ix3) := (actual_native_spin_gradU_smooth h H sym pos z hz i).differentiable (by simp) x
  have Bd (i : Ix3) := (actual_native_spin_B_smooth h H sym pos z hz i).differentiable (by simp) x
  have c2 : DifferentiableAt ℝ (fun _ : SpaceModel=>(2:ℝ)) x := differentiableAt_const _
  have Wd (i : Ix3) : DifferentiableAt ℝ (fun y=>W y i) x := (Ud i).add (c2.mul (Bd i))
  have Q (i : Ix3) := actual_native_normal_spin_frame_first_jet univ isOpen_univ h x
    (mem_univ x) (fun a b=>(H a b).contDiffOn) (fun y _=>sym y) (fun y _=>pos y) value normal i
  have A (i : Ix3) := (Q i).2.2.2.2
  have GI := actual_native_spin_inverse_normal_first_jet h H sym pos x value normal 0
  have u0 : U x=normJet (z x) dz := actual_native_spin_gradU_at_normal h z x GI.1 Z
  have b0 : B x=diracCurrent (z x) dz := actual_native_spin_B_at_normal h x z (Q 0).2.1 A
  have w0 : W x=normJet (z x) dz+(2:ℝ) • diracCurrent (z x) dz := by
    change U x+(2:ℝ) • B x=_
    rw [u0,b0]
  have dU : (∑ i,normCutSpatialPartial (fun y=>U y i) x i)=lapNormAt (z x) dz N := by
    rw [←actual_native_spin_intrinsic_divergence_normal_axes h x U normal]
    exact actual_native_spin_gradU_divergence_normal h H sym pos x value normal z hz
  have dB : (∑ i,normCutSpatialPartial (fun y=>B y i) x i)=divCurrentAt (z x) dz N := by
    rw [←actual_native_spin_intrinsic_divergence_normal_axes h x B normal,
      actual_native_spin_B_divergence h H sym pos z hz x,actual_divCurrent_split,
      actual_native_normal_Dirac_square_read h H sym pos x value normal z hz,
      actual_native_normal_Dirac_first_read h x z (Q 0).2.1 A]
  have dw (i : Ix3) : normCutSpatialPartial (fun y=>W y i) x i=
      normCutSpatialPartial (fun y=>U y i) x i+2*normCutSpatialPartial (fun y=>B y i) x i :=
    actual_native_spin_axis_add_twice _ _ x i (Ud i) (Bd i)
  have dW : (∑ i,normCutSpatialPartial (fun y=>W y i) x i)=
      lapNormAt (z x) dz N+2*divCurrentAt (z x) dz N := by
    simp only [dw,Finset.sum_add_distrib,←Finset.mul_sum,dU,dB]
  rw [actual_native_spin_intrinsic_divergence_normal_axes h x _ normal]
  change (∑ i,normCutSpatialPartial (fun y=>a y*W y i) x i)=
    a x*(lapNormAt (z x) dz N+2*divCurrentAt (z x) dz N-
      2*dot θ (normJet (z x) dz+(2:ℝ) • diracCurrent (z x) dz))
  have dC (i : Ix3) : normCutSpatialPartial (fun y=>a y*W y i) x i=
      (-2*a x)*(θ i*W x i)+a x*normCutSpatialPartial (fun y=>W y i) x i := by
    rw [actual_native_spin_scalar_axis_mul _ _ x i ad (Wd i),a' i]
    ring
  simp only [dC,Finset.sum_add_distrib,←Finset.mul_sum,dW]
  have vdot (p q : Tangent) : (∑ i,p i*q i)=dot p q := by
    simp only [dot,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change p 0*q 0+(p 1*q 1+p 2*q 2)=_
    ring
  rw [vdot,w0]
  ring

#print axioms actual_native_spin_axis_add_twice
#print axioms actual_native_spin_energy_current_normal
end
end EMClassification.Tod3.SpinClifford
