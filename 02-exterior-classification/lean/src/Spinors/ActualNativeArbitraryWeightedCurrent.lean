import integration_tod3.SpinActualNativeFrameEnergyCurrent

/-! Actual multiplier divergence and the C30R regularizer
in every written h-chart. The input is one actual test spinor.
All contractions on the energy side use the h-orthonormal frame,
while the current is the true original coordinate divergence. -/
namespace EMClassification.Tod3.SpinClifford
open Tod4 SpinRegularization
open scoped ContDiff BigOperators
noncomputable section

def actualNativeFrameD (h : SpatialCov2) (f : SpaceModel→ℝ) (x : SpaceModel) : Tangent :=
  actualNativeFrameCovector h x (fun j=>normCutSpatialPartial f x j)

def actualNativeFrameTheta (h : SpatialCov2) (z : SpaceModel→Spin) (τ : SpaceModel→ℝ)
    (x : SpaceModel) : Tangent := actualNativeFrameCovector h x (actualNativeRegSpinTheta z τ x)

theorem actual_native_true_divergence_smul (h : SpatialCov2)
    (A : SpaceModel→ℝ) (W : SpaceModel→Tangent) (x : SpaceModel)
    (ad : DifferentiableAt ℝ A x) (wd : ∀ i,DifferentiableAt ℝ (fun y=>W y i) x) :
    actualHorizontalIntrinsicDivergence h (fun y=>A y • W y) x=
      A x*actualHorizontalIntrinsicDivergence h W x+
        ∑ i : Ix3,normCutSpatialPartial A x i*W x i := by
  let Γ := fun i k=>actualNativeSpinGamma h i x i k
  unfold actualHorizontalIntrinsicDivergence
  change (∑ i : Ix3,(normCutSpatialPartial (fun y=>A y*W y i) x i+
      ∑ k : Ix3,Γ i k*(A x*W x k)))=
    A x*(∑ i : Ix3,(normCutSpatialPartial (fun y=>W y i) x i+
      ∑ k : Ix3,Γ i k*W x k))+
    ∑ i : Ix3,normCutSpatialPartial A x i*W x i
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [actual_native_spin_scalar_axis_mul A (fun y=>W y i) x i ad (wd i)]
  have e : (∑ k : Ix3,Γ i k*(A x*W x k))=A x*(∑ k : Ix3,Γ i k*W x k) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _=>by ring)
  rw [e]
  ring

theorem actual_native_true_divergence_add_twice (h : SpatialCov2)
    (V W : SpaceModel→Tangent) (x : SpaceModel)
    (vd : ∀ i,DifferentiableAt ℝ (fun y=>V y i) x)
    (wd : ∀ i,DifferentiableAt ℝ (fun y=>W y i) x) :
    actualHorizontalIntrinsicDivergence h (fun y=>V y+(2:ℝ) • W y) x=
      actualHorizontalIntrinsicDivergence h V x+2*actualHorizontalIntrinsicDivergence h W x := by
  let Γ := fun i k=>actualNativeSpinGamma h i x i k
  unfold actualHorizontalIntrinsicDivergence
  change (∑ i : Ix3,(normCutSpatialPartial (fun y=>V y i+2*W y i) x i+
      ∑ k : Ix3,Γ i k*(V x k+2*W x k)))=
    (∑ i : Ix3,(normCutSpatialPartial (fun y=>V y i) x i+∑ k : Ix3,Γ i k*V x k))+
    2*(∑ i : Ix3,(normCutSpatialPartial (fun y=>W y i) x i+∑ k : Ix3,Γ i k*W x k))
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [actual_native_spin_axis_add_twice _ _ x i (vd i) (wd i)]
  have e : (∑ k : Ix3,Γ i k*(V x k+2*W x k))=
      (∑ k : Ix3,Γ i k*V x k)+2*(∑ k : Ix3,Γ i k*W x k) := by
    rw [Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _=>by ring)
  rw [e]
  ring

theorem actual_native_frame_regularizer_gradient
    (h : SpatialCov2) (z : SpaceModel→Spin) (τ : SpaceModel→ℝ) (x : SpaceModel)
    (zd : ∀ a,DifferentiableAt ℝ (fun y=>z y a) x) (τd : DifferentiableAt ℝ τ x)
    (p : 0<τ x) :
    let F := actualNativeRegSpinF z τ
    let θ := actualNativeFrameTheta h z τ x
    normJet (z x) (actualNativeOrthoSpinFirst h z x)=(4*(F x)^4) • θ-(2*τ x) • actualNativeFrameD h τ x ∧
      actualNativeFrameD h F x=F x • θ := by
  dsimp only
  let F := actualNativeRegSpinF z τ
  let θ := actualNativeRegSpinTheta z τ x
  let E := actualSpinFrame (h x)
  have c (i : Ix3) := actual_native_regularizer_axis_chain z τ x zd τd p i
  have r (i : Ix3) : normCutSpatialPartial (fun y=>sqSpin (z y)) x i=
      4*(F x)^4*θ i-2*τ x*normCutSpatialPartial τ x i := by
    rw [actual_native_spin_norm_partial z x i zd]
    exact (c i).1
  constructor
  · rw [←actual_native_ortho_norm_covector h z x zd]
    funext a
    change (∑ j : Ix3,E j a*normCutSpatialPartial (fun y=>sqSpin (z y)) x j)=
      4*(F x)^4*(∑ j : Ix3,E j a*θ j)-2*τ x*(∑ j : Ix3,E j a*normCutSpatialPartial τ x j)
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [r]
    ring
  · funext a
    change (∑ j : Ix3,E j a*normCutSpatialPartial F x j)=F x*(∑ j : Ix3,E j a*θ j)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [(c j).2.1]
    ring

theorem actual_native_arbitrary_weighted_current_read
    (h : SpatialCov2) (H : ∀ a b,ContDiff ℝ ∞ (fun y=>h y a b))
    (sy : ∀ y a b,h y a b=h y b a)
    (po : ∀ y (v : Tangent),v≠0→0<spinPhysicalQuadratic (h y) v)
    (z : SpaceModel→Spin) (Z : ∀ a,ContDiff ℝ ∞ (fun y=>z y a))
    (τ : SpaceModel→ℝ) (x : SpaceModel) (τd : DifferentiableAt ℝ τ x) (p : 0<τ x) :
    let A := actualNativeRegSpinA z τ x
    let θ := actualNativeFrameTheta h z τ x
    let dz := actualNativeOrthoSpinFirst h z x
    let div := actualHorizontalIntrinsicDivergence h (actualNativeSpinGradU h z) x+
      2*actualHorizontalIntrinsicDivergence h (actualNativeSpinB h z) x
    let W := normJet (z x) dz+(2:ℝ) • diracCurrent (z x) dz
    actualHorizontalIntrinsicDivergence h (actualNativeSpinEnergyCurrent h z τ) x=
      A*(div-2*dot θ W) := by
  dsimp only
  let A := actualNativeRegSpinA z τ
  let P := actualNativeSpinEnergyW h z
  let Θ := actualNativeRegSpinTheta z τ x
  let dz := actualNativeOrthoSpinFirst h z x
  let W := normJet (z x) dz+(2:ℝ) • diracCurrent (z x) dz
  have zd (a : Fin 2) := (Z a).differentiable (by simp) x
  have ad := (actual_native_regularizer_differentiable z τ x zd τd p).2.2
  have Ud (i : Ix3) := (actual_native_spin_gradU_smooth h H sy po z Z i).differentiable (by simp) x
  have Bd (i : Ix3) := (actual_native_spin_B_smooth h H sy po z Z i).differentiable (by simp) x
  have Wd (i : Ix3) : DifferentiableAt ℝ (fun y=>P y i) x :=
    (Ud i).add ((differentiableAt_const (2:ℝ)).mul (Bd i))
  have D (i : Ix3) : normCutSpatialPartial A x i= -2*A x*Θ i :=
    (actual_native_regularizer_axis_chain z τ x zd τd p i).2.2
  change actualHorizontalIntrinsicDivergence h (fun y=>A y • P y) x=_
  rw [actual_native_true_divergence_smul h A P x ad Wd]
  have Div : actualHorizontalIntrinsicDivergence h P x=
      actualHorizontalIntrinsicDivergence h (actualNativeSpinGradU h z) x+
      2*actualHorizontalIntrinsicDivergence h (actualNativeSpinB h z) x :=
    actual_native_true_divergence_add_twice h _ _ x Ud Bd
  rw [Div]
  have Y : P x=(actualSpinFrame (h x)).mulVec W :=
    actual_native_frame_energy_current_read h z x (sy x) (po x) zd
  have L : (∑ i : Ix3,normCutSpatialPartial A x i*P x i)=
      (-2*A x)*dot (actualNativeFrameTheta h z τ x) W := by
    rw [show dot (actualNativeFrameTheta h z τ x) W=∑ i : Ix3,Θ i*(actualSpinFrame (h x)).mulVec W i
      from actual_native_frame_covector_dot_pull h x Θ W,Y,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [D]
    ring
  rw [L]
  ring

#print axioms actual_native_true_divergence_smul
#print axioms actual_native_frame_regularizer_gradient
#print axioms actual_native_arbitrary_weighted_current_read
end
end EMClassification.Tod3.SpinClifford
