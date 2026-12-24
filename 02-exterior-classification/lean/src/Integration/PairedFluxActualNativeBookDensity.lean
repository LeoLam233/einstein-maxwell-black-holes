import integration_tod3.PairedFluxActualNativeWeakDensity
import integration_tod3.PairedFluxLocalEnergy
import integration_tod3.SpinActualNativePairedSubtraction

/-! The open-box weak current is exactly the switched divergence
term in C30R's paired scalar identity. The tests are the same
scalar functions throughout; no interface correction is added. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function MeasureTheory Tod4 SpinCompactness SpinWeak SpinClifford PairedGeometry
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actual_native_scalar_axis_add {f g : SpaceModel→ℝ} {x : SpaceModel} (i : Ix3)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    normCutSpatialPartial (fun y=>f y+g y) x i=
      normCutSpatialPartial f x i+normCutSpatialPartial g x i := by
  have D := (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv
  change fderiv ℝ (fun y=>f y+g y) x=_ at D
  rw [normCutSpatialPartial,D]
  rfl

theorem actual_native_scalar_axis_sub {f g : SpaceModel→ℝ} {x : SpaceModel} (i : Ix3)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    normCutSpatialPartial (fun y=>f y-g y) x i=
      normCutSpatialPartial f x i-normCutSpatialPartial g x i := by
  have D := (hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv
  change fderiv ℝ (fun y=>f y-g y) x=_ at D
  rw [normCutSpatialPartial,D]
  rfl

theorem actual_native_scalar_axis_square {f : SpaceModel→ℝ} {x : SpaceModel} (i : Ix3)
    (hf : DifferentiableAt ℝ f x) :
    normCutSpatialPartial (fun y=>f y^2) x i=2*f x*normCutSpatialPartial f x i := by
  simp only [pow_two]
  rw [actual_native_spin_scalar_axis_mul f f x i hf hf]
  ring

theorem actual_native_intrinsic_divergence_smul
    (h : SpatialCov2) (p : SpaceModel→ℝ) (V : SpaceModel→Tangent) (x : SpaceModel)
    (pd : DifferentiableAt ℝ p x) (Vd : ∀ i,DifferentiableAt ℝ (fun y=>V y i) x) :
    actualHorizontalIntrinsicDivergence h (fun y=>p y • V y) x=
      dot (actualNativeScalarAxisDifferential p x) (V x)+p x*actualHorizontalIntrinsicDivergence h V x := by
  let L := fun i j=>normCutIntrinsicGamma h x (endUnitAxis i) (endUnitAxis j) i
  have q (i : Ix3) :
      normCutSpatialPartial (fun y=>p y*V y i) x i=
        normCutSpatialPartial p x i*V x i+p x*normCutSpatialPartial (fun y=>V y i) x i :=
    actual_native_spin_scalar_axis_mul _ _ x i pd (Vd i)
  unfold actualHorizontalIntrinsicDivergence
  simp only [Pi.smul_apply,smul_eq_mul,actualNativeScalarAxisDifferential,actual_native_spin_dot_as_sum,q]
  have S (i : Ix3) : (∑ j,L i j*(p x*V x j))=p x*(∑ j,L i j*V x j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  change (∑ i,(normCutSpatialPartial p x i*V x i+p x*normCutSpatialPartial (fun y=>V y i) x i+
    ∑ j,L i j*(p x*V x j)))=_
  simp only [S,Finset.sum_add_distrib,←Finset.mul_sum]
  ring

def actualPairedSwitchA (v w : SpaceModel→ℝ) (y : SpaceModel) : ℝ := v y^2-w y^2
def actualPairedSwitchW (v w : SpaceModel→ℝ) (y : SpaceModel) : ℝ := v y^2+w y^2
def actualPairedSwitchB (v w t : SpaceModel→ℝ) (y : SpaceModel) : ℝ :=
  t y*actualPairedSwitchW v w y

theorem actualCube_paired_switch_density_is_book
    (h : SpatialCov2) (x : SpaceModel) (H : ∀ i j,DifferentiableAt ℝ (fun y=>h y i j) x)
    (det : 0<(h x).det) (sy : ∀ᶠ y in 𝓝 x,(h y).transpose=h y)
    (v w t : SpaceModel→ℝ) (vD : DifferentiableAt ℝ v x)
    (wD : DifferentiableAt ℝ w x) (tD : DifferentiableAt ℝ t x)
    (e Z : SpaceModel→Tangent) (eD : ∀ i,DifferentiableAt ℝ (fun y=>e y i) x)
    (ZD : ∀ i,DifferentiableAt ℝ (fun y=>Z y i) x)
    (S : ActualPairSlot) (E X : V3) (b : ℝ)
    (teq : t x=S.t) (eeq : e x=EStar S E b) (Zeq : Z x=cross3 X S.c) :
    let L := actualSpaceCubeCL
    let A := actualPairedSwitchA v w
    let B := actualPairedSwitchB v w t
    let Q := actualPairedSwitchW v w
    let e' := fun y=>(2:ℝ) • e y
    let Z' := fun y=>(-Q y) • Z y
    let d := fun u=>actualNativeScalarAxisDifferential u x
    (∑ i,actualCubeSwitchAxisDensity (A ∘ L.symm) (B ∘ L.symm)
      (actualNativeSwitchWeightedVector h e') (actualNativeSwitchWeightedVector h Z') i (L x))=
      actualHorizontalChartDensity h x*
        switchedDivergence S E X (d t) (d v) (d w) b (v x) (w x)
          (actualHorizontalIntrinsicDivergence h e x) (actualHorizontalIntrinsicDivergence h Z x) := by
  dsimp only
  let Q := actualPairedSwitchW v w
  let A := actualPairedSwitchA v w
  let B := actualPairedSwitchB v w t
  let d := fun u=>actualNativeScalarAxisDifferential u x
  let e' := fun y=>(2:ℝ) • e y
  let Z' := fun y=>(-Q y) • Z y
  have qD : DifferentiableAt ℝ Q x := (vD.pow 2).add (wD.pow 2)
  have DD : DifferentiableAt ℝ A x := (vD.pow 2).sub (wD.pow 2)
  have BD : DifferentiableAt ℝ B x := tD.mul qD
  have e'D (i : Ix3) : DifferentiableAt ℝ (fun y=>e' y i) x :=
    (differentiableAt_const (2:ℝ)).mul (eD i)
  have Z'D (i : Ix3) : DifferentiableAt ℝ (fun y=>Z' y i) x := qD.neg.mul (ZD i)
  rw [actualCube_selected_density_same_native h x H det sy A B e' Z' DD BD e'D Z'D]
  have fv : DifferentiableAt ℝ (fun y=>v y^2) x := vD.pow 2
  have fw : DifferentiableAt ℝ (fun y=>w y^2) x := wD.pow 2
  have q' : d Q=(2*v x) • d v+(2*w x) • d w := by
    funext i
    change normCutSpatialPartial (fun y=>v y^2+w y^2) x i=_
    rw [actual_native_scalar_axis_add i fv fw,
      actual_native_scalar_axis_square i vD,actual_native_scalar_axis_square i wD]
    rfl
  have a' : d A=(2*v x) • d v-(2*w x) • d w := by
    funext i
    change normCutSpatialPartial (fun y=>v y^2-w y^2) x i=_
    rw [actual_native_scalar_axis_sub i fv fw,
      actual_native_scalar_axis_square i vD,actual_native_scalar_axis_square i wD]
    rfl
  have b' : d B=Q x • d t+t x • d Q := by
    funext i
    change normCutSpatialPartial (fun y=>t y*Q y) x i=_
    rw [actual_native_spin_scalar_axis_mul t Q x i tD qD]
    simp only [d,actualNativeScalarAxisDifferential,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have c0 : d (fun _ => (2:ℝ))=0 := by
    funext i
    change fderiv ℝ (fun _ : SpaceModel=>(2:ℝ)) x (endUnitAxis i)=0
    rw [(hasFDerivAt_const (𝕜:=ℝ) (2:ℝ) x).fderiv]
    rfl
  have cZ : d (fun y=> -Q y)= -(d Q) := by
    funext i
    change fderiv ℝ (fun y=> -Q y) x (endUnitAxis i)=_
    rw [fderiv_fun_neg]
    rfl
  have divE : actualHorizontalIntrinsicDivergence h e' x=
      2*actualHorizontalIntrinsicDivergence h e x := by
    rw [actual_native_intrinsic_divergence_smul h (fun _=>2) e x (differentiableAt_const _) eD]
    change dot (d (fun _=>2)) (e x)+_=_
    rw [c0]; simp [dot]
  have divZ : actualHorizontalIntrinsicDivergence h Z' x=
      dot (-(d Q)) (Z x)+(-Q x)*actualHorizontalIntrinsicDivergence h Z x := by
    rw [actual_native_intrinsic_divergence_smul h (fun y=> -Q y) Z x qD.neg ZD]
    change dot (d (fun y=> -Q y)) (Z x)+_=_
    rw [cZ]
  have select (b0 : B x≤A x) : actualNativeSwitchScalar A B x=d A := by
    funext i; simp [actualNativeSwitchScalar,actualNativeScalarAxisDifferential,d,b0]
  have select' (b0 : ¬ B x≤A x) : actualNativeSwitchScalar A B x=d B := by
    funext i; simp [actualNativeSwitchScalar,actualNativeScalarAxisDifferential,d,b0]
  change actualHorizontalChartDensity h x*(dot (actualNativeSwitchScalar A B x) (e' x)+
    max (A x) (B x)*actualHorizontalIntrinsicDivergence h e' x+actualHorizontalIntrinsicDivergence h Z' x)=_
  rw [divE,divZ]
  have chk : (B x≤A x) ↔ S.t*(v x^2+w x^2)≤v x^2-w x^2 := by
    change t x*(v x^2+w x^2)≤v x^2-w x^2 ↔ _
    rw [teq]
  by_cases bx : B x≤A x
  · have gate := chk.mp bx
    rw [select bx,max_eq_left bx,a',q']
    simp only [switchedDivergence,gate,ite_true,e',eeq,Zeq,A,Q,
      actualPairedSwitchW,actualPairedSwitchA,dot,dot3,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,
      Pi.neg_apply,smul_eq_mul]
    ring
  · have gate : ¬ S.t*(v x^2+w x^2)≤v x^2-w x^2 := fun k=>bx (chk.mpr k)
    rw [select' bx,max_eq_right (le_of_lt (lt_of_not_ge bx)),b',q']
    simp only [switchedDivergence,gate,ite_false,e',eeq,Zeq,B,Q,teq,
      actualPairedSwitchW,actualPairedSwitchB,dot,dot3,Pi.smul_apply,Pi.add_apply,
      Pi.neg_apply,smul_eq_mul]
    ring

#print axioms actual_native_intrinsic_divergence_smul
#print axioms actualCube_paired_switch_density_is_book
end
end EMClassification.Tod3.SwitchedFlux
